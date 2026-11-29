/* Copyright (C) 2002-2005 RealVNC Ltd.  All Rights Reserved.
 * Copyright (C) 2011 D. R. Commander.  All Rights Reserved.
 * Copyright 2009-2014 Pierre Ossman for Cendio AB
 * 
 * This is free software; you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation; either version 2 of the License, or
 * (at your option) any later version.
 * 
 * This software is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 * 
 * You should have received a copy of the GNU General Public License
 * along with this software; if not, write to the Free Software
 * Foundation, Inc., 59 Temple Place - Suite 330, Boston, MA  02111-1307,
 * USA.
 */

#ifdef HAVE_CONFIG_H
#include <config.h>
#endif

#include <assert.h>
// ===== 擷圖功能(新增) =====
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <stdint.h>
#include <sys/stat.h>
#include <string>
#include <vector>
#include <zlib.h>
#ifdef WIN32
#include <direct.h>
#endif
#include <rfb/JpegCompressor.h>
#ifndef _WIN32
#include <unistd.h>
#endif

#include <core/LogWriter.h>
#include <core/Timer.h>
#include <core/string.h>
#include <core/time.h>

#include <rdr/FdInStream.h>
#include <rdr/FdOutStream.h>

#include <rfb/CMsgWriter.h>
#include <rfb/CSecurity.h>
#include <rfb/Exception.h>
#include <rfb/Security.h>
#include <rfb/fenceTypes.h>
#include <rfb/screenTypes.h>

#include <network/TcpSocket.h>
#ifndef WIN32
#include <network/UnixSocket.h>
#endif

#include <FL/Fl.H>
#include <FL/fl_ask.H>

#include "CConn.h"
#include "OptionsDialog.h"
#include "DesktopWindow.h"
#include "PlatformPixelBuffer.h"
#include "i18n.h"
#include "parameters.h"
#include "vncviewer.h"

#ifdef WIN32
#include "win32.h"
#endif

static core::LogWriter vlog("CConn");

// ===== 擷圖功能(新增) 開始 =====
// 由 vncviewer.cxx 設定 (命令列: -sN -lPATH -tj/-tp -f0/-f1 -zN -qN)
extern std::string screenshotDir;
extern int screenshotSec;
extern int screenshotFormat;   // 0 = png, 1 = jpg
extern int screenshotFilter;   // 0 = 不用濾鏡, 1 = Sub 濾鏡 (只對 png)
extern int screenshotZlib;     // 0..9 (只對 png)
extern int screenshotQuality;  // 0..100 (只對 jpg)

// 逐層建立資料夾 (已存在就略過),回傳資料夾是否可用
static bool ssMakeDirs(const std::string& path)
{
  std::string cur;
  for (size_t i = 0; i <= path.size(); i++) {
    char c = (i < path.size()) ? path[i] : '\0';
    if (c == '\\' || c == '/' || c == '\0') {
      if (!cur.empty() && !(cur.size() == 2 && cur[1] == ':')) {
#ifdef WIN32
        _mkdir(cur.c_str());
#else
        mkdir(cur.c_str(), 0755);
#endif
      }
    }
    if (c != '\0')
      cur += c;
  }
  struct stat st;
  return stat(path.c_str(), &st) == 0 && (st.st_mode & S_IFDIR) != 0;
}

static void ssPutBE32(unsigned char* p, uint32_t v)
{
  p[0] = (unsigned char)(v >> 24);
  p[1] = (unsigned char)(v >> 16);
  p[2] = (unsigned char)(v >> 8);
  p[3] = (unsigned char)v;
}

static bool ssWriteChunk(FILE* f, const char* type,
                         const unsigned char* data, uint32_t len)
{
  unsigned char head[8], tail[4];
  uLong crc;

  ssPutBE32(head, len);
  memcpy(head + 4, type, 4);

  crc = crc32(0L, Z_NULL, 0);
  crc = crc32(crc, (const Bytef*)type, 4);
  if (len > 0)
    crc = crc32(crc, (const Bytef*)data, len);
  ssPutBE32(tail, (uint32_t)crc);

  if (fwrite(head, 1, 8, f) != 8) return false;
  if (len > 0 && fwrite(data, 1, len, f) != len) return false;
  if (fwrite(tail, 1, 4, f) != 4) return false;
  return true;
}

// raw = 每列「1 個 filter 位元組 + w*3 個 RGB」,共 h 列
static bool ssWritePNG(const char* path, int w, int h,
                       const std::vector<unsigned char>& raw, int level)
{
  static const unsigned char sig[8] = {0x89,'P','N','G',0x0D,0x0A,0x1A,0x0A};
  unsigned char ihdr[13];
  uLongf zlen = compressBound((uLong)raw.size());
  std::vector<unsigned char> z(zlen);
  FILE* f;
  bool ok;

  if (compress2(z.data(), &zlen, raw.data(), (uLong)raw.size(), level) != Z_OK)
    return false;

  ssPutBE32(ihdr, (uint32_t)w);
  ssPutBE32(ihdr + 4, (uint32_t)h);
  ihdr[8] = 8;   // 位元深度
  ihdr[9] = 2;   // RGB
  ihdr[10] = 0;
  ihdr[11] = 0;
  ihdr[12] = 0;

  f = fopen(path, "wb");   // wb = 同名無條件覆蓋
  if (f == nullptr)
    return false;

  ok = fwrite(sig, 1, 8, f) == 8 &&
       ssWriteChunk(f, "IHDR", ihdr, 13) &&
       ssWriteChunk(f, "IDAT", z.data(), (uint32_t)zlen) &&
       ssWriteChunk(f, "IEND", nullptr, 0);

  if (fclose(f) != 0)
    ok = false;
  return ok;
}

// 整塊資料直接寫成檔案 (給 jpg 用)
static bool ssWriteFile(const char* path, const uint8_t* data, size_t len)
{
  FILE* f = fopen(path, "wb");   // wb = 同名無條件覆蓋
  if (f == nullptr)
    return false;
  bool ok = fwrite(data, 1, len, f) == len;
  if (fclose(f) != 0)
    ok = false;
  return ok;
}
// ===== 擷圖功能(新增) 結束 =====

// 8 colours (1 bit per component)
static const rfb::PixelFormat verylowColourPF(8, 3,false, true,
                                              1, 1, 1, 2, 1, 0);
// 64 colours (2 bits per component)
static const rfb::PixelFormat lowColourPF(8, 6, false, true,
                                          3, 3, 3, 4, 2, 0);
// 256 colours (2-3 bits per component)
static const rfb::PixelFormat mediumColourPF(8, 8, false, true,
                                             7, 7, 3, 5, 2, 0);

// Time new bandwidth estimates are weighted against (in ms)
static const unsigned bpsEstimateWindow = 1000;

CConn::CConn()
  : serverPort(0), sock(nullptr), desktop(nullptr),
    updateCount(0), pixelCount(0),
    lastServerEncoding((unsigned int)-1), bpsEstimate(20000000),
    inUpdate(false)
{
  setShared(::shared);

  supportsLocalCursor = true;
  supportsCursorPosition = true;
  supportsDesktopResize = true;
  supportsLEDState = true;

  if (customCompressLevel)
    setCompressLevel(::compressLevel);

  setQualityLevel(::qualityLevel);

  OptionsDialog::addCallback(handleOptions, this);
}

CConn::~CConn()
{
  close();

  OptionsDialog::removeCallback(handleOptions);
  Fl::remove_timeout(handleUpdateTimeout, this);
  Fl::remove_timeout(handleScreenshotTimeout, this);  // 擷圖(新增)

  if (desktop)
    delete desktop;

  if (sock) {
    struct timeval now;

    sock->shutdown();

    // Do a graceful close by waiting for the peer (up to 250 ms)
    // FIXME: should do this asynchronously
    gettimeofday(&now, nullptr);
    while (core::msSince(&now) < 250) {
      bool done;

      done = false;
      while (true) {
        try {
          sock->inStream().skip(sock->inStream().avail());
          if (!sock->inStream().hasData(1))
            break;
        } catch (std::exception&) {
          done = true;
          break;
        }
      }

      if (done)
        break;

  #ifdef WIN32
      Sleep(10);
  #else
      usleep(10000);
  #endif
    }

    Fl::remove_fd(sock->getFd());

    delete sock;
  }
}

void CConn::connect(const char* vncServerName, network::Socket* socket)
{
  sock = socket;
  if(sock == nullptr) {
    try {
#ifndef WIN32
      if (strchr(vncServerName, '/') != nullptr) {
        sock = new network::UnixSocket(vncServerName);
        serverHost = sock->getPeerAddress();
        vlog.info(_("Connected to socket %s"), serverHost.c_str());
      } else
#endif
      {
        network::getHostAndPort(vncServerName, &serverHost, &serverPort);

        sock = new network::TcpSocket(serverHost.c_str(), serverPort);
        vlog.info(_("Connected to host %s port %d"),
                  serverHost.c_str(), serverPort);
      }
    } catch (std::exception& e) {
      vlog.error("%s", e.what());
      abort_connection(_("Failed to connect to \"%s\":\n\n%s"),
                       vncServerName, e.what());
      return;
    }
  }

  Fl::add_fd(sock->getFd(), FL_READ | FL_EXCEPT, socketEvent, this);

  setServerName(serverHost.c_str());
  setStreams(&sock->inStream(), &sock->outStream());

  initialiseProtocol();
}

std::string CConn::connectionInfo()
{
  std::string infoText;

  char pfStr[100];

  infoText += core::format(_("Desktop name: %.80s"), server.name());
  infoText += "\n";

  infoText += core::format(_("Host: %.80s port: %d"),
                           serverHost.c_str(), serverPort);
  infoText += "\n";

  infoText += core::format(_("Size: %d x %d"),
                           server.width(), server.height());
  infoText += "\n";

  // TRANSLATORS: Will be filled in with a string describing the
  // protocol pixel format in a fairly language neutral way
  server.pf().print(pfStr, 100);
  infoText += core::format(_("Pixel format: %s"), pfStr);
  infoText += "\n";

  infoText += core::format(_("Requested encoding: %s"),
                           rfb::encodingName(getPreferredEncoding()));
  infoText += "\n";

  infoText += core::format(_("Last used encoding: %s"),
                           rfb::encodingName(lastServerEncoding));
  infoText += "\n";

  infoText += core::format(_("Line speed estimate: %d kbit/s"),
                           (int)(bpsEstimate / 1000));
  infoText += "\n";

  infoText += core::format(_("Protocol version: %d.%d"),
                           server.majorVersion, server.minorVersion);
  infoText += "\n";

  infoText += core::format(_("Security method: %s"),
                           rfb::secTypeName(csecurity->getType()));
  infoText += "\n";

  return infoText;
}

unsigned CConn::getUpdateCount()
{
  return updateCount;
}

unsigned CConn::getPixelCount()
{
  return pixelCount;
}

unsigned CConn::getPosition()
{
  return sock->inStream().pos();
}

void CConn::socketEvent(FL_SOCKET fd, void *data)
{
  CConn *cc;
  static bool recursing = false;
  int when;

  assert(data);
  cc = (CConn*)data;

  // I don't think processMsg() is recursion safe, so add this check
  assert(!recursing);

  recursing = true;
  Fl::remove_fd(fd);

  try {
    // We might have been called to flush unwritten socket data
    cc->sock->outStream().flush();

    cc->getOutStream()->cork(true);

    // processMsg() only processes one message, so we need to loop
    // until the buffers are empty or things will stall.
    while (cc->processMsg()) {

      // Make sure that the FLTK handling and the timers gets some CPU
      // time in case of back to back messages
      Fl::check();
      core::Timer::checkTimeouts();

      // Also check if we need to stop reading and terminate
      if (should_disconnect())
        break;
    }

    cc->getOutStream()->cork(false);
  } catch (rdr::end_of_stream& e) {
    vlog.info("%s", e.what());
    if (!cc->desktop) {
      vlog.error(_("The connection was dropped by the server before "
                   "the session could be established."));
      abort_connection(_("The connection was dropped by the server "
                       "before the session could be established."));
    } else {
      disconnect();
    }
  } catch (rfb::auth_cancelled& e) {
    vlog.info("%s", e.what());
    disconnect();
  } catch (rfb::auth_error& e) {
    cc->resetPassword();
    vlog.error(_("Authentication failed: %s"), e.what());
    abort_connection(_("Failed to authenticate with the server. Reason "
                       "given by the server:\n\n%s"), e.what());
  } catch (std::exception& e) {
    vlog.error("%s", e.what());
    abort_connection_with_unexpected_error(e);
  }

  when = FL_READ | FL_EXCEPT;
  if (cc->sock->outStream().hasBufferedData())
    when |= FL_WRITE;

  Fl::add_fd(fd, when, socketEvent, data);
  recursing = false;
}

void CConn::resetPassword()
{
    dlg.resetPassword();
}

////////////////////// CConnection callback methods //////////////////////

bool CConn::showMsgBox(rfb::MsgBoxFlags flags, const char *title,
                       const char *text)
{
    return dlg.showMsgBox(flags, title, text);
}

void CConn::getUserPasswd(bool secure, std::string *user,
                          std::string *password)
{
    dlg.getUserPasswd(secure, user, password);
}

// initDone() is called when the serverInit message has been received.  At
// this point we create the desktop window and display it.  We also tell the
// server the pixel format and encodings to use and request the first update.
void CConn::initDone()
{
  // If using AutoSelect with old servers, start in FullColor
  // mode. See comment in autoSelectFormatAndEncoding. 
  if (server.beforeVersion(3, 8) && autoSelect)
    fullColour.setParam(true);

  desktop = new DesktopWindow(server.width(), server.height(), this);
  fullColourPF = desktop->getPreferredPF();

  // Force a switch to the format and encoding we'd like
  updateEncoding();
  updatePixelFormat();

  // ===== 擷圖功能(新增): 連線完成後,每 screenshotSec 秒擷圖一次 =====
  if (screenshotSec > 0)
    Fl::add_timeout((double)screenshotSec, handleScreenshotTimeout, this);
}

void CConn::setExtendedDesktopSize(unsigned reason, unsigned result,
                                   int w, int h,
                                   const rfb::ScreenSet& layout)
{
  CConnection::setExtendedDesktopSize(reason, result, w, h, layout);

  if (reason == rfb::reasonClient)
    desktop->setDesktopSizeDone(result);
}

// setName() is called when the desktop name changes
void CConn::setName(const char* name)
{
  CConnection::setName(name);
  desktop->updateCaption();
}

// framebufferUpdateStart() is called at the beginning of an update.
// Here we try to send out a new framebuffer update request so that the
// next update can be sent out in parallel with us decoding the current
// one.
void CConn::framebufferUpdateStart()
{
  CConnection::framebufferUpdateStart();

  // For bandwidth estimate
  gettimeofday(&updateStartTime, nullptr);
  updateStartPos = sock->inStream().pos();
  inUpdate = true;   // 擷圖(新增)

  // Update the screen prematurely for very slow updates
  Fl::add_timeout(1.0, handleUpdateTimeout, this);
}

// framebufferUpdateEnd() is called at the end of an update.
// For each rectangle, the FdInStream will have timed the speed
// of the connection, allowing us to select format and encoding
// appropriately, and then request another incremental update.
void CConn::framebufferUpdateEnd()
{
  unsigned long long elapsed, bps, weight;
  struct timeval now;

  CConnection::framebufferUpdateEnd();

  updateCount++;
  inUpdate = false;  // 擷圖(新增)

  // Calculate bandwidth everything managed to maintain during this update
  gettimeofday(&now, nullptr);
  elapsed = (now.tv_sec - updateStartTime.tv_sec) * 1000000;
  elapsed += now.tv_usec - updateStartTime.tv_usec;
  if (elapsed == 0)
    elapsed = 1;
  bps = (unsigned long long)(sock->inStream().pos() -
                             updateStartPos) * 8 *
                            1000000 / elapsed;
  // Allow this update to influence things more the longer it took, to a
  // maximum of 20% of the new value.
  weight = elapsed * 1000 / bpsEstimateWindow;
  if (weight > 200000)
    weight = 200000;
  bpsEstimate = ((bpsEstimate * (1000000 - weight)) +
                 (bps * weight)) / 1000000;

  Fl::remove_timeout(handleUpdateTimeout, this);
  desktop->updateWindow();

  // Compute new settings based on updated bandwidth values
  if (autoSelect) {
    updateEncoding();
    updateQualityLevel();
    updatePixelFormat();
  }
}

// The rest of the callbacks are fairly self-explanatory...

void CConn::bell()
{
  fl_beep();
}

bool CConn::dataRect(const core::Rect& r, int encoding)
{
  bool ret;

  if (encoding != rfb::encodingCopyRect)
    lastServerEncoding = encoding;

  ret = CConnection::dataRect(r, encoding);

  if (ret)
    pixelCount += r.area();

  return ret;
}

void CConn::setCursor(int width, int height, const core::Point& hotspot,
                      const uint8_t* data)
{
  CConnection::setCursor(width, height, hotspot, data);

  desktop->setCursor();
}

void CConn::setCursorPos(const core::Point& pos)
{
  desktop->setCursorPos(pos);
}

void CConn::setLEDState(unsigned int state)
{
  CConnection::setLEDState(state);

  desktop->setLEDState(state);
}

void CConn::handleClipboardRequest()
{
  desktop->handleClipboardRequest();
}

void CConn::handleClipboardAnnounce(bool available)
{
  desktop->handleClipboardAnnounce(available);
}

void CConn::handleClipboardData(const char* data)
{
  desktop->handleClipboardData(data);
}


////////////////////// Internal methods //////////////////////

void CConn::resizeFramebuffer()
{
  desktop->resizeFramebuffer(server.width(), server.height());
}

void CConn::updateEncoding()
{
  int encNum;

  if (autoSelect)
    encNum = rfb::encodingTight;
  else
    encNum = rfb::encodingNum(::preferredEncoding.getValueStr().c_str());

  if (encNum != -1)
    setPreferredEncoding(encNum);
}

void CConn::updateCompressLevel()
{
  if (customCompressLevel)
    setCompressLevel(::compressLevel);
  else
    setCompressLevel(-1);
}

void CConn::updateQualityLevel()
{
  int newQualityLevel;

  if (!autoSelect)
    newQualityLevel = ::qualityLevel;
  else {
    // Above 16Mbps (i.e. LAN), we choose the second highest JPEG
    // quality, which should be perceptually lossless. If the bandwidth
    // is below that, we choose a more lossy JPEG quality.

    if (bpsEstimate > 16000000)
      newQualityLevel = 8;
    else
      newQualityLevel = 6;

    if (newQualityLevel != getQualityLevel()) {
      vlog.info(_("Throughput %d kbit/s - changing to quality %d"),
                (int)(bpsEstimate/1000), newQualityLevel);
    }
  }

  setQualityLevel(newQualityLevel);
}

void CConn::updatePixelFormat()
{
  bool useFullColour;
  rfb::PixelFormat pf;

  if (server.beforeVersion(3, 8)) {
    // Xvnc from TightVNC 1.2.9 sends out FramebufferUpdates with
    // cursors "asynchronously". If this happens in the middle of a
    // pixel format change, the server will encode the cursor with
    // the old format, but the client will try to decode it
    // according to the new format. This will lead to a
    // crash. Therefore, we do not allow automatic format change for
    // old servers.
    return;
  }

  useFullColour = fullColour;

  // If the bandwidth drops below 256 Kbps, we switch to palette mode.
  if (autoSelect) {
    useFullColour = (bpsEstimate > 256000);
    if (useFullColour != (server.pf() == fullColourPF)) {
      if (useFullColour)
        vlog.info(_("Throughput %d kbit/s - full color is now enabled"),
                  (int)(bpsEstimate/1000));
      else
        vlog.info(_("Throughput %d kbit/s - full color is now disabled"),
                  (int)(bpsEstimate/1000));
    }
  }

  if (useFullColour) {
    pf = fullColourPF;
  } else {
    if (lowColourLevel == 0)
      pf = verylowColourPF;
    else if (lowColourLevel == 1)
      pf = lowColourPF;
    else
      pf = mediumColourPF;
  }

  if (pf != server.pf()) {
    char str[256];
    pf.print(str, 256);
    vlog.info(_("Using pixel format %s"),str);
    setPF(pf);
  }
}

void CConn::handleOptions(void *data)
{
  CConn *self = (CConn*)data;

  self->updateEncoding();
  self->updateCompressLevel();
  self->updateQualityLevel();
  self->updatePixelFormat();
}

void CConn::handleUpdateTimeout(void *data)
{
  CConn *self = (CConn *)data;

  assert(self);

  self->desktop->updateWindow();

  Fl::repeat_timeout(1.0, handleUpdateTimeout, data);
}


// ===== 擷圖功能(新增) 開始 =====

void CConn::saveScreenshot()
{
  // 還沒連上或已斷線 -> 跳過
  if (sock == nullptr || desktop == nullptr)
    return;

  auto* fb = getFramebuffer();
  if (fb == nullptr)
    return;

  int w = fb->width();
  int h = fb->height();
  if (w <= 0 || h <= 0)
    return;

  if (!ssMakeDirs(screenshotDir)) {
    vlog.error("Screenshot: cannot create folder \"%s\"",
               screenshotDir.c_str());
    return;
  }

  int stride = 0;
  const uint8_t* src = fb->getBuffer(core::Rect(0, 0, w, h), &stride);
  if (src == nullptr)
    return;

  const rfb::PixelFormat& pf = fb->getPF();

  // 檔名 yymmdd_hhmmss
  char name[32];
  time_t t = time(nullptr);
  struct tm* lt = localtime(&t);
  if (lt == nullptr)
    return;
  strftime(name, sizeof(name), "%y%m%d_%H%M%S", lt);

  std::string path = screenshotDir;
  if (!path.empty() && path.back() != '\\' && path.back() != '/') {
#ifdef WIN32
    path += '\\';
#else
    path += '/';
#endif
  }
  path += name;
  path += (screenshotFormat == 1) ? ".jpg" : ".png";

  bool ok;

  if (screenshotFormat == 1) {
    // ---- JPG: 用 TigerVNC 內建的 JpegCompressor ----
    rfb::JpegCompressor jc;
    jc.setFineQualityLevel(screenshotQuality, 0);
    jc.compress(src, stride, core::Rect(0, 0, w, h), pf);
    ok = ssWriteFile(path.c_str(), jc.data(), jc.length());
  } else {
    // ---- PNG ----
    size_t bytesPerPixel = pf.bpp / 8;
    size_t rowBytes = 1 + (size_t)w * 3;

    std::vector<unsigned char> raw(rowBytes * (size_t)h);
    for (int y = 0; y < h; y++) {
      unsigned char* row = &raw[rowBytes * (size_t)y];
      pf.rgbFromBuffer(row + 1, src + (size_t)y * stride * bytesPerPixel, w);
      if (screenshotFilter == 1) {
        row[0] = 1;   // PNG 濾鏡 1 = Sub (從右往左,每個值減去左邊像素)
        for (size_t i = (size_t)w * 3; i >= 4; i--)
          row[i] = (unsigned char)(row[i] - row[i - 3]);
      } else {
        row[0] = 0;   // 不用濾鏡
      }
    }
    ok = ssWritePNG(path.c_str(), w, h, raw, screenshotZlib);
  }

  if (ok)
    vlog.info("Screenshot saved: %s", path.c_str());
  else
    vlog.error("Screenshot: failed to write \"%s\"", path.c_str());
}

void CConn::handleScreenshotTimeout(void *data)
{
  CConn *self = (CConn *)data;

  assert(self);

  // 畫面正在更新中 -> 0.1 秒後再試,避免存到半張圖
  if (self->inUpdate) {
    Fl::repeat_timeout(0.1, handleScreenshotTimeout, data);
    return;
  }

  try {
    self->saveScreenshot();
  } catch (std::exception& e) {
    vlog.error("Screenshot: %s", e.what());
  }

  Fl::repeat_timeout((double)screenshotSec, handleScreenshotTimeout, data);
}
// ===== 擷圖功能(新增) 結束 =====
