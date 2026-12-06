//! Shared zero-float archive, hashing, `.npy`, exact JSON, and integer arithmetic utilities.
//!
//! Designed strictly within `omega_mub_math`'s locked dependency closure (`flate2`, `sha2`,
//! `num-bigint`, `num-rational`, `num-traits`) so `Cargo.lock` stays byte-identical.
//! Supports both in-memory and streaming cross-platform positioned-read Central-Directory ZIP
//! reading, Git LFS pointer detection, NumPy `.npy` v1.0 `<i8` 2D decoding, and verbatim
//! RFC 8259 JSON parsing with zero floating-point conversions.
//!
//! AuthorityEffect: None.

// Shared crate-internal I/O utilities consumed across Stage 1A (F04-F07) and Stage 1B (F10).
#![allow(dead_code)]

use std::collections::BTreeMap;
use std::fs::File;
use std::io::{self, Read};
use std::path::Path;

use flate2::read::{DeflateDecoder, GzDecoder};
use flate2::Crc;
use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use sha2::{Digest, Sha256};

pub(crate) const LFS_HEADER_LINE: &str = "version https://git-lfs.github.com/spec/v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LfsPointer {
    pub oid_sha256: String,
    pub size: u64,
}

/// Detect and parse a Git LFS v1 pointer payload (accepting both LF and CRLF line endings).
pub(crate) fn parse_lfs_pointer(bytes: &[u8]) -> Option<LfsPointer> {
    if bytes.len() > 1024 {
        return None;
    }
    let text = std::str::from_utf8(bytes).ok()?;
    let mut lines = text.lines();
    if lines.next() != Some(LFS_HEADER_LINE) {
        return None;
    }
    let mut oid_sha256: Option<String> = None;
    let mut size: Option<u64> = None;
    for line in lines {
        if let Some(rest) = line.strip_prefix("oid sha256:") {
            let trimmed = rest.trim();
            if trimmed.len() == 64 && trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
                oid_sha256 = Some(trimmed.to_ascii_lowercase());
            }
        } else if let Some(rest) = line.strip_prefix("size ") {
            if let Ok(parsed) = rest.trim().parse::<u64>() {
                size = Some(parsed);
            }
        }
    }
    Some(LfsPointer {
        oid_sha256: oid_sha256?,
        size: size?,
    })
}

/// Check if an on-disk file is a Git LFS pointer without loading large archives into memory.
pub(crate) fn detect_lfs_pointer_file(path: &Path) -> Result<Option<LfsPointer>, String> {
    let meta = std::fs::metadata(path)
        .map_err(|err| format!("failed to stat {}: {err}", path.display()))?;
    if meta.len() > 1024 {
        return Ok(None);
    }
    let bytes =
        std::fs::read(path).map_err(|err| format!("failed to read {}: {err}", path.display()))?;
    Ok(parse_lfs_pointer(&bytes))
}

/// Lowercase hexadecimal SHA-256 digest of an in-memory byte slice.
pub(crate) fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    format_hex(&hasher.finalize())
}

/// Streaming lowercase hexadecimal SHA-256 digest of an on-disk file (64 KiB buffer).
pub(crate) fn sha256_reader(mut file: impl Read) -> Result<String, String> {
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 65_536];
    loop {
        let n = file
            .read(&mut buf)
            .map_err(|err| format!("failed hashing archive: {err}"))?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(format_hex(&hasher.finalize()))
}

fn format_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Decompress a gzip stream completely into memory.
pub(crate) fn gunzip_bytes(bytes: &[u8]) -> Result<Vec<u8>, String> {
    let mut decoder = GzDecoder::new(bytes);
    let mut out = Vec::new();
    decoder
        .read_to_end(&mut out)
        .map_err(|err| format!("gzip decompression failed: {err}"))?;
    Ok(out)
}

// ---------------------------------------------------------------------------
// Central-Directory ZIP readers (in-memory & streaming positioned reads)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ZipEntry {
    pub name: String,
    pub method: u16,
    pub flags: u16,
    pub crc32: u32,
    pub comp_size: u64,
    pub uncomp_size: u64,
    pub local_header_offset: u64,
}

fn read_u16_le(buf: &[u8], off: usize) -> Result<u16, String> {
    let slice = buf
        .get(off..off + 2)
        .ok_or_else(|| "unexpected EOF reading u16".to_string())?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(buf: &[u8], off: usize) -> Result<u32, String> {
    let slice = buf
        .get(off..off + 4)
        .ok_or_else(|| "unexpected EOF reading u32".to_string())?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn validate_zip_member_name(name: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err("ZIP contains an empty member name".to_string());
    }
    if name.contains('\0') {
        return Err(format!("ZIP member name contains NUL byte: {name:?}"));
    }
    if name.starts_with('/') || name.starts_with('\\') || name.contains('\\') {
        return Err(format!(
            "ZIP member path rejected (absolute or backslash): {name}"
        ));
    }
    for component in name.split('/') {
        if component == ".." {
            return Err(format!("ZIP member path traversal rejected: {name}"));
        }
    }
    Ok(())
}

struct EocdInfo {
    total_entries: usize,
    cd_size: u64,
    cd_offset: u64,
}

fn parse_eocd(tail: &[u8], total_len: u64) -> Result<EocdInfo, String> {
    if tail.len() < 22 {
        return Err("ZIP archive too small to contain EOCD".to_string());
    }
    let mut pos = tail.len() - 22;
    loop {
        if &tail[pos..pos + 4] == b"PK\x05\x06" {
            let comment_len = read_u16_le(tail, pos + 20)? as usize;
            if pos + 22 + comment_len == tail.len() {
                let disk_num = read_u16_le(tail, pos + 4)?;
                let cd_disk = read_u16_le(tail, pos + 6)?;
                let disk_entries = read_u16_le(tail, pos + 8)?;
                let total_entries = read_u16_le(tail, pos + 10)?;
                let cd_size = read_u32_le(tail, pos + 12)? as u64;
                let cd_offset = read_u32_le(tail, pos + 16)? as u64;
                if disk_num != 0 || cd_disk != 0 || disk_entries != total_entries {
                    return Err("multi-disk ZIP archives are not supported".to_string());
                }
                if total_entries == u16::MAX
                    || cd_size == u32::MAX as u64
                    || cd_offset == u32::MAX as u64
                {
                    return Err("ZIP64 EOCD sentinel encountered (not supported)".to_string());
                }
                if cd_offset
                    .checked_add(cd_size)
                    .map_or(true, |end| end > total_len)
                {
                    return Err("ZIP central directory extends past end of archive".to_string());
                }
                return Ok(EocdInfo {
                    total_entries: total_entries as usize,
                    cd_size,
                    cd_offset,
                });
            }
        }
        if pos == 0 {
            break;
        }
        pos -= 1;
    }
    Err("ZIP End of Central Directory signature not found".to_string())
}

fn parse_central_directory(
    cd_bytes: &[u8],
    expected_entries: usize,
    total_len: u64,
) -> Result<(Vec<ZipEntry>, BTreeMap<String, usize>), String> {
    let mut entries = Vec::with_capacity(expected_entries);
    let mut index = BTreeMap::new();
    let mut pos = 0usize;
    for entry_idx in 0..expected_entries {
        if cd_bytes.get(pos..pos + 4) != Some(b"PK\x01\x02".as_slice()) {
            return Err(format!(
                "invalid ZIP central directory signature at entry {entry_idx}"
            ));
        }
        let flags = read_u16_le(cd_bytes, pos + 8)?;
        let method = read_u16_le(cd_bytes, pos + 10)?;
        let crc32 = read_u32_le(cd_bytes, pos + 16)?;
        let comp_size = read_u32_le(cd_bytes, pos + 20)? as u64;
        let uncomp_size = read_u32_le(cd_bytes, pos + 24)? as u64;
        let name_len = read_u16_le(cd_bytes, pos + 28)? as usize;
        let extra_len = read_u16_le(cd_bytes, pos + 30)? as usize;
        let comment_len = read_u16_le(cd_bytes, pos + 32)? as usize;
        let local_header_offset = read_u32_le(cd_bytes, pos + 42)? as u64;
        if comp_size == u32::MAX as u64
            || uncomp_size == u32::MAX as u64
            || local_header_offset == u32::MAX as u64
        {
            return Err("ZIP64 entry sentinel encountered (not supported)".to_string());
        }

        let name_start = pos + 46;
        let name_end = name_start + name_len;
        let name_slice = cd_bytes
            .get(name_start..name_end)
            .ok_or_else(|| "truncated ZIP central directory member name".to_string())?;
        let name = std::str::from_utf8(name_slice)
            .map_err(|err| format!("non-UTF-8 ZIP member name: {err}"))?
            .to_string();
        validate_zip_member_name(&name)?;

        if local_header_offset
            .checked_add(30)
            .map_or(true, |end| end > total_len)
        {
            return Err(format!("ZIP local header offset out of bounds for {name}"));
        }
        if index.contains_key(&name) {
            return Err(format!("duplicate ZIP member name: {name}"));
        }

        let next_pos = name_end
            .checked_add(extra_len)
            .and_then(|v| v.checked_add(comment_len))
            .ok_or_else(|| "ZIP central directory offset overflow".to_string())?;
        if next_pos > cd_bytes.len() {
            return Err("truncated ZIP central directory record".to_string());
        }
        pos = next_pos;

        index.insert(name.clone(), entries.len());
        entries.push(ZipEntry {
            name,
            method,
            flags,
            crc32,
            comp_size,
            uncomp_size,
            local_header_offset,
        });
    }
    Ok((entries, index))
}

fn decompress_entry_payload(entry: &ZipEntry, comp_data: &[u8]) -> Result<Vec<u8>, String> {
    if comp_data.len() as u64 != entry.comp_size {
        return Err(format!(
            "ZIP member {} compressed length mismatch: got {}, expected {}",
            entry.name,
            comp_data.len(),
            entry.comp_size
        ));
    }
    let out = match entry.method {
        0 => comp_data.to_vec(),
        8 => {
            let mut decoder = DeflateDecoder::new(comp_data);
            let mut buf = Vec::with_capacity(entry.uncomp_size.min(64 * 1024 * 1024) as usize);
            decoder
                .read_to_end(&mut buf)
                .map_err(|err| format!("DEFLATE error on ZIP member {}: {err}", entry.name))?;
            buf
        }
        other => {
            return Err(format!(
                "unsupported ZIP compression method {other} for member {}",
                entry.name
            ));
        }
    };
    if out.len() as u64 != entry.uncomp_size {
        return Err(format!(
            "ZIP member {} uncompressed size mismatch: got {}, expected {}",
            entry.name,
            out.len(),
            entry.uncomp_size
        ));
    }
    let mut crc = Crc::new();
    crc.update(&out);
    if crc.sum() != entry.crc32 {
        return Err(format!(
            "ZIP member {} CRC-32 mismatch: got {:#010x}, expected {:#010x}",
            entry.name,
            crc.sum(),
            entry.crc32
        ));
    }
    Ok(out)
}

/// In-memory Central-Directory ZIP reader (handles nested `.npz` and small-to-medium ZIPs).
pub(crate) struct ZipBytesArchive<'a> {
    bytes: &'a [u8],
    entries: Vec<ZipEntry>,
    index: BTreeMap<String, usize>,
}

impl<'a> ZipBytesArchive<'a> {
    pub(crate) fn from_bytes(bytes: &'a [u8]) -> Result<Self, String> {
        let total_len = bytes.len() as u64;
        let tail_start = bytes.len().saturating_sub(65_557);
        let eocd = parse_eocd(&bytes[tail_start..], total_len)?;
        let cd_start = eocd.cd_offset as usize;
        let cd_end = cd_start + eocd.cd_size as usize;
        let cd_slice = bytes
            .get(cd_start..cd_end)
            .ok_or_else(|| "ZIP central directory out of bounds".to_string())?;
        let (entries, index) = parse_central_directory(cd_slice, eocd.total_entries, total_len)?;
        Ok(Self {
            bytes,
            entries,
            index,
        })
    }

    pub(crate) fn entries(&self) -> &[ZipEntry] {
        &self.entries
    }

    pub(crate) fn entry(&self, name: &str) -> Option<&ZipEntry> {
        self.index.get(name).map(|&idx| &self.entries[idx])
    }

    pub(crate) fn read_member_raw_slice(&self, entry: &ZipEntry) -> Result<&'a [u8], String> {
        let off = entry.local_header_offset as usize;
        if self.bytes.get(off..off + 4) != Some(b"PK\x03\x04".as_slice()) {
            return Err(format!(
                "invalid ZIP local file header signature for {}",
                entry.name
            ));
        }
        let local_name_len = read_u16_le(self.bytes, off + 26)? as usize;
        let local_extra_len = read_u16_le(self.bytes, off + 28)? as usize;
        let data_start = off
            .checked_add(30)
            .and_then(|v| v.checked_add(local_name_len))
            .and_then(|v| v.checked_add(local_extra_len))
            .ok_or_else(|| format!("ZIP local header overflow for {}", entry.name))?;
        let data_end = data_start
            .checked_add(entry.comp_size as usize)
            .ok_or_else(|| format!("ZIP payload length overflow for {}", entry.name))?;
        self.bytes
            .get(data_start..data_end)
            .ok_or_else(|| format!("ZIP member {} payload extends past EOF", entry.name))
    }

    pub(crate) fn read_member_entry(&self, entry: &ZipEntry) -> Result<Vec<u8>, String> {
        let comp = self.read_member_raw_slice(entry)?;
        decompress_entry_payload(entry, comp)
    }

    pub(crate) fn read_member(&self, name: &str) -> Result<Vec<u8>, String> {
        let entry = self
            .entry(name)
            .ok_or_else(|| format!("ZIP member not found: {name}"))?;
        self.read_member_entry(entry)
    }
}

/// Fill `buf` completely starting at `offset` using a positioned-read primitive
/// `read_at(dst, off) -> io::Result<usize>` that may return short reads or `Interrupted`.
///
/// Advances `offset.checked_add(filled as u64)` explicitly on every iteration so
/// concurrent workers sharing `&File` never rely on an implicit cursor.
pub(crate) fn read_exact_at_loop<F>(
    mut buf: &mut [u8],
    offset: u64,
    mut read_at: F,
) -> io::Result<()>
where
    F: FnMut(&mut [u8], u64) -> io::Result<usize>,
{
    let mut filled: usize = 0;
    while !buf.is_empty() {
        let current_offset = offset.checked_add(filled as u64).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                "positioned read offset overflow",
            )
        })?;
        match read_at(buf, current_offset) {
            Ok(0) => {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "failed to fill whole buffer during positioned read",
                ));
            }
            Ok(n) => {
                if n > buf.len() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "positioned read returned more bytes than buffer length",
                    ));
                }
                filled = filled.checked_add(n).ok_or_else(|| {
                    io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "positioned read filled byte count overflow",
                    )
                })?;
                buf = &mut buf[n..];
            }
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(err),
        }
    }
    Ok(())
}

#[cfg(unix)]
fn read_file_exact_at(file: &File, buf: &mut [u8], offset: u64) -> io::Result<()> {
    use std::os::unix::fs::FileExt;
    file.read_exact_at(buf, offset)
}

#[cfg(windows)]
fn read_file_exact_at(file: &File, buf: &mut [u8], offset: u64) -> io::Result<()> {
    use std::os::windows::fs::FileExt;
    read_exact_at_loop(buf, offset, |dst, off| file.seek_read(dst, off))
}

#[cfg(not(any(unix, windows)))]
fn read_file_exact_at(
    file: &File,
    io_lock: &std::sync::Mutex<()>,
    buf: &mut [u8],
    offset: u64,
) -> io::Result<()> {
    use std::io::{Seek, SeekFrom};
    let _guard = io_lock
        .lock()
        .map_err(|_| io::Error::other("positioned-read fallback lock poisoned"))?;
    read_exact_at_loop(buf, offset, |dst, off| {
        let mut f = file;
        f.seek(SeekFrom::Start(off))?;
        f.read(dst)
    })
}

/// Streaming Central-Directory ZIP reader backed by cross-platform positioned reads
/// (`pread` on Unix, `seek_read` loop on Windows, mutex-serialized `Seek + Read` elsewhere).
///
/// Shares safely across `std::thread::scope` workers (`File` is `Sync` on Unix and Windows)
/// and keeps peak memory low even on 184+ MiB archives such as `family-minimum.zip`.
pub(crate) struct ZipFileArchive {
    file: File,
    #[cfg(not(any(unix, windows)))]
    io_lock: std::sync::Mutex<()>,
    file_len: u64,
    entries: Vec<ZipEntry>,
    index: BTreeMap<String, usize>,
}

impl ZipFileArchive {
    #[cfg(any(unix, windows))]
    fn read_at_exact(&self, buf: &mut [u8], offset: u64) -> io::Result<()> {
        read_file_exact_at(&self.file, buf, offset)
    }

    #[cfg(not(any(unix, windows)))]
    fn read_at_exact(&self, buf: &mut [u8], offset: u64) -> io::Result<()> {
        read_file_exact_at(&self.file, &self.io_lock, buf, offset)
    }

    pub(crate) fn open(path: &Path) -> Result<Self, String> {
        let file = File::open(path)
            .map_err(|err| format!("failed to open ZIP {}: {err}", path.display()))?;
        Self::from_file(file, path)
    }

    pub(crate) fn from_file(file: File, path: &Path) -> Result<Self, String> {
        #[cfg(not(any(unix, windows)))]
        let io_lock = std::sync::Mutex::new(());
        let file_len = file
            .metadata()
            .map_err(|err| format!("failed to stat ZIP {}: {err}", path.display()))?
            .len();
        if file_len < 22 {
            return Err(format!(
                "ZIP {} too small ({file_len} bytes)",
                path.display()
            ));
        }
        let tail_len = file_len.min(65_557) as usize;
        let tail_off = file_len - tail_len as u64;
        let mut tail = vec![0u8; tail_len];
        #[cfg(any(unix, windows))]
        let tail_res = read_file_exact_at(&file, &mut tail, tail_off);
        #[cfg(not(any(unix, windows)))]
        let tail_res = read_file_exact_at(&file, &io_lock, &mut tail, tail_off);
        tail_res.map_err(|err| format!("failed reading EOCD of {}: {err}", path.display()))?;
        let eocd = parse_eocd(&tail, file_len)?;
        let mut cd_bytes = vec![0u8; eocd.cd_size as usize];
        #[cfg(any(unix, windows))]
        let cd_res = read_file_exact_at(&file, &mut cd_bytes, eocd.cd_offset);
        #[cfg(not(any(unix, windows)))]
        let cd_res = read_file_exact_at(&file, &io_lock, &mut cd_bytes, eocd.cd_offset);
        cd_res.map_err(|err| {
            format!(
                "failed reading central directory of {}: {err}",
                path.display()
            )
        })?;
        let (entries, index) = parse_central_directory(&cd_bytes, eocd.total_entries, file_len)?;
        Ok(Self {
            file,
            #[cfg(not(any(unix, windows)))]
            io_lock,
            file_len,
            entries,
            index,
        })
    }

    pub(crate) fn entries(&self) -> &[ZipEntry] {
        &self.entries
    }

    pub(crate) fn entry(&self, name: &str) -> Option<&ZipEntry> {
        self.index.get(name).map(|&idx| &self.entries[idx])
    }

    pub(crate) fn read_member_entry(&self, entry: &ZipEntry) -> Result<Vec<u8>, String> {
        let mut local_hdr = [0u8; 30];
        self.read_at_exact(&mut local_hdr, entry.local_header_offset)
            .map_err(|err| format!("failed reading local header for {}: {err}", entry.name))?;
        if &local_hdr[0..4] != b"PK\x03\x04" {
            return Err(format!(
                "invalid ZIP local file header signature for {}",
                entry.name
            ));
        }
        let local_name_len = read_u16_le(&local_hdr, 26)? as u64;
        let local_extra_len = read_u16_le(&local_hdr, 28)? as u64;
        let data_start = entry
            .local_header_offset
            .checked_add(30)
            .and_then(|v| v.checked_add(local_name_len))
            .and_then(|v| v.checked_add(local_extra_len))
            .ok_or_else(|| format!("ZIP local header overflow for {}", entry.name))?;
        let data_end = data_start
            .checked_add(entry.comp_size)
            .ok_or_else(|| format!("ZIP payload overflow for {}", entry.name))?;
        if data_end > self.file_len {
            return Err(format!(
                "ZIP member {} payload extends past EOF",
                entry.name
            ));
        }
        let mut comp = vec![0u8; entry.comp_size as usize];
        self.read_at_exact(&mut comp, data_start)
            .map_err(|err| format!("failed reading payload for {}: {err}", entry.name))?;
        decompress_entry_payload(entry, &comp)
    }

    pub(crate) fn read_member(&self, name: &str) -> Result<Vec<u8>, String> {
        let entry = self
            .entry(name)
            .ok_or_else(|| format!("ZIP member not found: {name}"))?;
        self.read_member_entry(entry)
    }
}

// ---------------------------------------------------------------------------
// NumPy `.npy` v1.0 `<i8` 2D parser
// ---------------------------------------------------------------------------

/// Parse a NumPy `.npy` v1.0 row-major little-endian 64-bit signed integer 2D array.
pub(crate) fn parse_npy_i64_2d(bytes: &[u8]) -> Result<(usize, usize, Vec<i64>), String> {
    if bytes.len() < 10 {
        return Err("NPY buffer too short".to_string());
    }
    if &bytes[0..6] != b"\x93NUMPY" {
        return Err("invalid NPY magic bytes".to_string());
    }
    if bytes[6] != 1 || bytes[7] != 0 {
        return Err(format!(
            "unsupported NPY version {}.{} (expected 1.0)",
            bytes[6], bytes[7]
        ));
    }
    let hlen = u16::from_le_bytes([bytes[8], bytes[9]]) as usize;
    let payload_start = 10 + hlen;
    if payload_start > bytes.len() {
        return Err("NPY header length exceeds buffer size".to_string());
    }
    let header = std::str::from_utf8(&bytes[10..payload_start])
        .map_err(|err| format!("NPY header is not valid ASCII/UTF-8: {err}"))?;
    let (rows, cols) = parse_npy_header(header)?;
    let expected_count = rows
        .checked_mul(cols)
        .ok_or_else(|| "NPY shape element count overflow".to_string())?;
    let expected_bytes = expected_count
        .checked_mul(8)
        .ok_or_else(|| "NPY payload byte count overflow".to_string())?;
    let payload = &bytes[payload_start..];
    if payload.len() != expected_bytes {
        return Err(format!(
            "NPY payload size mismatch for shape ({rows}, {cols}): got {}, expected {expected_bytes}",
            payload.len()
        ));
    }
    let mut values = Vec::with_capacity(expected_count);
    for chunk in payload.chunks_exact(8) {
        values.push(i64::from_le_bytes([
            chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
        ]));
    }
    Ok((rows, cols, values))
}

/// The v1.0 header is a Python dictionary literal. Consume each key and value once
/// so a repeated dtype, storage order, or shape cannot override its checked value.
fn parse_npy_header(header: &str) -> Result<(usize, usize), String> {
    let mut fields = header
        .trim()
        .strip_prefix('{')
        .and_then(|s| s.strip_suffix('}'))
        .ok_or("expected an NPY header dictionary")?
        .trim();
    let mut dtype_seen = false;
    let mut order_seen = false;
    let mut shape = None;
    while !fields.is_empty() {
        let (key, value) = fields
            .split_once(':')
            .ok_or("expected an NPY key and value")?;
        let value = value.trim_start();
        let rest = match key.trim() {
            "'descr'" | "\"descr\"" if !dtype_seen => {
                dtype_seen = true;
                value
                    .strip_prefix("'<i8'")
                    .or_else(|| value.strip_prefix("\"<i8\""))
                    .ok_or("expected NPY dtype <i8")?
            }
            "'fortran_order'" | "\"fortran_order\"" if !order_seen => {
                order_seen = true;
                value
                    .strip_prefix("False")
                    .ok_or("expected row-major NPY array")?
            }
            "'shape'" | "\"shape\"" if shape.is_none() => {
                let (dims, rest) = value
                    .strip_prefix('(')
                    .and_then(|s| s.split_once(')'))
                    .ok_or("expected a shape tuple")?;
                let dims = dims.trim_end();
                let (rows, cols) = dims
                    .strip_suffix(',')
                    .unwrap_or(dims)
                    .split_once(',')
                    .ok_or("expected a two-dimensional shape")?;
                shape = Some((
                    rows.trim().parse().map_err(|_| "invalid NPY row count")?,
                    cols.trim()
                        .parse()
                        .map_err(|_| "invalid NPY column count")?,
                ));
                rest
            }
            key => return Err(format!("unexpected or repeated NPY key {key}")),
        };
        let rest = rest.trim_start();
        fields = if rest.is_empty() {
            rest
        } else {
            rest.strip_prefix(',')
                .ok_or("expected a comma after NPY value")?
                .trim_start()
        };
    }
    if !dtype_seen || !order_seen {
        return Err("NPY dtype or storage order missing".into());
    }
    shape.ok_or_else(|| "NPY shape missing".into())
}

// ---------------------------------------------------------------------------
// Minimal Zero-Float Exact Recursive-Descent JSON Parser
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum JsonValue {
    Null,
    Bool(bool),
    Number(String),
    Str(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    pub(crate) fn as_object(&self) -> Result<&BTreeMap<String, JsonValue>, String> {
        match self {
            JsonValue::Object(map) => Ok(map),
            _ => Err("expected JSON object".to_string()),
        }
    }

    pub(crate) fn as_array(&self) -> Result<&[JsonValue], String> {
        match self {
            JsonValue::Array(items) => Ok(items),
            _ => Err("expected JSON array".to_string()),
        }
    }

    pub(crate) fn as_str(&self) -> Result<&str, String> {
        match self {
            JsonValue::Str(text) => Ok(text.as_str()),
            _ => Err("expected JSON string".to_string()),
        }
    }

    pub(crate) fn as_bool(&self) -> Result<bool, String> {
        match self {
            JsonValue::Bool(flag) => Ok(*flag),
            _ => Err("expected JSON boolean".to_string()),
        }
    }

    pub(crate) fn get(&self, key: &str) -> Result<&JsonValue, String> {
        self.as_object()?
            .get(key)
            .ok_or_else(|| format!("missing JSON key {key:?}"))
    }

    pub(crate) fn as_number_str(&self) -> Result<&str, String> {
        match self {
            JsonValue::Number(raw) | JsonValue::Str(raw) => Ok(raw.as_str()),
            _ => Err("expected JSON number or numeric string".to_string()),
        }
    }

    pub(crate) fn as_bigint(&self) -> Result<BigInt, String> {
        let raw = self.as_number_str()?.trim();
        BigInt::parse_bytes(raw.as_bytes(), 10)
            .ok_or_else(|| format!("JSON value {raw:?} is not a base-10 integer"))
    }

    pub(crate) fn as_i128(&self) -> Result<i128, String> {
        let raw = self.as_number_str()?.trim();
        raw.parse::<i128>()
            .map_err(|err| format!("JSON value {raw:?} is not a valid i128: {err}"))
    }

    pub(crate) fn as_i64(&self) -> Result<i64, String> {
        let raw = self.as_number_str()?.trim();
        raw.parse::<i64>()
            .map_err(|err| format!("JSON value {raw:?} is not a valid i64: {err}"))
    }

    pub(crate) fn as_u64(&self) -> Result<u64, String> {
        let raw = self.as_number_str()?.trim();
        raw.parse::<u64>()
            .map_err(|err| format!("JSON value {raw:?} is not a valid u64: {err}"))
    }

    pub(crate) fn as_usize(&self) -> Result<usize, String> {
        let raw = self.as_number_str()?.trim();
        raw.parse::<usize>()
            .map_err(|err| format!("JSON value {raw:?} is not a valid usize: {err}"))
    }

    /// Parse an exact decimal/scientific JSON number or numeric string into `BigRational`
    /// with zero floating-point operations.
    pub(crate) fn as_exact_rational(&self) -> Result<BigRational, String> {
        parse_decimal_rational(self.as_number_str()?.trim())
    }
}

/// Parse an exact base-10 integer, decimal, fraction `"a/b"`, or scientific string into `BigRational`.
pub(crate) fn parse_decimal_rational(raw: &str) -> Result<BigRational, String> {
    if let Some((num_s, den_s)) = raw.split_once('/') {
        let num = BigInt::parse_bytes(num_s.trim().as_bytes(), 10)
            .ok_or_else(|| format!("invalid rational numerator {num_s:?}"))?;
        let den = BigInt::parse_bytes(den_s.trim().as_bytes(), 10)
            .ok_or_else(|| format!("invalid rational denominator {den_s:?}"))?;
        if den.is_zero() {
            return Err("zero denominator in rational string".to_string());
        }
        return Ok(BigRational::new(num, den));
    }
    let (mantissa, exp) = match raw.find(['e', 'E']) {
        Some(idx) => {
            let e = raw[idx + 1..]
                .parse::<i64>()
                .map_err(|err| format!("invalid exponent in {raw:?}: {err}"))?;
            (&raw[..idx], e)
        }
        None => (raw, 0i64),
    };
    let (neg, unsigned) = if let Some(rest) = mantissa.strip_prefix('-') {
        (true, rest)
    } else if let Some(rest) = mantissa.strip_prefix('+') {
        (false, rest)
    } else {
        (false, mantissa)
    };
    let (digits, frac_digits) = match unsigned.split_once('.') {
        Some((int_part, frac_part)) => {
            if int_part.is_empty() && frac_part.is_empty() {
                return Err(format!("empty mantissa in {raw:?}"));
            }
            let mut combined = String::with_capacity(int_part.len() + frac_part.len());
            combined.push_str(int_part);
            combined.push_str(frac_part);
            let frac_len = i64::try_from(frac_part.len())
                .map_err(|_| "decimal fractional digit count overflow".to_string())?;
            (combined, frac_len)
        }
        None => (unsigned.to_string(), 0i64),
    };
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("invalid decimal mantissa in {raw:?}"));
    }
    let mut num = BigInt::parse_bytes(digits.as_bytes(), 10)
        .ok_or_else(|| format!("failed to parse digits in {raw:?}"))?;
    if neg {
        num = -num;
    }
    const MAX_DECIMAL_EXP: u64 = 10_000;
    let total_exp = exp
        .checked_sub(frac_digits)
        .ok_or_else(|| "decimal exponent overflow".to_string())?;
    let abs_exp = total_exp.unsigned_abs();
    if abs_exp > MAX_DECIMAL_EXP {
        return Err(format!(
            "decimal exponent magnitude {abs_exp} exceeds maximum {MAX_DECIMAL_EXP} in {raw:?}"
        ));
    }
    let exp_u32 =
        u32::try_from(abs_exp).map_err(|_| "decimal exponent out of u32 range".to_string())?;
    if total_exp >= 0 {
        let factor = BigInt::from(10u32).pow(exp_u32);
        Ok(BigRational::from_integer(num * factor))
    } else {
        let den = BigInt::from(10u32).pow(exp_u32);
        Ok(BigRational::new(num, den))
    }
}

/// Parse UTF-8 JSON bytes into `JsonValue`, preserving all numbers verbatim as exact strings.
pub(crate) fn parse_json(bytes: &[u8]) -> Result<JsonValue, String> {
    let mut parser = JsonParser { bytes, pos: 0 };
    parser.skip_ws();
    let value = parser.parse_value(0)?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(format!(
            "trailing bytes after JSON value at byte offset {}",
            parser.pos
        ));
    }
    Ok(value)
}

const MAX_JSON_DEPTH: usize = 256;

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, String> {
        if depth > MAX_JSON_DEPTH {
            return Err("JSON nesting depth exceeded maximum".to_string());
        }
        self.skip_ws();
        let b = self
            .peek()
            .ok_or_else(|| "unexpected EOF while parsing JSON value".to_string())?;
        match b {
            b'{' => self.parse_object(depth + 1),
            b'[' => self.parse_array(depth + 1),
            b'"' => self.parse_string().map(JsonValue::Str),
            b't' => self.expect_literal(b"true").map(|()| JsonValue::Bool(true)),
            b'f' => self
                .expect_literal(b"false")
                .map(|()| JsonValue::Bool(false)),
            b'n' => self.expect_literal(b"null").map(|()| JsonValue::Null),
            b'-' | b'0'..=b'9' => self.parse_number().map(JsonValue::Number),
            _ => Err(format!(
                "unexpected JSON token byte {b:#04x} at offset {}",
                self.pos
            )),
        }
    }

    fn expect_literal(&mut self, lit: &[u8]) -> Result<(), String> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("invalid JSON literal at offset {}", self.pos))
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.pos += 1; // '{'
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(format!("expected JSON object key at offset {}", self.pos));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' after key at offset {}", self.pos));
            }
            self.pos += 1;
            let value = self.parse_value(depth)?;
            map.insert(key, value);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => {
                    return Err(format!(
                        "expected ',' or '}}' in JSON object at offset {}",
                        self.pos
                    ));
                }
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.pos += 1; // '['
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            let value = self.parse_value(depth)?;
            items.push(value);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => {
                    return Err(format!(
                        "expected ',' or ']' in JSON array at offset {}",
                        self.pos
                    ));
                }
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.pos += 1; // opening '"'
        let mut out = String::new();
        let mut chunk_start = self.pos;
        while let Some(b) = self.peek() {
            match b {
                b'"' => {
                    let segment = std::str::from_utf8(&self.bytes[chunk_start..self.pos])
                        .map_err(|err| format!("invalid UTF-8 in JSON string: {err}"))?;
                    out.push_str(segment);
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    let segment = std::str::from_utf8(&self.bytes[chunk_start..self.pos])
                        .map_err(|err| format!("invalid UTF-8 in JSON string: {err}"))?;
                    out.push_str(segment);
                    self.pos += 1;
                    let esc = self
                        .peek()
                        .ok_or_else(|| "unterminated escape in JSON string".to_string())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            if (0xD800..=0xDBFF).contains(&code) {
                                if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                    return Err(
                                        "unpaired UTF-16 high surrogate in JSON string".to_string()
                                    );
                                }
                                self.pos += 2;
                                let low = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err(
                                        "invalid UTF-16 low surrogate in JSON string".to_string()
                                    );
                                }
                                let scalar = 0x10000
                                    + (((code as u32 - 0xD800) << 10) | (low as u32 - 0xDC00));
                                let ch = char::from_u32(scalar)
                                    .ok_or_else(|| "invalid Unicode scalar value".to_string())?;
                                out.push(ch);
                            } else {
                                let ch = char::from_u32(code as u32).ok_or_else(|| {
                                    "invalid \\u escape in JSON string".to_string()
                                })?;
                                out.push(ch);
                            }
                        }
                        _ => {
                            return Err(format!(
                                "invalid escape \\{} in JSON string at offset {}",
                                esc as char, self.pos
                            ));
                        }
                    }
                    chunk_start = self.pos;
                }
                0x00..=0x1f => {
                    return Err(format!(
                        "unescaped control character {b:#04x} in JSON string at offset {}",
                        self.pos
                    ));
                }
                _ => {
                    self.pos += 1;
                }
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let slice = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or_else(|| "truncated \\u escape in JSON string".to_string())?;
        let text =
            std::str::from_utf8(slice).map_err(|_| "invalid bytes in \\u escape".to_string())?;
        self.pos += 4;
        u16::from_str_radix(text, 16)
            .map_err(|err| format!("invalid hex digits in \\u{text}: {err}"))
    }

    fn parse_number(&mut self) -> Result<String, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => {
                return Err(format!("invalid JSON number at offset {start}"));
            }
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!(
                    "missing fractional digits in JSON number at offset {start}"
                ));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!(
                    "missing exponent digits in JSON number at offset {start}"
                ));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let text = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|err| format!("invalid UTF-8 in JSON number: {err}"))?;
        Ok(text.to_string())
    }
}

// ---------------------------------------------------------------------------
// Exact Signed Floor/Ceil Division and Integer Square Roots
// ---------------------------------------------------------------------------

/// Floor division `floor(a / b)` matching Python's `//` for all signs (`b != 0`).
pub(crate) fn div_floor_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    assert!(!b.is_zero(), "div_floor_bigint: division by zero");
    let q = a / b;
    let r = a % b;
    if !r.is_zero() && (r.sign() != b.sign()) {
        q - BigInt::one()
    } else {
        q
    }
}

/// Ceiling division `ceil(a / b)` for all signs (`b != 0`).
pub(crate) fn div_ceil_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    -div_floor_bigint(&(-a), b)
}

/// Nearest-integer rounding `(x + den / 2) //_floor den` for `den > 0`.
pub(crate) fn rounddiv_bigint(x: &BigInt, den: &BigInt) -> BigInt {
    assert!(den.is_positive(), "rounddiv_bigint requires den > 0");
    let half = den >> 1usize;
    div_floor_bigint(&(x + half), den)
}

/// Nonnegative residue `a mod p` in `0..p`.
pub(crate) fn mod_floor_bigint_u64(a: &BigInt, prime: u64) -> u64 {
    let modulus = BigInt::from(prime);
    let mut reduced = a % &modulus;
    if reduced.sign() == Sign::Minus {
        reduced += &modulus;
    }
    reduced.iter_u64_digits().next().unwrap_or(0)
}

/// Smallest integer `r >= 0` with `r * r >= n` (`n >= 0`).
pub(crate) fn ceil_sqrt_bigint(n: &BigInt) -> Result<BigInt, String> {
    if n.is_negative() {
        return Err("ceil_sqrt_bigint called on negative integer".to_string());
    }
    let s = n.sqrt();
    if &s * &s == *n {
        Ok(s)
    } else {
        Ok(s + BigInt::one())
    }
}

/// Exact floor square root `floor(sqrt(n))` for `u128`.
pub(crate) fn isqrt_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let shift = (128 - n.leading_zeros()).div_ceil(2);
    let mut x = 1u128 << shift;
    loop {
        let next = (x + n / x) >> 1;
        if next >= x {
            return x;
        }
        x = next;
    }
}

/// Exact ceiling square root `ceil(sqrt(n))` for `u128`.
pub(crate) fn ceil_sqrt_u128(n: u128) -> u128 {
    let r = isqrt_u128(n);
    if r * r == n {
        r
    } else {
        r + 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use flate2::write::DeflateEncoder;
    use flate2::Compression;
    use std::io::Write;

    /// Construct a minimal valid ZIP buffer for testing both Stored (0) and DEFLATE (8)
    /// plus optional data-descriptor flag `0x0008`.
    pub(crate) fn build_test_zip(entries: &[(&str, &[u8], u16, bool)]) -> Vec<u8> {
        let mut out = Vec::new();
        let mut cd = Vec::new();
        for &(name, payload, method, use_data_desc) in entries {
            let local_off = out.len() as u32;
            let mut crc = Crc::new();
            crc.update(payload);
            let crc32 = crc.sum();
            let comp = match method {
                0 => payload.to_vec(),
                8 => {
                    let mut enc = DeflateEncoder::new(Vec::new(), Compression::default());
                    enc.write_all(payload).unwrap();
                    enc.finish().unwrap()
                }
                _ => panic!("test helper supports method 0 or 8"),
            };
            let flags: u16 = if use_data_desc { 0x0008 } else { 0x0000 };
            let name_bytes = name.as_bytes();

            // Local File Header
            out.extend_from_slice(b"PK\x03\x04");
            out.extend_from_slice(&20u16.to_le_bytes());
            out.extend_from_slice(&flags.to_le_bytes());
            out.extend_from_slice(&method.to_le_bytes());
            out.extend_from_slice(&0u16.to_le_bytes());
            out.extend_from_slice(&0u16.to_le_bytes());
            out.extend_from_slice(&(if use_data_desc { 0u32 } else { crc32 }).to_le_bytes());
            out.extend_from_slice(
                &(if use_data_desc {
                    0u32
                } else {
                    comp.len() as u32
                })
                .to_le_bytes(),
            );
            out.extend_from_slice(
                &(if use_data_desc {
                    0u32
                } else {
                    payload.len() as u32
                })
                .to_le_bytes(),
            );
            out.extend_from_slice(&(name_bytes.len() as u16).to_le_bytes());
            out.extend_from_slice(&0u16.to_le_bytes());
            out.extend_from_slice(name_bytes);
            out.extend_from_slice(&comp);
            if use_data_desc {
                out.extend_from_slice(b"PK\x07\x08");
                out.extend_from_slice(&crc32.to_le_bytes());
                out.extend_from_slice(&(comp.len() as u32).to_le_bytes());
                out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
            }

            // Central Directory Header
            cd.extend_from_slice(b"PK\x01\x02");
            cd.extend_from_slice(&20u16.to_le_bytes());
            cd.extend_from_slice(&20u16.to_le_bytes());
            cd.extend_from_slice(&flags.to_le_bytes());
            cd.extend_from_slice(&method.to_le_bytes());
            cd.extend_from_slice(&0u16.to_le_bytes());
            cd.extend_from_slice(&0u16.to_le_bytes());
            cd.extend_from_slice(&crc32.to_le_bytes());
            cd.extend_from_slice(&(comp.len() as u32).to_le_bytes());
            cd.extend_from_slice(&(payload.len() as u32).to_le_bytes());
            cd.extend_from_slice(&(name_bytes.len() as u16).to_le_bytes());
            cd.extend_from_slice(&0u16.to_le_bytes());
            cd.extend_from_slice(&0u16.to_le_bytes());
            cd.extend_from_slice(&0u16.to_le_bytes());
            cd.extend_from_slice(&0u16.to_le_bytes());
            cd.extend_from_slice(&0u32.to_le_bytes());
            cd.extend_from_slice(&local_off.to_le_bytes());
            cd.extend_from_slice(name_bytes);
        }
        let cd_off = out.len() as u32;
        let cd_size = cd.len() as u32;
        out.extend_from_slice(&cd);

        // End of Central Directory
        out.extend_from_slice(b"PK\x05\x06");
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out.extend_from_slice(&(entries.len() as u16).to_le_bytes());
        out.extend_from_slice(&(entries.len() as u16).to_le_bytes());
        out.extend_from_slice(&cd_size.to_le_bytes());
        out.extend_from_slice(&cd_off.to_le_bytes());
        out.extend_from_slice(&0u16.to_le_bytes());
        out
    }

    #[test]
    fn zip_reader_supports_store_deflate_data_descriptor_and_rejects_traversal() {
        let zip_bytes = build_test_zip(&[
            ("plain.txt", b"hello store", 0, false),
            ("dir/packed.txt", b"hello deflate with descriptor!", 8, true),
        ]);
        let arch = ZipBytesArchive::from_bytes(&zip_bytes).expect("valid zip");
        assert_eq!(arch.read_member("plain.txt").unwrap(), b"hello store");
        assert_eq!(
            arch.read_member("dir/packed.txt").unwrap(),
            b"hello deflate with descriptor!"
        );

        let evil_zip = build_test_zip(&[("../escape.txt", b"bad", 0, false)]);
        assert!(ZipBytesArchive::from_bytes(&evil_zip).is_err());

        let abs_zip = build_test_zip(&[("/etc/passwd", b"bad", 0, false)]);
        assert!(ZipBytesArchive::from_bytes(&abs_zip).is_err());
    }

    #[test]
    fn lfs_pointer_detection_parses_exact_pointer_and_ignores_zip() {
        let ptr = b"version https://git-lfs.github.com/spec/v1\noid sha256:85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8\nsize 184784045\n";
        let parsed = parse_lfs_pointer(ptr).expect("LFS pointer detected");
        assert_eq!(
            parsed.oid_sha256,
            "85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8"
        );
        assert_eq!(parsed.size, 184_784_045);
        assert!(parse_lfs_pointer(b"PK\x03\x04not-lfs").is_none());
    }

    #[test]
    fn exact_json_handles_large_integers_and_escapes_without_floats() {
        let huge = "9".repeat(2095);
        let doc = format!(
            r#"{{"huge": {huge}, "neg": -1180591620717411303424, "dec": 0.9999985, "s": "a\nb\u0041", "arr": [true, false, null]}}"#
        );
        let parsed = parse_json(doc.as_bytes()).expect("valid JSON");
        assert_eq!(
            parsed.get("huge").unwrap().as_bigint().unwrap().to_string(),
            huge
        );
        assert_eq!(
            parsed.get("neg").unwrap().as_i128().unwrap(),
            -(1i128 << 70)
        );
        assert_eq!(
            parsed.get("dec").unwrap().as_exact_rational().unwrap(),
            BigRational::new(BigInt::from(9_999_985), BigInt::from(10_000_000))
        );
        assert_eq!(parsed.get("s").unwrap().as_str().unwrap(), "a\nbA");
        assert!(parse_json(br#"{"a": 1} trailing"#).is_err());
    }

    #[test]
    fn signed_floor_ceil_and_sqrt_match_exact_math() {
        assert_eq!(
            div_floor_bigint(&BigInt::from(-7), &BigInt::from(3)),
            BigInt::from(-3)
        );
        assert_eq!(
            div_ceil_bigint(&BigInt::from(-7), &BigInt::from(3)),
            BigInt::from(-2)
        );
        assert_eq!(
            div_floor_bigint(&BigInt::from(7), &BigInt::from(-3)),
            BigInt::from(-3)
        );
        assert_eq!(
            div_ceil_bigint(&BigInt::from(7), &BigInt::from(-3)),
            BigInt::from(-2)
        );
        assert_eq!(
            rounddiv_bigint(&BigInt::from(-3), &BigInt::from(2)),
            BigInt::from(-1)
        );
        assert_eq!(
            rounddiv_bigint(&BigInt::from(-5), &BigInt::from(2)),
            BigInt::from(-2)
        );
        assert_eq!(ceil_sqrt_u128(7_390_742_780_757_377), 85_969_430);
        assert_eq!(ceil_sqrt_u128(11_706_681_243_552_381), 108_197_418);
        assert_eq!(isqrt_u128(u128::MAX), (1u128 << 64) - 1);
    }

    #[test]
    fn npy_parser_decodes_valid_and_rejects_corrupted() {
        let header_body = "{'descr': '<i8', 'fortran_order': False, 'shape': (2, 3), }";
        let pad_len = 64 - ((10 + header_body.len() + 1) % 64);
        let mut header = header_body.to_string();
        for _ in 0..pad_len {
            header.push(' ');
        }
        header.push('\n');
        let mut buf = Vec::new();
        buf.extend_from_slice(b"\x93NUMPY\x01\x00");
        buf.extend_from_slice(&(header.len() as u16).to_le_bytes());
        buf.extend_from_slice(header.as_bytes());
        for v in [-5i64, 0, 7, 131_072, -999_999_999_999, 42] {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        let (r, c, vals) = parse_npy_i64_2d(&buf).expect("valid npy");
        assert_eq!((r, c), (2, 3));
        assert_eq!(vals, vec![-5, 0, 7, 131_072, -999_999_999_999, 42]);

        for bad in [
            "{'descr': '<i8', 'descr': '>i8', 'shape': (2, 3), 'fortran_order': False}",
            "{'descr': '<i8', 'shape': (2,,3), 'fortran_order': False}",
            "{'descr': '<i8', 'shape': (2,3), 'fortran_order': Falsehood}",
        ] {
            assert!(parse_npy_header(bad).is_err(), "{bad}");
        }

        let mut bad_magic = buf.clone();
        bad_magic[0] = 0;
        assert!(parse_npy_i64_2d(&bad_magic).is_err());

        let truncated = &buf[..buf.len() - 4];
        assert!(parse_npy_i64_2d(truncated).is_err());
    }

    #[test]
    fn streaming_zip_file_archive_matches_bytes_archive_and_digest() {
        let kit = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(3)
            .expect("repo root")
            .join("kits/one-equator-three-axes/kits/isolated-equality.zip");
        assert!(detect_lfs_pointer_file(&kit).expect("stat ok").is_none());
        let file_sha = sha256_reader(File::open(&kit).unwrap()).expect("sha256_reader");
        let raw = std::fs::read(&kit).expect("read");
        assert_eq!(file_sha, sha256_hex(&raw));

        let streamed = ZipFileArchive::open(&kit).expect("open streaming zip");
        let in_mem = ZipBytesArchive::from_bytes(&raw).expect("open bytes zip");
        assert_eq!(streamed.entries().len(), in_mem.entries().len());
        for entry in streamed.entries() {
            let a = streamed.read_member_entry(entry).expect("stream read");
            let b = in_mem.read_member(&entry.name).expect("mem read");
            assert_eq!(a, b);
        }
    }

    #[test]
    fn parse_decimal_rational_rejects_overflow_and_out_of_budget_exponents() {
        for bad in [
            "1e4294967296",
            "1e-4294967296",
            "1e-9223372036854775808",
            "0.1e-9223372036854775808",
            "1e100000",
            "1e10001",
            "1e-10001",
        ] {
            assert!(
                parse_decimal_rational(bad).is_err(),
                "expected Err for out-of-budget/overflow decimal {bad:?}"
            );
        }
        assert_eq!(
            parse_decimal_rational("0.9999985").unwrap(),
            BigRational::new(BigInt::from(9_999_985), BigInt::from(10_000_000))
        );
        assert_eq!(
            parse_decimal_rational("-1.25e-3").unwrap(),
            BigRational::new(BigInt::from(-1), BigInt::from(800))
        );
        assert_eq!(
            parse_decimal_rational("3.5e2").unwrap(),
            BigRational::from_integer(BigInt::from(350))
        );
        assert_eq!(
            parse_decimal_rational("-7/3").unwrap(),
            BigRational::new(BigInt::from(-7), BigInt::from(3))
        );
        assert_eq!(
            parse_decimal_rational("1e0").unwrap(),
            BigRational::from_integer(BigInt::from(1))
        );
    }

    #[test]
    fn lfs_pointer_detection_accepts_crlf_and_rejects_malformed() {
        let crlf_ptr = b"version https://git-lfs.github.com/spec/v1\r\noid sha256:85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8\r\nsize 184784045\r\n";
        let parsed = parse_lfs_pointer(crlf_ptr).expect("CRLF LFS pointer detected");
        assert_eq!(
            parsed.oid_sha256,
            "85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8"
        );
        assert_eq!(parsed.size, 184_784_045);

        // Truncated/malformed pointers still return None.
        let truncated_oid = b"version https://git-lfs.github.com/spec/v1\r\noid sha256:85d24b5de08a\r\nsize 123\r\n";
        assert!(parse_lfs_pointer(truncated_oid).is_none());
        let missing_size = b"version https://git-lfs.github.com/spec/v1\r\noid sha256:85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8\r\n";
        assert!(parse_lfs_pointer(missing_size).is_none());
        let bad_version = b"version https://git-lfs.github.com/spec/v2\r\noid sha256:85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8\r\nsize 123\r\n";
        assert!(parse_lfs_pointer(bad_version).is_none());
        let oversized = vec![b'a'; 1025];
        assert!(parse_lfs_pointer(&oversized).is_none());
    }

    #[test]
    fn zip_reader_rejects_per_entry_zip64_sentinels() {
        let base_zip = build_test_zip(&[("entry.txt", b"hello", 0, false)]);
        let cd_pos = base_zip
            .windows(4)
            .position(|w| w == b"PK\x01\x02")
            .expect("central directory header");

        for (label, field_offset) in [
            ("comp_size", 20usize),
            ("uncomp_size", 24usize),
            ("local_header_offset", 42usize),
        ] {
            let mut bad_zip = base_zip.clone();
            bad_zip[cd_pos + field_offset..cd_pos + field_offset + 4]
                .copy_from_slice(&u32::MAX.to_le_bytes());
            let err = match ZipBytesArchive::from_bytes(&bad_zip) {
                Err(e) => e,
                Ok(_) => panic!("expected ZIP64 rejection for {label}"),
            };
            assert!(
                err.contains("ZIP64"),
                "error for {label} should mention ZIP64, got: {err}"
            );
        }
    }

    #[test]
    fn read_exact_at_loop_handles_short_reads_and_interrupted_retries() {
        let source: Vec<u8> = (0u8..40).collect();
        let mut out = vec![0u8; 23];
        let mut seen_offsets = Vec::new();
        let mut call_idx = 0usize;
        let plan: [Result<usize, io::ErrorKind>; 6] = [
            Err(io::ErrorKind::Interrupted),
            Ok(3),
            Ok(5),
            Err(io::ErrorKind::Interrupted),
            Ok(2),
            Ok(13),
        ];

        read_exact_at_loop(&mut out, 7, |dst, off| {
            seen_offsets.push(off);
            let step = plan[call_idx];
            call_idx += 1;
            match step {
                Ok(n) => {
                    let start = off as usize;
                    dst[..n].copy_from_slice(&source[start..start + n]);
                    Ok(n)
                }
                Err(kind) => Err(io::Error::new(kind, "simulated transient error")),
            }
        })
        .expect("short-read and Interrupted loop should succeed");

        assert_eq!(call_idx, 6);
        assert_eq!(seen_offsets, vec![7, 7, 10, 15, 15, 17]);
        assert_eq!(out, source[7..30]);
    }

    #[test]
    fn read_exact_at_loop_returns_unexpected_eof_on_zero_byte_short_read() {
        let mut out = vec![0u8; 10];
        let mut calls = 0usize;
        let err = read_exact_at_loop(&mut out, 5, |dst, off| {
            calls += 1;
            if calls == 1 {
                assert_eq!(off, 5);
                dst[..4].copy_from_slice(&[1, 2, 3, 4]);
                Ok(4)
            } else {
                assert_eq!(off, 9);
                Ok(0)
            }
        })
        .expect_err("premature Ok(0) must return UnexpectedEof");
        assert_eq!(err.kind(), io::ErrorKind::UnexpectedEof);
        assert_eq!(calls, 2);
    }

    #[test]
    fn read_exact_at_loop_propagates_non_interrupted_errors() {
        let mut out = vec![0u8; 8];
        let mut calls = 0usize;
        let err = read_exact_at_loop(&mut out, 0, |_dst, _off| {
            calls += 1;
            Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "access denied",
            ))
        })
        .expect_err("non-Interrupted error must propagate immediately");
        assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);
        assert_eq!(calls, 1);
    }

    #[test]
    fn read_exact_at_loop_rejects_offset_overflow() {
        let mut out = [0u8; 3];
        let mut calls = 0usize;
        let err = read_exact_at_loop(&mut out, u64::MAX - 1, |dst, off| {
            calls += 1;
            assert_eq!(off, u64::MAX - 1);
            dst[..2].copy_from_slice(&[0xaa, 0xbb]);
            Ok(2)
        })
        .expect_err("offset overflow past u64::MAX must fail with InvalidInput");
        assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
        assert_eq!(calls, 1);

        let mut out2 = [0u8; 2];
        let err2 = read_exact_at_loop(&mut out2, u64::MAX, |dst, off| {
            assert_eq!(off, u64::MAX);
            dst[0] = 0xcc;
            Ok(1)
        })
        .expect_err("offset u64::MAX + 1 must fail with InvalidInput");
        assert_eq!(err2.kind(), io::ErrorKind::InvalidInput);
    }

    #[test]
    fn read_exact_at_loop_rejects_oversized_return() {
        let mut out = [0u8; 4];
        let err = read_exact_at_loop(&mut out, 12, |dst, off| {
            assert_eq!(off, 12);
            Ok(dst.len() + 1)
        })
        .expect_err("oversized byte count must fail with InvalidData");
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
    }

    #[test]
    fn read_exact_at_loop_empty_buffer_succeeds_without_calls() {
        let mut calls = 0usize;
        read_exact_at_loop(&mut [], 12345, |_dst, _off| {
            calls += 1;
            Ok(0)
        })
        .expect("empty buffer should succeed with zero calls");
        assert_eq!(calls, 0);
    }

    #[test]
    fn zip_file_archive_concurrent_positioned_reads_under_thread_scope() {
        let kit = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(3)
            .expect("repo root")
            .join("kits/one-equator-three-axes/kits/isolated-equality.zip");
        let raw = std::fs::read(&kit).expect("read kit bytes");
        let in_mem = ZipBytesArchive::from_bytes(&raw).expect("open bytes zip");
        let streamed = ZipFileArchive::open(&kit).expect("open file zip");
        let entries = streamed.entries();
        assert!(!entries.is_empty());

        std::thread::scope(|scope| {
            let mut handles = Vec::new();
            for worker in 0..4usize {
                let archive_ref = &streamed;
                let mem_ref = &in_mem;
                handles.push(scope.spawn(move || {
                    for round in 0..4usize {
                        for idx in 0..entries.len() {
                            let target_idx = (idx + worker + round) % entries.len();
                            let entry = &entries[target_idx];
                            let got = archive_ref
                                .read_member_entry(entry)
                                .expect("concurrent positioned read");
                            let expected =
                                mem_ref.read_member(&entry.name).expect("reference read");
                            assert_eq!(got, expected);
                        }
                    }
                }));
            }
            for h in handles {
                h.join().expect("worker panicked");
            }
        });
    }
}
