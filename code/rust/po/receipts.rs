//! Lean receipt file checks: the receipt is a JSON object marked verified,
//! its original or registered replacement source hashes to `source_sha256`, an optional
//! compiled `.olean` exists and is not older than the source, and no listed
//! axiom set contains `Classical.choice` or `sorryAx` or exceeds the receipt's
//! own `allowed_axioms`.
//!
//! Ported from `code/python/src/po/receipts.py` (omega_codex, 2026-11-12).
//! Reconstructed. The crate has no JSON or SHA-256 dependency and may not add
//! one, so this file carries a minimal JSON reader (RFC 8259 values; numbers
//! kept as their source text) and SHA-256 written from FIPS 180-4.
//!
//! What a pass means: the receipt's text agrees with the current source bytes
//! and with its own axiom lists. It does not run Lean, and the `dependencies`
//! lists are whatever the receipt says; nothing here re-derives them.
//!
//! Differences from the Python, all stricter:
//! - `verified` must be JSON `true` (Python accepted any truthy value, such as
//!   the string `"false"`).
//! - `source` must be a non-empty relative path without `..` (Python joined
//!   any value onto the repository root).
//!
//! AuthorityEffect: None.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use super::core_types::{Outcome, RefusalCode, Refused};

pub const FORBIDDEN_AXIOMS: [&str; 2] = ["Classical.choice", "sorryAx"];

// ---------------------------------------------------------------- JSON ----

/// A parsed JSON value. Numbers keep their source text (no floats).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Json {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<Json>),
    /// Duplicate keys: the last one wins, as in Python's `json.loads`.
    Object(BTreeMap<String, Json>),
}

impl Json {
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Object(m) => m.get(key),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::String(s) => Some(s),
            _ => None,
        }
    }

    /// `Some(list)` when this is an array of strings.
    pub fn as_string_list(&self) -> Option<Vec<&str>> {
        match self {
            Json::Array(items) => items.iter().map(Json::as_str).collect(),
            _ => None,
        }
    }
}

struct Parser<'a> {
    s: &'a [u8],
    i: usize,
}

impl<'a> Parser<'a> {
    fn ws(&mut self) {
        while self.i < self.s.len() && matches!(self.s[self.i], b' ' | b'\t' | b'\n' | b'\r') {
            self.i += 1;
        }
    }

    fn err<T>(&self, what: &str) -> Result<T, String> {
        Err(format!("{what} at byte {}", self.i))
    }

    fn lit(&mut self, word: &str, v: Json) -> Result<Json, String> {
        if self.s[self.i..].starts_with(word.as_bytes()) {
            self.i += word.len();
            Ok(v)
        } else {
            self.err("invalid literal")
        }
    }

    fn value(&mut self, depth: usize) -> Result<Json, String> {
        if depth > 128 {
            return self.err("nesting too deep");
        }
        self.ws();
        match self.s.get(self.i) {
            None => self.err("unexpected end"),
            Some(b'n') => self.lit("null", Json::Null),
            Some(b't') => self.lit("true", Json::Bool(true)),
            Some(b'f') => self.lit("false", Json::Bool(false)),
            Some(b'"') => Ok(Json::String(self.string()?)),
            Some(b'[') => {
                self.i += 1;
                let mut items = Vec::new();
                self.ws();
                if self.s.get(self.i) == Some(&b']') {
                    self.i += 1;
                    return Ok(Json::Array(items));
                }
                loop {
                    items.push(self.value(depth + 1)?);
                    self.ws();
                    match self.s.get(self.i) {
                        Some(b',') => self.i += 1,
                        Some(b']') => {
                            self.i += 1;
                            return Ok(Json::Array(items));
                        }
                        _ => return self.err("expected , or ]"),
                    }
                }
            }
            Some(b'{') => {
                self.i += 1;
                let mut map = BTreeMap::new();
                self.ws();
                if self.s.get(self.i) == Some(&b'}') {
                    self.i += 1;
                    return Ok(Json::Object(map));
                }
                loop {
                    self.ws();
                    if self.s.get(self.i) != Some(&b'"') {
                        return self.err("expected object key");
                    }
                    let k = self.string()?;
                    self.ws();
                    if self.s.get(self.i) != Some(&b':') {
                        return self.err("expected :");
                    }
                    self.i += 1;
                    let v = self.value(depth + 1)?;
                    map.insert(k, v);
                    self.ws();
                    match self.s.get(self.i) {
                        Some(b',') => self.i += 1,
                        Some(b'}') => {
                            self.i += 1;
                            return Ok(Json::Object(map));
                        }
                        _ => return self.err("expected , or }"),
                    }
                }
            }
            Some(c) if *c == b'-' || c.is_ascii_digit() => self.number(),
            Some(_) => self.err("unexpected character"),
        }
    }

    fn number(&mut self) -> Result<Json, String> {
        let start = self.i;
        let digits = |p: &mut Self| {
            let s = p.i;
            while p.i < p.s.len() && p.s[p.i].is_ascii_digit() {
                p.i += 1;
            }
            p.i > s
        };
        if self.s[self.i] == b'-' {
            self.i += 1;
        }
        if self.s.get(self.i) == Some(&b'0') {
            self.i += 1;
        } else if !digits(self) {
            return self.err("invalid number");
        }
        if self.s.get(self.i) == Some(&b'.') {
            self.i += 1;
            if !digits(self) {
                return self.err("invalid fraction");
            }
        }
        if matches!(self.s.get(self.i), Some(b'e' | b'E')) {
            self.i += 1;
            if matches!(self.s.get(self.i), Some(b'+' | b'-')) {
                self.i += 1;
            }
            if !digits(self) {
                return self.err("invalid exponent");
            }
        }
        Ok(Json::Number(String::from_utf8_lossy(&self.s[start..self.i]).into_owned()))
    }

    fn hex4(&mut self) -> Result<u32, String> {
        let h = self.s.get(self.i..self.i + 4).ok_or("truncated \\u escape")?;
        let t = std::str::from_utf8(h).map_err(|_| "bad \\u escape")?;
        let v = u32::from_str_radix(t, 16).map_err(|_| "bad \\u escape")?;
        self.i += 4;
        Ok(v)
    }

    fn string(&mut self) -> Result<String, String> {
        self.i += 1; // opening quote
        let mut out = String::new();
        loop {
            let start = self.i;
            while self.i < self.s.len() && self.s[self.i] != b'"' && self.s[self.i] != b'\\' {
                if self.s[self.i] < 0x20 {
                    return self.err("control character in string");
                }
                self.i += 1;
            }
            out.push_str(std::str::from_utf8(&self.s[start..self.i]).map_err(|_| "invalid UTF-8")?);
            match self.s.get(self.i) {
                None => return self.err("unterminated string"),
                Some(b'"') => {
                    self.i += 1;
                    return Ok(out);
                }
                Some(_) => {
                    self.i += 1;
                    let c = *self.s.get(self.i).ok_or("truncated escape")?;
                    self.i += 1;
                    match c {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hi = self.hex4()?;
                            let cp = if (0xD800..0xDC00).contains(&hi)
                                && self.s.get(self.i..self.i + 2) == Some(b"\\u")
                            {
                                self.i += 2;
                                let lo = self.hex4()?;
                                if !(0xDC00..0xE000).contains(&lo) {
                                    return self.err("invalid surrogate pair");
                                }
                                0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00)
                            } else {
                                hi
                            };
                            // Lone surrogates are replaced, unlike Python.
                            out.push(char::from_u32(cp).unwrap_or('\u{FFFD}'));
                        }
                        _ => return self.err("invalid escape"),
                    }
                }
            }
        }
    }
}

/// Parse one JSON document (surrounding whitespace allowed; a UTF-8 BOM is
/// refused, as Python's `json.loads` refuses it).
pub fn parse_json(text: &str) -> Result<Json, String> {
    let mut p = Parser {
        s: text.as_bytes(),
        i: 0,
    };
    let v = p.value(0)?;
    p.ws();
    if p.i != p.s.len() {
        return p.err("trailing data");
    }
    Ok(v)
}

// ------------------------------------------------------------- SHA-256 ----

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// SHA-256 digest (FIPS 180-4).
pub fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut msg = data.to_vec();
    let bit_len = (data.len() as u64).wrapping_mul(8);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    let mut w = [0u32; 64];
    for block in msg.chunks_exact(64) {
        for t in 0..16 {
            w[t] = u32::from_be_bytes([block[4 * t], block[4 * t + 1], block[4 * t + 2], block[4 * t + 3]]);
        }
        for t in 16..64 {
            let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
            let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
            w[t] = w[t - 16].wrapping_add(s0).wrapping_add(w[t - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for t in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[t]).wrapping_add(w[t]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (x, y) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *x = x.wrapping_add(y);
        }
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// Lowercase hex SHA-256, as Python's `hexdigest()`.
pub fn sha256_hex(data: &[u8]) -> String {
    sha256(data).iter().map(|b| format!("{b:02x}")).collect()
}

// ------------------------------------------------------------ receipts ----

fn invalid(msg: impl Into<String>) -> Refused {
    Refused::new(RefusalCode::InvalidInput, msg)
}

fn mismatch(msg: impl Into<String>) -> Refused {
    Refused::new(RefusalCode::CertificateMismatch, msg)
}

fn scope(msg: impl Into<String>) -> Refused {
    Refused::new(RefusalCode::ScopeViolation, msg)
}

/// `(resolved .olean path, primary expected path)` for a public module source:
/// `.lake/build/lib/lean/<rel>.olean`, else `.lake/build/lib/<rel>.olean`.
pub fn olean_path(repo_root: &Path, src_rel: &str) -> (PathBuf, PathBuf) {
    let p = Path::new(src_rel);
    let module = p.strip_prefix("lean4").or_else(|_| p.strip_prefix("fm/lean/Math")).unwrap_or(p);
    let rel = module.with_extension("olean");
    let c1 = repo_root.join(".lake").join("build").join("lib").join("lean").join(&rel);
    let c2 = repo_root.join(".lake").join("build").join("lib").join(&rel);
    (if c1.is_file() { c1.clone() } else { c2 }, c1)
}

/// Normalize repository separators on both Unix and Windows before looking up a recorded path.
fn relative_source(value: &str) -> Outcome<String> {
    let path = value.replace('\\', "/");
    if path.starts_with('/') || path.contains([':', '\0']) || path.split('/').any(|part| part == "..") {
        return Err(scope(format!("Receipt source must be a relative path inside the repository: {value}")));
    }
    let parts: Vec<_> = path.split('/').filter(|part| !part.is_empty() && *part != ".").collect();
    Ok(parts.join("/"))
}

fn repository_file(root: &Path, path: &Path) -> Outcome<PathBuf> {
    let resolved = path.canonicalize().map_err(|e| {
        if e.kind() == std::io::ErrorKind::NotFound {
            invalid(format!("Referenced file missing: {}", path.display()))
        } else {
            invalid(format!("Cannot resolve {}: {e}", path.display()))
        }
    })?;
    let base = root.canonicalize().map_err(|e| invalid(format!("Cannot resolve repository root: {e}")))?;
    if !resolved.starts_with(&base) {
        return Err(scope(format!("File resolves outside the repository: {}", path.display())));
    }
    if !resolved.is_file() {
        return Err(invalid(format!("Expected a regular file: {}", path.display())));
    }
    Ok(resolved)
}

/// Return the checked file and the logical source path that identifies its public module.
fn receipt_source(root: &Path, relative: String) -> Outcome<(PathBuf, String)> {
    let original = root.join(&relative);
    match fs::symlink_metadata(&original) {
        Ok(_) => return Ok((repository_file(root, &original)?, relative)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(invalid(format!("Cannot inspect source {relative}: {e}"))),
    }
    let missing = || invalid(format!("Referenced source file missing: {relative}"));
    if !relative.ends_with(".lean") {
        return Err(missing());
    }
    // Frozen receipts refer to the relocation registry of the checkout being verified.
    let registry = root.join("dag/derivations/lean_receipt_relocations.json");
    let exists = registry.try_exists().map_err(|e| invalid(format!("Cannot inspect Lean relocation registry: {e}")))?;
    if !exists {
        return Err(missing());
    }
    let text = fs::read_to_string(repository_file(root, &registry)?)
        .map_err(|e| invalid(format!("Cannot read Lean relocation registry: {e}")))?;
    let entries = parse_json(&text).map_err(|e| invalid(format!("Malformed Lean relocation registry: {e}")))?;
    let Json::Object(moves) = entries else {
        return Err(invalid("Lean relocation registry must be an object"));
    };
    let registered = moves.get(&relative).ok_or_else(missing)?;
    let target = registered.as_str().ok_or_else(|| invalid("Lean relocation must be a path string"))?;
    let target = relative_source(target)?;
    if !target.ends_with(".lean") {
        return Err(scope(format!("Registered destination for {relative} must be a Lean source")));
    }
    let source = repository_file(root, &root.join(&target))?;
    // A lean4 receipt already names its public module. For an older physical
    // math layout, the registered destination supplies the canonical casing.
    let module_source = if !relative.starts_with("lean4/") && target.starts_with("fm/lean/Math/") {
        target
    } else {
        relative
    };
    Ok((source, module_source))
}

fn sorted_forbidden<'a>(names: impl Iterator<Item = &'a str>) -> Vec<&'a str> {
    let mut v: Vec<&str> = names.filter(|a| FORBIDDEN_AXIOMS.contains(a)).collect();
    v.sort_unstable();
    v.dedup();
    v
}

/// Check one receipt file against `repo_root`. On success returns the parsed
/// receipt object. See the module documentation for the checks and codes.
pub fn verify_lean_receipt_file(receipt_path: &Path, repo_root: &Path, require_olean: bool) -> Outcome<Json> {
    if !receipt_path.is_file() {
        return Err(invalid(format!("Missing receipt file: {}", receipt_path.display())));
    }
    let text = fs::read_to_string(receipt_path).map_err(|e| invalid(format!("Malformed receipt JSON: {e}")))?;
    let data = parse_json(&text).map_err(|e| invalid(format!("Malformed receipt JSON: {e}")))?;
    let Json::Object(_) = &data else {
        return Err(invalid("Receipt JSON must be an object"));
    };
    if data.get("verified") != Some(&Json::Bool(true)) {
        return Err(mismatch("Receipt not marked verified: true"));
    }
    let src_rel = match data.get("source") {
        Some(Json::String(s)) if !s.is_empty() => s.as_str(),
        _ => return Err(invalid("Receipt missing 'source' field")),
    };
    let recorded_path = relative_source(src_rel)?;
    let (src_path, module_source) = receipt_source(repo_root, recorded_path)?;
    let bytes = fs::read(&src_path).map_err(|e| invalid(format!("Unreadable source {src_rel}: {e}")))?;
    let actual = sha256_hex(&bytes);
    let claimed = data.get("source_sha256").and_then(Json::as_str);
    if claimed != Some(actual.as_str()) {
        return Err(mismatch(format!(
            "Source SHA-256 mismatch: {} != {actual}",
            claimed.unwrap_or("None")
        )));
    }

    if require_olean {
        let (olean, c1) = olean_path(repo_root, &module_source);
        if !olean.is_file() {
            let shown = c1.strip_prefix(repo_root).unwrap_or(&c1).display().to_string();
            return Err(mismatch(format!(
                "Compiled Lean artifact (.olean) missing for {src_rel}: expected at {shown}"
            )));
        }
        let mtime = |p: &Path| fs::metadata(p).and_then(|m| m.modified());
        match (mtime(&olean), mtime(&src_path)) {
            (Ok(o), Ok(s)) if o >= s => {}
            (Ok(_), Ok(_)) => {
                return Err(mismatch(format!(
                    "Compiled Lean artifact (.olean) is stale: older than source {src_rel}"
                )))
            }
            _ => return Err(mismatch(format!("Cannot read modification times for {src_rel}"))),
        }
    }

    let allowed: Vec<&str> = match data.get("allowed_axioms") {
        None => Vec::new(),
        Some(v) => v
            .as_string_list()
            .ok_or_else(|| invalid("Receipt 'allowed_axioms' must be a list of strings"))?,
    };
    let bad = sorted_forbidden(allowed.iter().copied());
    if !bad.is_empty() {
        return Err(scope(format!("Receipt allows forbidden axioms: {bad:?}")));
    }

    let empty = BTreeMap::new();
    let deps = match data.get("dependencies") {
        None => &empty,
        Some(Json::Object(m)) => m,
        Some(_) => return Err(invalid("Receipt 'dependencies' must be an object")),
    };
    for (thm, axioms) in deps {
        let ax = axioms
            .as_string_list()
            .ok_or_else(|| invalid(format!("Theorem {thm} dependencies must be a list of strings")))?;
        let bad = sorted_forbidden(ax.iter().copied());
        if !bad.is_empty() {
            return Err(scope(format!("Theorem {thm} uses forbidden axioms: {bad:?}")));
        }
        let mut outside: Vec<&str> = ax.iter().copied().filter(|a| !allowed.contains(a)).collect();
        outside.sort_unstable();
        outside.dedup();
        if !outside.is_empty() {
            return Err(scope(format!("Theorem {thm} uses axioms outside allowed set: {outside:?}")));
        }
    }
    Ok(data)
}

/// Strict artifact coverage: one message per receipt that fails with
/// `require_olean = true`. An empty list is itself a failure, so checking
/// nothing cannot pass.
pub fn compiled_artifact_failures(repo_root: &Path, receipt_paths: &[PathBuf]) -> Vec<String> {
    if receipt_paths.is_empty() {
        return vec!["No receipts supplied for compiled-artifact coverage".to_string()];
    }
    receipt_paths
        .iter()
        .filter_map(|r| {
            verify_lean_receipt_file(r, repo_root, true).err().map(|e| {
                let name = r.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
                format!("{name}: {}", e.message)
            })
        })
        .collect()
}
