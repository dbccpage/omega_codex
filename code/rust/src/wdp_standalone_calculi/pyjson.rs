//! A JSON value with Python `json.loads` parsing and `json.dumps(sort_keys=True)`
//! bytes, for the receipt digests.
//!
//! Reuse: the string escaping in [`dumps_sorted`] is adapted from
//! `anomalon/omega_engine/crates_rs/omega_lifts/src/level_engine/pyjson.rs`
//! (anomalon `cdbd787a9f`), which writes the indented form with `serde_json`.
//! This crate has no `serde_json`, so the value type and parser are new; the
//! layout here is Python's default compact form (`", "` and `": "` separators,
//! `ensure_ascii=True`).
//!
//! Numbers: integers are kept exactly as `BigInt`. Any other number (fraction,
//! exponent, `NaN`, `Infinity`) is kept only as its source text in
//! [`Json::Float`]; there is no `f64` anywhere. Python would re-print such a
//! number with `repr(float)`, which cannot be reproduced without floats, so
//! [`dumps_sorted`] refuses values that contain one.
//!
//! Objects keep insertion order. A repeated key keeps its first position and
//! its last value, as a Python `dict` built by `json.loads` does. Object
//! equality ignores key order, as `dict` equality does.

use num_bigint::BigInt;
use std::fmt::Write as _;

/// A parsed JSON value.
#[derive(Debug, Clone)]
pub enum Json {
    Null,
    Bool(bool),
    Int(BigInt),
    /// A non-integer number, kept as its source text.
    Float(String),
    Str(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

impl PartialEq for Json {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Json::Null, Json::Null) => true,
            (Json::Bool(a), Json::Bool(b)) => a == b,
            (Json::Int(a), Json::Int(b)) => a == b,
            (Json::Float(a), Json::Float(b)) => a == b,
            (Json::Str(a), Json::Str(b)) => a == b,
            (Json::Array(a), Json::Array(b)) => a == b,
            (Json::Object(a), Json::Object(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .all(|(k, v)| b.iter().any(|(k2, v2)| k == k2 && v == v2))
            }
            _ => false,
        }
    }
}

impl Json {
    /// `dict.get(key)` on an object; `None` for a missing key or a non-object.
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Object(fields) => fields.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    /// `key in obj` on an object.
    pub fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_object(&self) -> Option<&[(String, Json)]> {
        match self {
            Json::Object(fields) => Some(fields),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[Json]> {
        match self {
            Json::Array(items) => Some(items),
            _ => None,
        }
    }

    /// Python truthiness (`bool(value)`); a `Float` is truthy unless its text is a zero.
    pub fn is_truthy(&self) -> bool {
        match self {
            Json::Null => false,
            Json::Bool(b) => *b,
            Json::Int(i) => i != &BigInt::from(0),
            Json::Float(t) => !t
                .trim_start_matches('-')
                .chars()
                .take_while(|c| *c != 'e' && *c != 'E')
                .all(|c| c == '0' || c == '.'),
            Json::Str(s) => !s.is_empty(),
            Json::Array(a) => !a.is_empty(),
            Json::Object(o) => !o.is_empty(),
        }
    }

    /// Build an object from `(key, value)` pairs, keeping the given order.
    pub fn object<K: Into<String>>(pairs: impl IntoIterator<Item = (K, Json)>) -> Json {
        let mut fields: Vec<(String, Json)> = Vec::new();
        for (k, v) in pairs {
            insert(&mut fields, k.into(), v);
        }
        Json::Object(fields)
    }

    pub fn str(s: impl Into<String>) -> Json {
        Json::Str(s.into())
    }

    pub fn int(i: impl Into<BigInt>) -> Json {
        Json::Int(i.into())
    }
}

fn insert(fields: &mut Vec<(String, Json)>, key: String, value: Json) {
    if let Some(slot) = fields.iter_mut().find(|(k, _)| *k == key) {
        slot.1 = value;
    } else {
        fields.push((key, value));
    }
}

/// Parse JSON text as Python's `json.loads` does (strict mode: no control
/// characters inside strings; `NaN`, `Infinity` and `-Infinity` accepted).
/// Lone surrogate escapes are refused: a Rust `String` cannot hold them.
pub fn parse(text: &str) -> Result<Json, String> {
    let mut p = Parser {
        s: text.as_bytes(),
        i: 0,
        text,
    };
    p.ws();
    let v = p.value()?;
    p.ws();
    if p.i != p.s.len() {
        return Err(format!("Extra data at byte {}", p.i));
    }
    Ok(v)
}

struct Parser<'a> {
    s: &'a [u8],
    i: usize,
    text: &'a str,
}

impl Parser<'_> {
    fn ws(&mut self) {
        while self.i < self.s.len() && matches!(self.s[self.i], b' ' | b'\t' | b'\n' | b'\r') {
            self.i += 1;
        }
    }

    fn eat(&mut self, lit: &str) -> bool {
        if self.s[self.i..].starts_with(lit.as_bytes()) {
            self.i += lit.len();
            true
        } else {
            false
        }
    }

    fn value(&mut self) -> Result<Json, String> {
        let Some(&c) = self.s.get(self.i) else {
            return Err("Expecting value at end of input".into());
        };
        match c {
            b'{' => self.object(),
            b'[' => self.array(),
            b'"' => Ok(Json::Str(self.string()?)),
            b't' if self.eat("true") => Ok(Json::Bool(true)),
            b'f' if self.eat("false") => Ok(Json::Bool(false)),
            b'n' if self.eat("null") => Ok(Json::Null),
            b'N' if self.eat("NaN") => Ok(Json::Float("NaN".into())),
            b'I' if self.eat("Infinity") => Ok(Json::Float("Infinity".into())),
            b'-' if self.eat("-Infinity") => Ok(Json::Float("-Infinity".into())),
            b'-' | b'0'..=b'9' => self.number(),
            _ => Err(format!("Expecting value at byte {}", self.i)),
        }
    }

    fn number(&mut self) -> Result<Json, String> {
        let start = self.i;
        if self.s[self.i] == b'-' {
            self.i += 1;
        }
        let int_start = self.i;
        match self.s.get(self.i) {
            Some(b'0') => self.i += 1,
            Some(b'1'..=b'9') => {
                while self.i < self.s.len() && self.s[self.i].is_ascii_digit() {
                    self.i += 1;
                }
            }
            _ => return Err(format!("Expecting value at byte {start}")),
        }
        let mut integral = true;
        if self.s.get(self.i) == Some(&b'.')
            && self.s.get(self.i + 1).is_some_and(|c| c.is_ascii_digit())
        {
            integral = false;
            self.i += 1;
            while self.i < self.s.len() && self.s[self.i].is_ascii_digit() {
                self.i += 1;
            }
        }
        if matches!(self.s.get(self.i), Some(b'e' | b'E')) {
            let mut j = self.i + 1;
            if matches!(self.s.get(j), Some(b'+' | b'-')) {
                j += 1;
            }
            if self.s.get(j).is_some_and(|c| c.is_ascii_digit()) {
                integral = false;
                while j < self.s.len() && self.s[j].is_ascii_digit() {
                    j += 1;
                }
                self.i = j;
            }
        }
        let lit = &self.text[start..self.i];
        if integral {
            let digits = &self.text[int_start..self.i];
            let mut v: BigInt = digits.parse().map_err(|_| "bad integer".to_string())?;
            if start != int_start {
                v = -v;
            }
            Ok(Json::Int(v))
        } else {
            Ok(Json::Float(lit.to_string()))
        }
    }

    fn hex4(&mut self) -> Result<u32, String> {
        let h = self
            .text
            .get(self.i..self.i + 4)
            .filter(|h| h.bytes().all(|b| b.is_ascii_hexdigit()))
            .ok_or_else(|| format!("Invalid \\uXXXX escape at byte {}", self.i))?;
        self.i += 4;
        Ok(u32::from_str_radix(h, 16).expect("checked hex"))
    }

    fn string(&mut self) -> Result<String, String> {
        self.i += 1; // opening quote
        let mut out = String::new();
        loop {
            let rest = &self.text[self.i..];
            let Some(ch) = rest.chars().next() else {
                return Err("Unterminated string".into());
            };
            match ch {
                '"' => {
                    self.i += 1;
                    return Ok(out);
                }
                '\\' => {
                    self.i += 1;
                    let Some(&e) = self.s.get(self.i) else {
                        return Err("Unterminated string".into());
                    };
                    self.i += 1;
                    match e {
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
                            let cp = if (0xD800..0xDC00).contains(&hi) {
                                if self.s[self.i..].starts_with(b"\\u") {
                                    self.i += 2;
                                    let lo = self.hex4()?;
                                    if !(0xDC00..0xE000).contains(&lo) {
                                        return Err("Lone surrogate escape refused".into());
                                    }
                                    0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00)
                                } else {
                                    return Err("Lone surrogate escape refused".into());
                                }
                            } else if (0xDC00..0xE000).contains(&hi) {
                                return Err("Lone surrogate escape refused".into());
                            } else {
                                hi
                            };
                            out.push(char::from_u32(cp).ok_or("bad code point")?);
                        }
                        _ => return Err(format!("Invalid \\escape at byte {}", self.i - 1)),
                    }
                }
                c if (c as u32) < 0x20 => {
                    return Err(format!("Invalid control character at byte {}", self.i))
                }
                c => {
                    out.push(c);
                    self.i += c.len_utf8();
                }
            }
        }
    }

    fn array(&mut self) -> Result<Json, String> {
        self.i += 1;
        let mut items = Vec::new();
        self.ws();
        if self.eat("]") {
            return Ok(Json::Array(items));
        }
        loop {
            self.ws();
            items.push(self.value()?);
            self.ws();
            if self.eat(",") {
                continue;
            }
            if self.eat("]") {
                return Ok(Json::Array(items));
            }
            return Err(format!("Expecting ',' delimiter at byte {}", self.i));
        }
    }

    fn object(&mut self) -> Result<Json, String> {
        self.i += 1;
        let mut fields: Vec<(String, Json)> = Vec::new();
        self.ws();
        if self.eat("}") {
            return Ok(Json::Object(fields));
        }
        loop {
            self.ws();
            if self.s.get(self.i) != Some(&b'"') {
                return Err(format!("Expecting property name at byte {}", self.i));
            }
            let key = self.string()?;
            self.ws();
            if !self.eat(":") {
                return Err(format!("Expecting ':' delimiter at byte {}", self.i));
            }
            self.ws();
            let value = self.value()?;
            insert(&mut fields, key, value);
            self.ws();
            if self.eat(",") {
                continue;
            }
            if self.eat("}") {
                return Ok(Json::Object(fields));
            }
            return Err(format!("Expecting ',' delimiter at byte {}", self.i));
        }
    }
}

fn push_string(out: &mut String, text: &str) {
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ' '..='~' => out.push(ch),
            _ => {
                let mut units = [0u16; 2];
                for unit in ch.encode_utf16(&mut units) {
                    let _ = write!(out, "\\u{unit:04x}");
                }
            }
        }
    }
    out.push('"');
}

fn push_value(out: &mut String, value: &Json) -> Result<(), String> {
    match value {
        Json::Null => out.push_str("null"),
        Json::Bool(true) => out.push_str("true"),
        Json::Bool(false) => out.push_str("false"),
        Json::Int(i) => {
            let _ = write!(out, "{i}");
        }
        Json::Float(t) => {
            return Err(format!(
                "non-integer number {t} has no float-free canonical form"
            ))
        }
        Json::Str(s) => push_string(out, s),
        Json::Array(items) => {
            out.push('[');
            for (k, item) in items.iter().enumerate() {
                if k > 0 {
                    out.push_str(", ");
                }
                push_value(out, item)?;
            }
            out.push(']');
        }
        Json::Object(fields) => {
            let mut order: Vec<&(String, Json)> = fields.iter().collect();
            // Rust `str` order is UTF-8 byte order, which equals code-point order (Python's sort).
            order.sort_by(|a, b| a.0.cmp(&b.0));
            out.push('{');
            for (k, (key, v)) in order.into_iter().enumerate() {
                if k > 0 {
                    out.push_str(", ");
                }
                push_string(out, key);
                out.push_str(": ");
                push_value(out, v)?;
            }
            out.push('}');
        }
    }
    Ok(())
}

/// The text of `json.dumps(value, sort_keys=True)` with Python's defaults.
/// Refuses a value containing a non-integer number (see the module docs).
pub fn dumps_sorted(value: &Json) -> Result<String, String> {
    let mut out = String::new();
    push_value(&mut out, value)?;
    Ok(out)
}
