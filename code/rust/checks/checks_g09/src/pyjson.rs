//! A JSON value whose objects keep insertion order, with a writer that follows
//! the layout of Python's `json.dumps` (`", "` and `": "` separators, optional
//! indent, optional ASCII-only escaping).
//!
//! Numbers are kept as their source text. Python would reformat a float on a
//! round trip (`1e2` becomes `100.0`); the files handled here hold integers only,
//! for which the text is unchanged. `NaN` and `Infinity` are refused.
//!
//! Equality is the equality of Python's parsed values for these files: arrays
//! compare in order, objects compare as key-to-value maps regardless of order,
//! numbers compare by text.

use std::fmt;

#[derive(Clone, Debug)]
pub enum J {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

impl PartialEq for J {
    fn eq(&self, other: &J) -> bool {
        match (self, other) {
            (J::Null, J::Null) => true,
            (J::Bool(a), J::Bool(b)) => a == b,
            (J::Num(a), J::Num(b)) => a == b,
            (J::Str(a), J::Str(b)) => a == b,
            (J::Arr(a), J::Arr(b)) => a == b,
            (J::Obj(a), J::Obj(b)) => {
                a.len() == b.len() && a.iter().all(|(k, v)| other.get(k) == Some(v))
            }
            _ => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct ParseError {
    pub msg: String,
    pub line: usize,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} at line {}", self.msg, self.line)
    }
}

impl J {
    pub fn int(n: i64) -> J {
        J::Num(n.to_string())
    }
    pub fn str(s: &str) -> J {
        J::Str(s.to_string())
    }
    pub fn obj(pairs: Vec<(&str, J)>) -> J {
        J::Obj(pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
    }
    /// Object member, or `None` when absent or when `self` is not an object.
    pub fn get(&self, key: &str) -> Option<&J> {
        match self {
            J::Obj(m) => m.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn get_mut(&mut self, key: &str) -> Option<&mut J> {
        match self {
            J::Obj(m) => m.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    /// Python `d[key] = value`: replace in place, or append a new key.
    pub fn set(&mut self, key: &str, value: J) {
        if let J::Obj(m) = self {
            match m.iter_mut().find(|(k, _)| k == key) {
                Some(slot) => slot.1 = value,
                None => m.push((key.to_string(), value)),
            }
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            J::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            J::Num(s) => s.parse().ok(),
            _ => None,
        }
    }
    pub fn as_arr(&self) -> Option<&Vec<J>> {
        match self {
            J::Arr(v) => Some(v),
            _ => None,
        }
    }
    pub fn is_null(&self) -> bool {
        matches!(self, J::Null)
    }
    /// Python truthiness of the parsed value (numbers: any nonzero digit in the mantissa).
    pub fn truthy(&self) -> bool {
        match self {
            J::Null => false,
            J::Bool(b) => *b,
            J::Num(s) => {
                let mantissa = s.split(['e', 'E']).next().unwrap_or("");
                mantissa.chars().any(|c| c.is_ascii_digit() && c != '0')
            }
            J::Str(s) => !s.is_empty(),
            J::Arr(v) => !v.is_empty(),
            J::Obj(m) => !m.is_empty(),
        }
    }
    /// Python `repr` of a parsed value, for messages only (strings in single quotes).
    pub fn repr(&self) -> String {
        match self {
            J::Null => "None".into(),
            J::Bool(true) => "True".into(),
            J::Bool(false) => "False".into(),
            J::Num(s) => s.clone(),
            J::Str(s) => format!("'{s}'"),
            J::Arr(v) => format!("[{}]", v.iter().map(|x| x.repr()).collect::<Vec<_>>().join(", ")),
            J::Obj(m) => format!(
                "{{{}}}",
                m.iter().map(|(k, v)| format!("'{k}': {}", v.repr())).collect::<Vec<_>>().join(", ")
            ),
        }
    }
}

/// Parse JSON text. A repeated key keeps its first position and its last value,
/// as a Python dict does.
pub fn parse(text: &str) -> Result<J, ParseError> {
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let mut p = Parser { s: text.as_bytes(), text, i: 0 };
    p.ws();
    let v = p.value()?;
    p.ws();
    if p.i != p.s.len() {
        return Err(p.err("Extra data"));
    }
    Ok(v)
}

/// Parse raw file bytes (UTF-8).
pub fn parse_bytes(raw: &[u8]) -> Result<J, ParseError> {
    match std::str::from_utf8(raw) {
        Ok(t) => parse(t),
        Err(_) => Err(ParseError { msg: "not UTF-8".into(), line: 1 }),
    }
}

struct Parser<'a> {
    s: &'a [u8],
    text: &'a str,
    i: usize,
}

impl Parser<'_> {
    fn err(&self, msg: &str) -> ParseError {
        let line = 1 + self.s[..self.i.min(self.s.len())].iter().filter(|b| **b == b'\n').count();
        ParseError { msg: msg.to_string(), line }
    }
    fn ws(&mut self) {
        while self.i < self.s.len() && matches!(self.s[self.i], b' ' | b'\t' | b'\n' | b'\r') {
            self.i += 1;
        }
    }
    fn value(&mut self) -> Result<J, ParseError> {
        match self.s.get(self.i) {
            None => Err(self.err("Expecting value")),
            Some(b'{') => self.object(),
            Some(b'[') => self.array(),
            Some(b'"') => Ok(J::Str(self.string()?)),
            Some(b't') => self.word("true", J::Bool(true)),
            Some(b'f') => self.word("false", J::Bool(false)),
            Some(b'n') => self.word("null", J::Null),
            Some(c) if *c == b'-' || c.is_ascii_digit() => self.number(),
            Some(_) => Err(self.err("Expecting value")),
        }
    }
    fn word(&mut self, w: &str, v: J) -> Result<J, ParseError> {
        if self.s[self.i..].starts_with(w.as_bytes()) {
            self.i += w.len();
            Ok(v)
        } else {
            Err(self.err("Expecting value"))
        }
    }
    fn digits(&mut self) -> usize {
        let a = self.i;
        while self.i < self.s.len() && self.s[self.i].is_ascii_digit() {
            self.i += 1;
        }
        self.i - a
    }
    fn number(&mut self) -> Result<J, ParseError> {
        let start = self.i;
        if self.s[self.i] == b'-' {
            self.i += 1;
        }
        let int_start = self.i;
        if self.digits() == 0 {
            return Err(self.err("Expecting value"));
        }
        if self.s[int_start] == b'0' && self.i - int_start > 1 {
            // Python reads the "0" alone; what follows is then reported as extra data.
            self.i = int_start + 1;
            return Ok(J::Num(self.text[start..self.i].to_string()));
        }
        if self.i < self.s.len() && self.s[self.i] == b'.' {
            let save = self.i;
            self.i += 1;
            if self.digits() == 0 {
                self.i = save;
            }
        }
        if self.i < self.s.len() && matches!(self.s[self.i], b'e' | b'E') {
            let save = self.i;
            self.i += 1;
            if self.i < self.s.len() && matches!(self.s[self.i], b'+' | b'-') {
                self.i += 1;
            }
            if self.digits() == 0 {
                self.i = save;
            }
        }
        Ok(J::Num(self.text[start..self.i].to_string()))
    }
    fn hex4(&mut self) -> Result<u32, ParseError> {
        let h = self.s.get(self.i..self.i + 4).ok_or_else(|| self.err("Invalid \\uXXXX escape"))?;
        let t = std::str::from_utf8(h).map_err(|_| self.err("Invalid \\uXXXX escape"))?;
        let v = u32::from_str_radix(t, 16).map_err(|_| self.err("Invalid \\uXXXX escape"))?;
        self.i += 4;
        Ok(v)
    }
    fn string(&mut self) -> Result<String, ParseError> {
        self.i += 1;
        let mut out = String::new();
        loop {
            let start = self.i;
            while self.i < self.s.len() && self.s[self.i] != b'"' && self.s[self.i] != b'\\' {
                if self.s[self.i] < 0x20 {
                    return Err(self.err("Invalid control character"));
                }
                self.i += 1;
            }
            out.push_str(&self.text[start..self.i]);
            match self.s.get(self.i) {
                None => return Err(self.err("Unterminated string")),
                Some(b'"') => {
                    self.i += 1;
                    return Ok(out);
                }
                _ => {
                    self.i += 1;
                    let c = *self.s.get(self.i).ok_or_else(|| self.err("Unterminated string"))?;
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
                            let mut u = self.hex4()?;
                            if (0xD800..0xDC00).contains(&u) && self.s[self.i..].starts_with(b"\\u") {
                                let save = self.i;
                                self.i += 2;
                                let lo = self.hex4()?;
                                if (0xDC00..0xE000).contains(&lo) {
                                    u = 0x10000 + ((u - 0xD800) << 10) + (lo - 0xDC00);
                                } else {
                                    self.i = save;
                                }
                            }
                            // A lone surrogate has no Rust `char`; it is refused.
                            out.push(char::from_u32(u).ok_or_else(|| self.err("lone surrogate escape"))?);
                        }
                        _ => return Err(self.err("Invalid \\escape")),
                    }
                }
            }
        }
    }
    fn array(&mut self) -> Result<J, ParseError> {
        self.i += 1;
        let mut out = Vec::new();
        self.ws();
        if self.s.get(self.i) == Some(&b']') {
            self.i += 1;
            return Ok(J::Arr(out));
        }
        loop {
            self.ws();
            out.push(self.value()?);
            self.ws();
            match self.s.get(self.i) {
                Some(b',') => self.i += 1,
                Some(b']') => {
                    self.i += 1;
                    return Ok(J::Arr(out));
                }
                _ => return Err(self.err("Expecting ',' delimiter")),
            }
        }
    }
    fn object(&mut self) -> Result<J, ParseError> {
        self.i += 1;
        let mut out = J::Obj(Vec::new());
        self.ws();
        if self.s.get(self.i) == Some(&b'}') {
            self.i += 1;
            return Ok(out);
        }
        loop {
            self.ws();
            if self.s.get(self.i) != Some(&b'"') {
                return Err(self.err("Expecting property name enclosed in double quotes"));
            }
            let key = self.string()?;
            self.ws();
            if self.s.get(self.i) != Some(&b':') {
                return Err(self.err("Expecting ':' delimiter"));
            }
            self.i += 1;
            self.ws();
            let v = self.value()?;
            out.set(&key, v);
            self.ws();
            match self.s.get(self.i) {
                Some(b',') => self.i += 1,
                Some(b'}') => {
                    self.i += 1;
                    return Ok(out);
                }
                _ => return Err(self.err("Expecting ',' delimiter")),
            }
        }
    }
}

fn write_str(out: &mut String, s: &str, ensure_ascii: bool) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c if ensure_ascii && !c.is_ascii() => {
                let mut buf = [0u16; 2];
                for u in c.encode_utf16(&mut buf) {
                    out.push_str(&format!("\\u{:04x}", u));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn newline(out: &mut String, indent: Option<usize>, depth: usize) {
    if let Some(n) = indent {
        out.push('\n');
        out.push_str(&" ".repeat(n * depth));
    }
}

fn write(out: &mut String, v: &J, indent: Option<usize>, ensure_ascii: bool, depth: usize) {
    let sep = if indent.is_some() { "," } else { ", " };
    match v {
        J::Null => out.push_str("null"),
        J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        J::Num(s) => out.push_str(s),
        J::Str(s) => write_str(out, s, ensure_ascii),
        J::Arr(a) if a.is_empty() => out.push_str("[]"),
        J::Obj(m) if m.is_empty() => out.push_str("{}"),
        J::Arr(a) => {
            out.push('[');
            for (i, x) in a.iter().enumerate() {
                if i > 0 {
                    out.push_str(sep);
                }
                newline(out, indent, depth + 1);
                write(out, x, indent, ensure_ascii, depth + 1);
            }
            newline(out, indent, depth);
            out.push(']');
        }
        J::Obj(m) => {
            out.push('{');
            for (i, (k, x)) in m.iter().enumerate() {
                if i > 0 {
                    out.push_str(sep);
                }
                newline(out, indent, depth + 1);
                write_str(out, k, ensure_ascii);
                out.push_str(": ");
                write(out, x, indent, ensure_ascii, depth + 1);
            }
            newline(out, indent, depth);
            out.push('}');
        }
    }
}

/// `json.dumps(v, indent=indent, ensure_ascii=ensure_ascii)`.
pub fn dumps(v: &J, indent: Option<usize>, ensure_ascii: bool) -> String {
    let mut out = String::new();
    write(&mut out, v, indent, ensure_ascii, 0);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_keeps_order_and_layout() {
        let text = "{\n \"b\": [\n  1,\n  \"é\"\n ],\n \"a\": {},\n \"c\": []\n}";
        let v = parse(text).unwrap();
        assert_eq!(dumps(&v, Some(1), false), text);
        assert_eq!(dumps(&v, None, true), "{\"b\": [1, \"\\u00e9\"], \"a\": {}, \"c\": []}");
    }

    #[test]
    fn astral_characters_use_surrogate_pairs_when_ascii() {
        let v = parse("\"\\ud83d\\ude00\"").unwrap();
        assert_eq!(v, J::str("\u{1F600}"));
        assert_eq!(dumps(&v, None, true), "\"\\ud83d\\ude00\"");
    }

    #[test]
    fn objects_compare_without_order_and_arrays_with() {
        assert_eq!(parse("{\"a\":1,\"b\":2}").unwrap(), parse("{\"b\":2,\"a\":1}").unwrap());
        assert_ne!(parse("[1,2]").unwrap(), parse("[2,1]").unwrap());
    }

    #[test]
    fn malformed_text_reports_a_line() {
        let e = parse("{\n\"a\": 1,\n not json").unwrap_err();
        assert_eq!(e.line, 3);
        assert!(parse("{not json").is_err());
        assert!(parse("[1] x").is_err());
        assert!(parse("01").is_err());
    }

    #[test]
    fn repeated_key_keeps_first_position_and_last_value() {
        let v = parse("{\"a\":1,\"b\":2,\"a\":3}").unwrap();
        assert_eq!(dumps(&v, None, true), "{\"a\": 3, \"b\": 2}");
    }

    #[test]
    fn truthiness_follows_python() {
        for (t, want) in [("0", false), ("-0", false), ("0.0", false), ("10", true), ("0e5", false),
                          ("\"\"", false), ("\"x\"", true), ("[]", false), ("{}", false), ("null", false)] {
            assert_eq!(parse(t).unwrap().truthy(), want, "{t}");
        }
    }
}
