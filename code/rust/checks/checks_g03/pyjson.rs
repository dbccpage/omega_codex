//! A small JSON value that keeps object key order, with writers that reproduce the text
//! `json.dumps` of CPython produces (indent 2 or the default separators, `ensure_ascii`,
//! `sort_keys`). The DAG file is rewritten by the builder, so key order and escapes must
//! survive a read and a write. Numbers are kept as their source text.

use std::fmt::Write as _;

#[derive(Clone, Debug, PartialEq)]
pub enum J {
    Null,
    Bool(bool),
    /// A JSON number, kept as written.
    Num(String),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

pub static NULL: J = J::Null;

impl J {
    pub fn parse(text: &str) -> Result<J, String> {
        let chars: Vec<char> = text.chars().collect();
        let mut p = Parser { c: &chars, i: 0 };
        p.ws();
        let v = p.value()?;
        p.ws();
        if p.i != chars.len() {
            return Err(format!("extra data at character {}", p.i));
        }
        Ok(v)
    }

    pub fn int(n: i64) -> J {
        J::Num(n.to_string())
    }
    pub fn s(text: &str) -> J {
        J::Str(text.to_string())
    }
    pub fn strs<S: AsRef<str>>(items: &[S]) -> J {
        J::Arr(items.iter().map(|s| J::s(s.as_ref())).collect())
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
    /// Object member, or JSON null when absent (Python `d.get(key)`).
    pub fn g(&self, key: &str) -> &J {
        self.get(key).unwrap_or(&NULL)
    }
    pub fn get_mut(&mut self, key: &str) -> Option<&mut J> {
        match self {
            J::Obj(m) => m.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn has(&self, key: &str) -> bool {
        self.get(key).is_some()
    }
    /// Python `d[key] = value`: replaces in place or appends.
    pub fn set(&mut self, key: &str, value: J) {
        if let J::Obj(m) = self {
            if let Some(slot) = m.iter_mut().find(|(k, _)| k == key) {
                slot.1 = value;
            } else {
                m.push((key.to_string(), value));
            }
        }
    }
    pub fn remove(&mut self, key: &str) -> Option<J> {
        if let J::Obj(m) = self {
            if let Some(pos) = m.iter().position(|(k, _)| k == key) {
                return Some(m.remove(pos).1);
            }
        }
        None
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            J::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            J::Num(n) => n.parse().ok(),
            _ => None,
        }
    }
    pub fn as_arr(&self) -> Option<&Vec<J>> {
        match self {
            J::Arr(a) => Some(a),
            _ => None,
        }
    }
    pub fn as_arr_mut(&mut self) -> Option<&mut Vec<J>> {
        match self {
            J::Arr(a) => Some(a),
            _ => None,
        }
    }
    pub fn as_obj(&self) -> Option<&Vec<(String, J)>> {
        match self {
            J::Obj(m) => Some(m),
            _ => None,
        }
    }
    pub fn as_obj_mut(&mut self) -> Option<&mut Vec<(String, J)>> {
        match self {
            J::Obj(m) => Some(m),
            _ => None,
        }
    }
    /// Array items, or an empty slice for anything else.
    pub fn items(&self) -> &[J] {
        match self {
            J::Arr(a) => a,
            _ => &[],
        }
    }
    /// Object members, or an empty slice for anything else.
    pub fn members(&self) -> &[(String, J)] {
        match self {
            J::Obj(m) => m,
            _ => &[],
        }
    }
    /// Python truthiness of the decoded value.
    pub fn truthy(&self) -> bool {
        match self {
            J::Null => false,
            J::Bool(b) => *b,
            J::Num(n) => n.trim_start_matches('-').chars().any(|c| c.is_ascii_digit() && c != '0'),
            J::Str(s) => !s.is_empty(),
            J::Arr(a) => !a.is_empty(),
            J::Obj(m) => !m.is_empty(),
        }
    }
    pub fn is_null(&self) -> bool {
        matches!(self, J::Null)
    }

    /// Python `repr` of the decoded value (strings single-quoted, `None`, `True`, ...).
    pub fn repr(&self) -> String {
        match self {
            J::Null => "None".into(),
            J::Bool(true) => "True".into(),
            J::Bool(false) => "False".into(),
            J::Num(n) => n.clone(),
            J::Str(s) => py_repr(s),
            J::Arr(a) => format!("[{}]", a.iter().map(|x| x.repr()).collect::<Vec<_>>().join(", ")),
            J::Obj(m) => format!(
                "{{{}}}",
                m.iter().map(|(k, v)| format!("{}: {}", py_repr(k), v.repr())).collect::<Vec<_>>().join(", ")
            ),
        }
    }

    /// `json.dumps(self, indent=2)` (`ensure_ascii` as given, keys in stored order).
    pub fn dumps_indent2(&self, ensure_ascii: bool) -> String {
        let mut out = String::new();
        self.write(&mut out, Some(0), ensure_ascii);
        out
    }
    /// `json.dumps(self)`: one line, separators `", "` and `": "`, ASCII only.
    pub fn dumps(&self) -> String {
        let mut out = String::new();
        self.write(&mut out, None, true);
        out
    }
    /// A copy with every object's keys sorted by code point (`sort_keys=True`).
    pub fn sorted_keys(&self) -> J {
        match self {
            J::Arr(a) => J::Arr(a.iter().map(|x| x.sorted_keys()).collect()),
            J::Obj(m) => {
                let mut v: Vec<(String, J)> = m.iter().map(|(k, x)| (k.clone(), x.sorted_keys())).collect();
                v.sort_by(|a, b| a.0.chars().cmp(b.0.chars()));
                J::Obj(v)
            }
            other => other.clone(),
        }
    }

    fn write(&self, out: &mut String, indent: Option<usize>, ascii: bool) {
        match self {
            J::Null => out.push_str("null"),
            J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            J::Num(n) => out.push_str(n),
            J::Str(s) => write_str(out, s, ascii),
            J::Arr(a) => {
                if a.is_empty() {
                    out.push_str("[]");
                    return;
                }
                out.push('[');
                for (k, x) in a.iter().enumerate() {
                    if k > 0 {
                        out.push_str(if indent.is_some() { "," } else { ", " });
                    }
                    if let Some(d) = indent {
                        newline(out, d + 1);
                    }
                    x.write(out, indent.map(|d| d + 1), ascii);
                }
                if let Some(d) = indent {
                    newline(out, d);
                }
                out.push(']');
            }
            J::Obj(m) => {
                if m.is_empty() {
                    out.push_str("{}");
                    return;
                }
                out.push('{');
                for (k, (key, x)) in m.iter().enumerate() {
                    if k > 0 {
                        out.push_str(if indent.is_some() { "," } else { ", " });
                    }
                    if let Some(d) = indent {
                        newline(out, d + 1);
                    }
                    write_str(out, key, ascii);
                    out.push_str(": ");
                    x.write(out, indent.map(|d| d + 1), ascii);
                }
                if let Some(d) = indent {
                    newline(out, d);
                }
                out.push('}');
            }
        }
    }
}

fn newline(out: &mut String, depth: usize) {
    out.push('\n');
    for _ in 0..depth {
        out.push_str("  ");
    }
}

fn write_str(out: &mut String, s: &str, ascii: bool) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c if ascii && (c as u32) > 0x7e => {
                let mut buf = [0u16; 2];
                for unit in c.encode_utf16(&mut buf) {
                    let _ = write!(out, "\\u{:04x}", unit);
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Python `repr` of a str (the quote choice and the common escapes).
pub fn py_repr(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') { '"' } else { '\'' };
    let mut out = String::new();
    out.push(quote);
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// Python `repr` of a list of str.
pub fn py_repr_list<S: AsRef<str>>(items: &[S]) -> String {
    format!("[{}]", items.iter().map(|s| py_repr(s.as_ref())).collect::<Vec<_>>().join(", "))
}

struct Parser<'a> {
    c: &'a [char],
    i: usize,
}

impl Parser<'_> {
    fn ws(&mut self) {
        while self.i < self.c.len() && matches!(self.c[self.i], ' ' | '\t' | '\n' | '\r') {
            self.i += 1;
        }
    }
    fn err<T>(&self, what: &str) -> Result<T, String> {
        Err(format!("{what} at character {}", self.i))
    }
    fn lit(&mut self, word: &str, v: J) -> Result<J, String> {
        let w: Vec<char> = word.chars().collect();
        if self.c[self.i..].starts_with(&w) {
            self.i += w.len();
            Ok(v)
        } else {
            self.err("expecting value")
        }
    }
    fn digits(&mut self) {
        while self.i < self.c.len() && self.c[self.i].is_ascii_digit() {
            self.i += 1;
        }
    }
    fn value(&mut self) -> Result<J, String> {
        let Some(&ch) = self.c.get(self.i) else {
            return self.err("expecting value");
        };
        match ch {
            'n' => self.lit("null", J::Null),
            't' => self.lit("true", J::Bool(true)),
            'f' => self.lit("false", J::Bool(false)),
            '"' => Ok(J::Str(self.string()?)),
            '[' => {
                self.i += 1;
                let mut a = Vec::new();
                self.ws();
                if self.c.get(self.i) == Some(&']') {
                    self.i += 1;
                    return Ok(J::Arr(a));
                }
                loop {
                    self.ws();
                    a.push(self.value()?);
                    self.ws();
                    match self.c.get(self.i) {
                        Some(',') => self.i += 1,
                        Some(']') => {
                            self.i += 1;
                            return Ok(J::Arr(a));
                        }
                        _ => return self.err("expecting ',' or ']'"),
                    }
                }
            }
            '{' => {
                self.i += 1;
                let mut m: Vec<(String, J)> = Vec::new();
                self.ws();
                if self.c.get(self.i) == Some(&'}') {
                    self.i += 1;
                    return Ok(J::Obj(m));
                }
                loop {
                    self.ws();
                    if self.c.get(self.i) != Some(&'"') {
                        return self.err("expecting property name in double quotes");
                    }
                    let k = self.string()?;
                    self.ws();
                    if self.c.get(self.i) != Some(&':') {
                        return self.err("expecting ':'");
                    }
                    self.i += 1;
                    self.ws();
                    let v = self.value()?;
                    // a repeated key keeps its first position and takes the last value
                    if let Some(slot) = m.iter_mut().find(|(key, _)| *key == k) {
                        slot.1 = v;
                    } else {
                        m.push((k, v));
                    }
                    self.ws();
                    match self.c.get(self.i) {
                        Some(',') => self.i += 1,
                        Some('}') => {
                            self.i += 1;
                            return Ok(J::Obj(m));
                        }
                        _ => return self.err("expecting ',' or '}'"),
                    }
                }
            }
            c if c == '-' || c.is_ascii_digit() => {
                let start = self.i;
                if self.c[self.i] == '-' {
                    self.i += 1;
                }
                let d0 = self.i;
                self.digits();
                if self.i == d0 {
                    return self.err("expecting value");
                }
                if self.c.get(self.i) == Some(&'.') {
                    self.i += 1;
                    self.digits();
                }
                if matches!(self.c.get(self.i), Some('e') | Some('E')) {
                    self.i += 1;
                    if matches!(self.c.get(self.i), Some('+') | Some('-')) {
                        self.i += 1;
                    }
                    self.digits();
                }
                Ok(J::Num(self.c[start..self.i].iter().collect()))
            }
            _ => self.err("expecting value"),
        }
    }
    fn hex4(&mut self) -> Result<u32, String> {
        if self.i + 4 > self.c.len() {
            return self.err("invalid \\u escape");
        }
        let h: String = self.c[self.i..self.i + 4].iter().collect();
        self.i += 4;
        u32::from_str_radix(&h, 16).map_err(|_| format!("invalid \\u escape at character {}", self.i))
    }
    fn string(&mut self) -> Result<String, String> {
        self.i += 1;
        let mut s = String::new();
        loop {
            let Some(&ch) = self.c.get(self.i) else {
                return self.err("unterminated string");
            };
            self.i += 1;
            match ch {
                '"' => return Ok(s),
                '\\' => {
                    let Some(&e) = self.c.get(self.i) else {
                        return self.err("unterminated string");
                    };
                    self.i += 1;
                    match e {
                        '"' => s.push('"'),
                        '\\' => s.push('\\'),
                        '/' => s.push('/'),
                        'b' => s.push('\u{8}'),
                        'f' => s.push('\u{c}'),
                        'n' => s.push('\n'),
                        'r' => s.push('\r'),
                        't' => s.push('\t'),
                        'u' => {
                            let hi = self.hex4()?;
                            let code = if (0xd800..0xdc00).contains(&hi)
                                && self.c.get(self.i) == Some(&'\\')
                                && self.c.get(self.i + 1) == Some(&'u')
                            {
                                self.i += 2;
                                let lo = self.hex4()?;
                                0x10000 + ((hi - 0xd800) << 10) + (lo.wrapping_sub(0xdc00) & 0x3ff)
                            } else {
                                hi
                            };
                            s.push(char::from_u32(code).unwrap_or('\u{fffd}'));
                        }
                        _ => return self.err("invalid escape"),
                    }
                }
                c if (c as u32) < 0x20 => return self.err("invalid control character"),
                c => s.push(c),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_keeps_order_and_escapes() {
        let text = "{\n  \"b\": [\n    1,\n    \"\\u00e9\\n\"\n  ],\n  \"a\": {},\n  \"c\": []\n}";
        let v = J::parse(text).unwrap();
        assert_eq!(v.dumps_indent2(true), text);
        assert_eq!(v.dumps(), "{\"b\": [1, \"\\u00e9\\n\"], \"a\": {}, \"c\": []}");
        assert_eq!(v.sorted_keys().members()[0].0, "a");
    }

    #[test]
    fn repr_matches_python() {
        assert_eq!(py_repr("OWE-01"), "'OWE-01'");
        assert_eq!(py_repr("it's"), "\"it's\"");
        assert_eq!(py_repr_list(&["a", "b"]), "['a', 'b']");
        assert_eq!(J::Null.repr(), "None");
    }

    #[test]
    fn garbage_is_refused() {
        assert!(J::parse("{ corrupted json : true").is_err());
        assert!(J::parse("[1,]").is_err());
    }
}
