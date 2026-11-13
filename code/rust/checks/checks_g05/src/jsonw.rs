//! A small ordered JSON writer whose output matches Python's `json.dumps`
//! (key order as inserted, `indent`, `ensure_ascii`, optional `sort_keys`), so
//! reports keep the byte layout the Python scripts produced. Also Python-style
//! `str`/`repr` helpers for lists, used in report detail strings.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::One;

/// An ordered JSON value. Integers are exact; any other JSON number is kept as its
/// source text in `Num` and written back unchanged. Reading and accessors: `jsonx`.
#[derive(Clone, Debug, PartialEq)]
pub enum J {
    Null,
    Bool(bool),
    Int(BigInt),
    Num(String),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

impl J {
    pub fn s(x: impl Into<String>) -> J {
        J::Str(x.into())
    }
    pub fn i(x: impl Into<BigInt>) -> J {
        J::Int(x.into())
    }
    pub fn arr(items: impl IntoIterator<Item = J>) -> J {
        J::Arr(items.into_iter().collect())
    }
    pub fn obj<K: Into<String>>(items: impl IntoIterator<Item = (K, J)>) -> J {
        J::Obj(items.into_iter().map(|(k, v)| (k.into(), v)).collect())
    }
    /// Convert a parsed `serde_json` value. Only integer numbers are accepted; any other
    /// number is refused.
    pub fn from_serde(v: &serde_json::Value) -> Result<J, String> {
        use serde_json::Value as V;
        Ok(match v {
            V::Null => J::Null,
            V::Bool(b) => J::Bool(*b),
            V::Number(n) => {
                let t = n.to_string();
                J::Int(t.parse::<BigInt>().map_err(|_| format!("non-integer JSON number {t}"))?)
            }
            V::String(s) => J::Str(s.clone()),
            V::Array(a) => J::Arr(a.iter().map(J::from_serde).collect::<Result<_, _>>()?),
            V::Object(o) => J::Obj(
                o.iter().map(|(k, v)| Ok((k.clone(), J::from_serde(v)?))).collect::<Result<_, String>>()?,
            ),
        })
    }
}

/// Options of `json.dumps`.
#[derive(Clone, Copy, Debug)]
pub struct Opts {
    pub indent: Option<usize>,
    pub ensure_ascii: bool,
    pub sort_keys: bool,
}

impl Default for Opts {
    fn default() -> Self {
        Opts { indent: None, ensure_ascii: true, sort_keys: false }
    }
}

/// A JSON string literal as Python writes it.
pub fn quote(s: &str, ensure_ascii: bool) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c if ensure_ascii && (c as u32) > 0x7f => {
                let mut buf = [0u16; 2];
                for u in c.encode_utf16(&mut buf) {
                    out.push_str(&format!("\\u{:04x}", u));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn write(v: &J, o: &Opts, level: usize, out: &mut String) {
    let nl = |out: &mut String, lvl: usize| {
        if let Some(n) = o.indent {
            out.push('\n');
            out.push_str(&" ".repeat(n * lvl));
        }
    };
    let item_sep = if o.indent.is_some() { "," } else { ", " };
    match v {
        J::Null => out.push_str("null"),
        J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        J::Int(i) => out.push_str(&i.to_string()),
        J::Num(t) => out.push_str(t),
        J::Str(s) => out.push_str(&quote(s, o.ensure_ascii)),
        J::Arr(a) => {
            if a.is_empty() {
                out.push_str("[]");
                return;
            }
            out.push('[');
            for (k, x) in a.iter().enumerate() {
                if k > 0 {
                    out.push_str(item_sep);
                }
                nl(out, level + 1);
                write(x, o, level + 1, out);
            }
            nl(out, level);
            out.push(']');
        }
        J::Obj(m) => {
            if m.is_empty() {
                out.push_str("{}");
                return;
            }
            let mut items: Vec<&(String, J)> = m.iter().collect();
            if o.sort_keys {
                // Python compares str by code point; Rust compares by UTF-8 bytes: same order.
                items.sort_by(|a, b| a.0.cmp(&b.0));
            }
            out.push('{');
            for (k, (key, x)) in items.into_iter().enumerate() {
                if k > 0 {
                    out.push_str(item_sep);
                }
                nl(out, level + 1);
                out.push_str(&quote(key, o.ensure_ascii));
                out.push_str(": ");
                write(x, o, level + 1, out);
            }
            nl(out, level);
            out.push('}');
        }
    }
}

/// `json.dumps(v, indent=..., ensure_ascii=..., sort_keys=...)`.
pub fn dumps(v: &J, o: Opts) -> String {
    let mut out = String::new();
    write(v, &o, 0, &mut out);
    out
}

/// `json.dumps(v, indent=n)` with the other options at their Python defaults.
pub fn dumps_indent(v: &J, n: usize) -> String {
    dumps(v, Opts { indent: Some(n), ..Opts::default() })
}

/// Python `str(Fraction)`: `p` when the denominator is 1, else `p/q`.
pub fn frac_str(q: &BigRational) -> String {
    if q.denom().is_one() {
        q.numer().to_string()
    } else {
        format!("{}/{}", q.numer(), q.denom())
    }
}

/// Python `str([a, b, ...])` for a list whose items are already rendered.
pub fn py_list<S: AsRef<str>>(items: &[S]) -> String {
    format!("[{}]", items.iter().map(|s| s.as_ref().to_string()).collect::<Vec<_>>().join(", "))
}

/// Python `str` of a list of integers: `[1, 0, -1]`.
pub fn py_int_list<T: ToString>(items: &[T]) -> String {
    py_list(&items.iter().map(|x| x.to_string()).collect::<Vec<_>>())
}

/// Python `str` of a list of plain ASCII strings without quotes or backslashes: `['1', '1/2']`.
pub fn py_str_list<S: AsRef<str>>(items: &[S]) -> String {
    py_list(&items.iter().map(|s| format!("'{}'", s.as_ref())).collect::<Vec<_>>())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_matches_python() {
        let v = J::obj([("a", J::arr([J::i(1), J::Bool(true), J::Null])), ("b", J::obj::<String>([])), ("c", J::s("é\"\n"))]);
        assert_eq!(dumps(&v, Opts::default()), "{\"a\": [1, true, null], \"b\": {}, \"c\": \"\\u00e9\\\"\\n\"}");
        assert_eq!(dumps_indent(&v, 1), "{\n \"a\": [\n  1,\n  true,\n  null\n ],\n \"b\": {},\n \"c\": \"\\u00e9\\\"\\n\"\n}");
    }

    #[test]
    fn python_list_strings() {
        assert_eq!(py_int_list(&[1, 0, -1]), "[1, 0, -1]");
        assert_eq!(py_str_list(&["1", "1/2"]), "['1', '1/2']");
    }
}
