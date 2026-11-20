//! Python-compatible text rendering used in the ported messages.
//!
//! The Python sources build their messages with `repr()`, `str()` and
//! f-strings over sets, lists, floats, `Fraction` values and decoded JSON.
//! These helpers reproduce those renderings so the Rust messages read the same.
//! One deliberate difference: Python renders a `set` in hash order, which is
//! randomised per process; the helpers here render sets in sorted order.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/src/domain/pyfmt.rs
//! (port of simplex-normal-forms 17a9adf the repr()/str() renderings used by normal_forms/domain/quantum_forms.py; no single Python file).
//! AuthorityEffect: None.

use std::collections::BTreeSet;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde_json::Value;

/// `repr(s)` for a Python `str`.
pub fn repr_str(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') { '"' } else { '\'' };
    let mut out = String::with_capacity(s.len() + 2);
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
            c if (c as u32) < 0x20 || (c as u32) == 0x7f || ((c as u32) >= 0x80 && (c as u32) < 0xa0) => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// `repr(x)` (and `str(x)`) for a Python `float`.
pub fn float_repr(x: f64) -> String {
    if x.is_nan() {
        return "nan".to_string();
    }
    if x.is_infinite() {
        return if x > 0.0 { "inf".to_string() } else { "-inf".to_string() };
    }
    if x == 0.0 {
        return if x.is_sign_negative() { "-0.0".to_string() } else { "0.0".to_string() };
    }
    // Shortest round-trip digits and decimal exponent, from Rust's `{:e}`.
    let sci = format!("{:e}", x);
    let (mantissa, exp) = sci.split_once('e').unwrap_or((sci.as_str(), "0"));
    let exp: i32 = exp.parse().unwrap_or(0);
    let negative = mantissa.starts_with('-');
    let digits: String = mantissa.chars().filter(|c| c.is_ascii_digit()).collect();
    let sign = if negative { "-" } else { "" };
    if (-4..16).contains(&exp) {
        let point = exp + 1;
        let body = if point <= 0 {
            format!("0.{}{}", "0".repeat((-point) as usize), digits)
        } else if (point as usize) >= digits.len() {
            format!("{}{}.0", digits, "0".repeat(point as usize - digits.len()))
        } else {
            format!("{}.{}", &digits[..point as usize], &digits[point as usize..])
        };
        format!("{sign}{body}")
    } else {
        let mant = if digits.len() == 1 {
            digits.clone()
        } else {
            format!("{}.{}", &digits[..1], &digits[1..])
        };
        let esign = if exp < 0 { '-' } else { '+' };
        format!("{sign}{mant}e{esign}{:02}", exp.abs())
    }
}

/// `str(Fraction)`: `"n/d"`, or `"n"` when the denominator is one.
pub fn fraction_str(x: &BigRational) -> String {
    if x.denom().is_one() {
        x.numer().to_string()
    } else {
        format!("{}/{}", x.numer(), x.denom())
    }
}

/// `repr(set(...))` for a set of strings, rendered in sorted order.
pub fn set_repr(items: &BTreeSet<String>) -> String {
    if items.is_empty() {
        return "set()".to_string();
    }
    let parts: Vec<String> = items.iter().map(|s| repr_str(s)).collect();
    format!("{{{}}}", parts.join(", "))
}

/// `repr(frozenset(...))` for a set of strings, rendered in sorted order.
pub fn frozenset_repr(items: &BTreeSet<String>) -> String {
    if items.is_empty() {
        return "frozenset()".to_string();
    }
    format!("frozenset({})", set_repr(items))
}

/// `repr(list_of_str)`.
pub fn list_repr_str<S: AsRef<str>>(items: &[S]) -> String {
    let parts: Vec<String> = items.iter().map(|s| repr_str(s.as_ref())).collect();
    format!("[{}]", parts.join(", "))
}

/// `repr(list_of_int)`.
pub fn list_repr_display<T: std::fmt::Display>(items: &[T]) -> String {
    let parts: Vec<String> = items.iter().map(|s| s.to_string()).collect();
    format!("[{}]", parts.join(", "))
}

/// `repr(tuple_of_int)`, including the one-element trailing comma.
pub fn tuple_repr_display<T: std::fmt::Display>(items: &[T]) -> String {
    let parts: Vec<String> = items.iter().map(|s| s.to_string()).collect();
    if parts.len() == 1 {
        format!("({},)", parts[0])
    } else {
        format!("({})", parts.join(", "))
    }
}

fn number_repr(n: &serde_json::Number) -> String {
    if let Some(i) = n.as_i64() {
        i.to_string()
    } else if let Some(u) = n.as_u64() {
        u.to_string()
    } else {
        float_repr(n.as_f64().unwrap_or(f64::NAN))
    }
}

/// `repr(value)` for a value decoded from JSON (dict, list, str, int, float, bool, None).
pub fn repr_value(v: &Value) -> String {
    match v {
        Value::Null => "None".to_string(),
        Value::Bool(true) => "True".to_string(),
        Value::Bool(false) => "False".to_string(),
        Value::Number(n) => number_repr(n),
        Value::String(s) => repr_str(s),
        Value::Array(items) => {
            let parts: Vec<String> = items.iter().map(repr_value).collect();
            format!("[{}]", parts.join(", "))
        }
        Value::Object(map) => {
            let parts: Vec<String> =
                map.iter().map(|(k, v)| format!("{}: {}", repr_str(k), repr_value(v))).collect();
            format!("{{{}}}", parts.join(", "))
        }
    }
}

/// `str(value)` (the f-string rendering) for a value decoded from JSON.
pub fn str_value(v: &Value) -> String {
    match v {
        Value::String(s) => s.clone(),
        other => repr_value(other),
    }
}

/// Python truthiness of a value decoded from JSON.
pub fn truthy(v: &Value) -> bool {
    match v {
        Value::Null => false,
        Value::Bool(b) => *b,
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                i != 0
            } else if let Some(u) = n.as_u64() {
                u != 0
            } else {
                n.as_f64().map(|f| f != 0.0).unwrap_or(false)
            }
        }
        Value::String(s) => !s.is_empty(),
        Value::Array(a) => !a.is_empty(),
        Value::Object(m) => !m.is_empty(),
    }
}

/// The numeric value Python would see for `isinstance(v, (int, float))`.
///
/// `bool` is an `int` subclass in Python, so `True` reads as one here.
pub fn as_py_number(v: &Value) -> Option<PyNumber> {
    match v {
        Value::Bool(b) => Some(PyNumber::Int(i128::from(*b))),
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                Some(PyNumber::Int(i128::from(i)))
            } else if let Some(u) = n.as_u64() {
                Some(PyNumber::Int(i128::from(u)))
            } else {
                n.as_f64().map(PyNumber::Float)
            }
        }
        _ => None,
    }
}

/// A Python `int` or `float` read from JSON.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum PyNumber {
    /// An `int` (or `bool`).
    Int(i128),
    /// A `float`.
    Float(f64),
}

impl PyNumber {
    /// Python `self <= other`.
    pub fn le(self, other: PyNumber) -> bool {
        match (self, other) {
            (PyNumber::Int(a), PyNumber::Int(b)) => a <= b,
            (a, b) => a.as_f64() <= b.as_f64(),
        }
    }

    /// Python `self < 0`.
    pub fn is_negative(self) -> bool {
        match self {
            PyNumber::Int(a) => a < 0,
            PyNumber::Float(f) => f < 0.0,
        }
    }

    fn as_f64(self) -> f64 {
        match self {
            PyNumber::Int(a) => a as f64,
            PyNumber::Float(f) => f,
        }
    }

    /// Python `int == value` for an integer count.
    pub fn equals_count(self, count: usize) -> bool {
        match self {
            PyNumber::Int(a) => a == count as i128,
            PyNumber::Float(f) => f == count as f64,
        }
    }
}

fn push_json_string(out: &mut String, s: &str) {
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
            c if (' '..='~').contains(&c) => out.push(c),
            c => {
                let mut buf = [0u16; 2];
                for unit in c.encode_utf16(&mut buf) {
                    out.push_str(&format!("\\u{:04x}", unit));
                }
            }
        }
    }
    out.push('"');
}

fn push_json(out: &mut String, v: &Value) {
    match v {
        Value::Null => out.push_str("null"),
        Value::Bool(true) => out.push_str("true"),
        Value::Bool(false) => out.push_str("false"),
        Value::Number(n) => out.push_str(&number_repr(n)),
        Value::String(s) => push_json_string(out, s),
        Value::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_json(out, item);
            }
            out.push(']');
        }
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            // Python sorts `str` keys by code point, which is UTF-8 byte order.
            keys.sort();
            out.push('{');
            for (i, key) in keys.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_json_string(out, key);
                out.push(':');
                push_json(out, &map[*key]);
            }
            out.push('}');
        }
    }
}

/// `json.dumps(v, sort_keys=True, separators=(",", ":"))` with the default `ensure_ascii=True`.
pub fn json_dumps_sorted(v: &Value) -> String {
    let mut out = String::new();
    push_json(&mut out, v);
    out
}

/// Exact conversion of a finite `f64` to a rational, as `Fraction(float)` does.
pub fn rational_from_f64(x: f64) -> Option<BigRational> {
    if x.is_finite() {
        BigRational::from_float(x)
    } else {
        None
    }
}

/// `Fraction(0)`.
pub fn zero() -> BigRational {
    BigRational::zero()
}

/// `Fraction(n)` for a machine integer.
pub fn int(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}
