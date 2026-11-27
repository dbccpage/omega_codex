//! JSON value helpers that keep the archived suites' dynamic semantics.
//!
//! The archived suites operated on untyped records. These helpers reproduce the
//! truthiness, `str()` and `==` rules those suites relied on, with exact
//! rationals in place of binary floating point.

use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use serde_json::{Map, Value};
use std::str::FromStr;

pub type Object = Map<String, Value>;

/// Truthiness of a decoded JSON value: `null`, `false`, zero, `""`, `[]` and `{}` are false.
pub fn truthy(value: &Value) -> bool {
    match value {
        Value::Null => false,
        Value::Bool(flag) => *flag,
        Value::Number(number) => decimal(number.as_str()).is_some_and(|value| value != ratio(0, 1)),
        Value::String(text) => !text.is_empty(),
        Value::Array(items) => !items.is_empty(),
        Value::Object(fields) => !fields.is_empty(),
    }
}

/// `dict.get(key)` with JSON `null` read as an absent value.
pub fn get<'a>(value: &'a Value, key: &str) -> Option<&'a Value> {
    value.get(key).filter(|found| !found.is_null())
}

/// Truthiness of `dict.get(key, default)` for a falsy default.
pub fn flag(value: &Value, key: &str) -> bool {
    value.get(key).is_some_and(truthy)
}

pub fn is_str(value: Option<&Value>, expected: &str) -> bool {
    matches!(value, Some(Value::String(text)) if text == expected)
}

pub fn str_in(value: Option<&Value>, allowed: &[&str]) -> bool {
    matches!(value, Some(Value::String(text)) if allowed.contains(&text.as_str()))
}

pub fn is_true(value: Option<&Value>) -> bool {
    matches!(value, Some(Value::Bool(true)))
}

pub fn is_false(value: Option<&Value>) -> bool {
    matches!(value, Some(Value::Bool(false)))
}

/// An integer that is not a Boolean.
pub fn int(value: &Value) -> Option<BigInt> {
    match value {
        Value::Number(number) if !number.as_str().contains(['.', 'e', 'E']) => {
            BigInt::from_str(number.as_str()).ok()
        }
        _ => None,
    }
}

/// Parse a JSON number token into an exact rational.
pub fn decimal(token: &str) -> Option<BigRational> {
    let (mantissa, exponent) = match token.find(['e', 'E']) {
        Some(at) => (&token[..at], i64::from_str(token[at + 1..].trim_start_matches('+')).ok()?),
        None => (token, 0),
    };
    let negative = mantissa.starts_with('-');
    let digits = mantissa.trim_start_matches('-');
    let (whole, fraction) = digits.split_once('.').unwrap_or((digits, ""));
    let joined = format!("{whole}{fraction}");
    if joined.is_empty() || !joined.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    let mut value = BigRational::from_integer(BigInt::from_str(&joined).ok()?);
    let scale = exponent - i64::try_from(fraction.len()).ok()?;
    let ten = BigRational::from_integer(BigInt::from(10));
    for _ in 0..scale.unsigned_abs() {
        if scale > 0 {
            value *= &ten;
        } else {
            value /= &ten;
        }
    }
    Some(if negative { -value } else { value })
}

fn numeric(value: &Value) -> Option<BigRational> {
    match value {
        Value::Bool(flag) => Some(ratio(i64::from(*flag), 1)),
        Value::Number(number) => decimal(number.as_str()),
        _ => None,
    }
}

/// Equality of decoded JSON values under the archived comparison: numbers by
/// exact value, Booleans equal to the integers 0 and 1, containers elementwise.
pub fn py_eq(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Null, Value::Null) => true,
        (Value::String(a), Value::String(b)) => a == b,
        (Value::Bool(a), Value::Bool(b)) => a == b,
        (Value::Array(a), Value::Array(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(x, y)| py_eq(x, y))
        }
        (Value::Object(a), Value::Object(b)) => {
            a.len() == b.len()
                && a.iter()
                    .all(|(key, x)| b.get(key).is_some_and(|y| py_eq(x, y)))
        }
        _ => match (numeric(left), numeric(right)) {
            (Some(a), Some(b)) => a == b,
            _ => false,
        },
    }
}

/// Equality of an optional value (absent or `null` is `None`) with another.
pub fn opt_eq(left: Option<&Value>, right: Option<&Value>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => py_eq(a, b),
        (Some(a), None) | (None, Some(a)) => a.is_null(),
    }
}

fn repr_str(text: &str) -> String {
    let quote = if text.contains('\'') && !text.contains('"') { '"' } else { '\'' };
    let mut out = String::from(quote);
    for character in text.chars() {
        match character {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

fn repr(value: &Value) -> String {
    match value {
        Value::String(text) => repr_str(text),
        other => py_str(other),
    }
}

/// `str(value)` for a decoded JSON value.
pub fn py_str(value: &Value) -> String {
    match value {
        Value::Null => "None".to_owned(),
        Value::Bool(true) => "True".to_owned(),
        Value::Bool(false) => "False".to_owned(),
        Value::Number(number) => number.as_str().to_owned(),
        Value::String(text) => text.clone(),
        Value::Array(items) => format!(
            "[{}]",
            items.iter().map(repr).collect::<Vec<_>>().join(", ")
        ),
        Value::Object(fields) => format!(
            "{{{}}}",
            fields
                .iter()
                .map(|(key, item)| format!("{}: {}", repr_str(key), repr(item)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

/// A JSON number from a literal token, kept verbatim.
pub fn number(token: &str) -> Value {
    match serde_json::from_str::<Value>(token) {
        Ok(value @ Value::Number(_)) => value,
        _ => panic!("not a JSON number literal: {token}"),
    }
}

/// The shortest decimal of a rational with a terminating expansion of at most
/// `digits` fractional places, written as a binary64 `repr` would print it.
/// Returns `None` if the rational needs more places.
pub fn float_repr(value: &BigRational, digits: usize) -> Option<String> {
    let scale = BigInt::from(10).pow(u32::try_from(digits).ok()?);
    let scaled = value * BigRational::from_integer(scale);
    if !scaled.is_integer() {
        return None;
    }
    let units = scaled.to_integer();
    let negative = units.sign() == Sign::Minus;
    let text = units.magnitude().to_string();
    let padded = format!("{text:0>width$}", width = digits + 1);
    let (whole, fraction) = padded.split_at(padded.len() - digits);
    let fraction = fraction.trim_end_matches('0');
    let fraction = if fraction.is_empty() { "0" } else { fraction };
    Some(format!("{}{whole}.{fraction}", if negative { "-" } else { "" }))
}

/// A float-valued JSON number for an exact rational with at most `digits` places.
pub fn float_number(value: &BigRational, digits: usize) -> Value {
    number(&float_repr(value, digits).expect("terminating decimal"))
}

pub fn ratio(numerator: i64, denominator: i64) -> BigRational {
    BigRational::new(BigInt::from(numerator), BigInt::from(denominator))
}

pub fn object(value: &Value) -> Option<&Object> {
    value.as_object()
}
