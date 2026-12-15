//! Python value rules for JSON documents. AuthorityEffect: None.
//!
//! The Level Engine compared and printed JSON values with Python's rules:
//! `True == 1`, `str()` of a string has no quotes, `repr()` of a dict uses
//! single quotes. These helpers keep the ported details and verdicts byte
//! for byte the same.

use num_bigint::BigInt;
use serde_json::Value;

/// The integer a value stands for under Python's `==` (bools are 0 and 1).
pub fn py_int(value: &Value) -> Option<BigInt> {
    match value {
        Value::Bool(b) => Some(BigInt::from(*b as u8)),
        Value::Number(n) => n.to_string().parse::<BigInt>().ok(),
        _ => None,
    }
}

/// Python `isinstance(value, int)` (bools included).
pub fn is_py_int(value: &Value) -> bool {
    py_int(value).is_some()
}

/// Python `isinstance(value, int) and not isinstance(value, bool)`.
pub fn is_plain_int(value: &Value) -> bool {
    matches!(value, Value::Number(_)) && py_int(value).is_some()
}

/// Python `==` between two optional JSON values (`None` for a missing key).
pub fn py_eq(a: Option<&Value>, b: Option<&Value>) -> bool {
    let a = a.unwrap_or(&Value::Null);
    let b = b.unwrap_or(&Value::Null);
    match (a, b) {
        (Value::Null, Value::Null) => true,
        (Value::String(x), Value::String(y)) => x == y,
        (Value::Array(x), Value::Array(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| py_eq(Some(p), Some(q)))
        }
        (Value::Object(x), Value::Object(y)) => {
            x.len() == y.len()
                && x.iter()
                    .all(|(k, v)| y.get(k).is_some_and(|w| py_eq(Some(v), Some(w))))
        }
        _ => match (py_int(a), py_int(b)) {
            (Some(p), Some(q)) => p == q,
            _ => false,
        },
    }
}

fn repr_string(text: &str) -> String {
    let quote = if text.contains('\'') && !text.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::new();
    out.push(quote);
    for ch in text.chars() {
        match ch {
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

/// Python `repr()` of a JSON value (keys in sorted order).
pub fn py_repr(value: &Value) -> String {
    match value {
        Value::Null => "None".to_owned(),
        Value::Bool(true) => "True".to_owned(),
        Value::Bool(false) => "False".to_owned(),
        Value::Number(n) => n.to_string(),
        Value::String(s) => repr_string(s),
        Value::Array(items) => {
            format!(
                "[{}]",
                items.iter().map(py_repr).collect::<Vec<_>>().join(", ")
            )
        }
        Value::Object(fields) => format!(
            "{{{}}}",
            fields
                .iter()
                .map(|(k, v)| format!("{}: {}", repr_string(k), py_repr(v)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

/// Python `str()` of a JSON value.
pub fn py_str(value: &Value) -> String {
    match value {
        Value::String(s) => s.clone(),
        other => py_repr(other),
    }
}

/// Python `str()` of an optional value (`None` when missing).
pub fn py_str_opt(value: Option<&Value>) -> String {
    value.map(py_str).unwrap_or_else(|| "None".to_owned())
}

/// Python bool formatting.
pub fn py_bool(b: bool) -> &'static str {
    if b {
        "True"
    } else {
        "False"
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn python_equality_and_text() {
        assert!(py_eq(Some(&json!(true)), Some(&json!(1))));
        assert!(py_eq(None, Some(&Value::Null)));
        assert!(!py_eq(Some(&json!("1")), Some(&json!(1))));
        assert_eq!(
            py_repr(&json!({"b": [1, null], "a": "x"})),
            "{'a': 'x', 'b': [1, None]}"
        );
        assert_eq!(py_str(&json!("x")), "x");
        assert_eq!(py_repr(&json!("it's")), "\"it's\"");
    }
}
