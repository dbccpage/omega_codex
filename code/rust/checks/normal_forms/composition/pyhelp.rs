//! Small Python-semantics helpers private to the composition port.
//!
//! Everything general (truthiness, `str()`, `repr()`, `float()`, `int()`,
//! hashing keys) comes from [`crate::cochain::pyval`]; this file only adds the
//! few renderings and conversions `multi_hop_composition.py` needs on top:
//! tuple `repr`, `round(x, n)`, first-maximum `max()`, and the mapping from
//! domain errors to [`PyError`].

use serde_json::{Map, Value};

use crate::cochain::pyval::{py_float, py_int, py_repr, str_repr, PyError, PyErrorKind};
use crate::domain::error::{DomainError, ErrorKind};

/// A domain error seen as the Python exception it ports.
pub(crate) fn from_domain(e: DomainError) -> PyError {
    let kind = match e.kind {
        ErrorKind::Value => PyErrorKind::ValueError,
        ErrorKind::Type => PyErrorKind::TypeError,
        ErrorKind::Key => PyErrorKind::KeyError,
        ErrorKind::Index => PyErrorKind::IndexError,
    };
    PyError::new(kind, e.message)
}

/// `repr(tuple(items))` for already-rendered element reprs.
pub(crate) fn tuple_of_reprs(items: &[String]) -> String {
    match items.len() {
        1 => format!("({},)", items[0]),
        _ => format!("({})", items.join(", ")),
    }
}

/// `repr(tuple_of_str)`.
pub(crate) fn str_tuple_repr<S: AsRef<str>>(items: &[S]) -> String {
    tuple_of_reprs(&items.iter().map(|s| str_repr(s.as_ref())).collect::<Vec<_>>())
}

/// `repr(tuple_of_values)`.
pub(crate) fn value_tuple_repr(items: &[Value]) -> String {
    tuple_of_reprs(&items.iter().map(py_repr).collect::<Vec<_>>())
}

/// `row[key]`, raising `KeyError` like a Python dict.
pub(crate) fn item<'a>(row: &'a Map<String, Value>, key: &str) -> Result<&'a Value, PyError> {
    row.get(key).ok_or_else(|| PyError::new(PyErrorKind::KeyError, str_repr(key)))
}

/// `int(row[key])` as a 64-bit integer.
pub(crate) fn int_item(row: &Map<String, Value>, key: &str) -> Result<i64, PyError> {
    let i = py_int(item(row, key)?)?;
    i64::try_from(&i).map_err(|_| PyError::overflow("Python int too large to convert to SQLite INTEGER"))
}

/// `float(row[key])`.
pub(crate) fn float_item(row: &Map<String, Value>, key: &str) -> Result<f64, PyError> {
    py_float(item(row, key)?)
}

/// `float(row.get(key, 0.0))`.
pub(crate) fn float_get_or_zero(row: &Map<String, Value>, key: &str) -> Result<f64, PyError> {
    match row.get(key) {
        Some(v) => py_float(v),
        None => Ok(0.0),
    }
}

/// `row.get(key)` with a missing key read as `None`.
pub(crate) fn get_or_null<'a>(row: &'a Map<String, Value>, key: &str) -> &'a Value {
    const NULL: &Value = &Value::Null;
    row.get(key).unwrap_or(NULL)
}

/// Python `round(x, ndigits)` for a finite float and a small non-negative `ndigits`.
///
/// Rust's fixed-precision formatting is correctly rounded with ties to even on
/// the exact binary value, which is what CPython's `round` computes.
pub fn py_round(x: f64, ndigits: usize) -> f64 {
    if !x.is_finite() {
        return x;
    }
    format!("{x:.ndigits$}").parse::<f64>().unwrap_or(x)
}

/// Python `max(a, b, ...)` over floats: the first maximal argument wins.
pub(crate) fn py_max(values: &[f64]) -> f64 {
    let mut best = values[0];
    for &v in &values[1..] {
        if v > best {
            best = v;
        }
    }
    best
}

/// A JSON number for a Python float (`None` for a non-finite value, as `json` cannot hold it).
pub(crate) fn float_value(x: f64) -> Value {
    serde_json::Number::from_f64(x).map(Value::Number).unwrap_or(Value::Null)
}
