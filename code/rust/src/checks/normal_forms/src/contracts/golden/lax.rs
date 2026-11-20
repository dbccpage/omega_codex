//! Field readers that follow pydantic v2 lax-mode validation.
//!
//! The golden schema files are pydantic models. Validation there collects every
//! field issue with its location instead of stopping at the first, coerces in
//! lax mode (`"yes"` to `True`, `"5"` and `5.0` to `5`), rejects unknown keys
//! on `extra="forbid"` models and runs `after` model validators only when all
//! fields passed. These helpers reproduce that over [`PyValue`] input.

use std::fmt;

use crate::contracts::pyvalue::{py_strip, PyDict, PyValue};

/// One validation issue: a dotted location (pydantic `loc`), a pydantic error
/// type name, and a message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaIssue {
    /// `'.'.join(map(str, loc))`; empty for a model-level validator.
    pub loc: String,
    /// The pydantic error type, such as `missing` or `string_type`.
    pub kind: String,
    /// A readable message.
    pub message: String,
}

/// All issues found while validating one document.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct SchemaIssues(pub Vec<SchemaIssue>);

impl SchemaIssues {
    /// Sorted, de-duplicated issue locations.
    pub fn locations(&self) -> Vec<String> {
        let mut locs: Vec<String> = self.0.iter().map(|i| i.loc.clone()).collect();
        locs.sort();
        locs.dedup();
        locs
    }
}

impl fmt::Display for SchemaIssues {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (n, i) in self.0.iter().enumerate() {
            if n > 0 {
                writeln!(f)?;
            }
            write!(f, "{}: {} ({})", i.loc, i.message, i.kind)?;
        }
        Ok(())
    }
}

impl std::error::Error for SchemaIssues {}

/// Issue collector.
#[derive(Debug, Default)]
pub struct Issues(pub Vec<SchemaIssue>);

impl Issues {
    /// Records an issue.
    pub fn push(&mut self, loc: &str, kind: &str, message: impl Into<String>) {
        self.0.push(SchemaIssue { loc: loc.to_string(), kind: kind.to_string(), message: message.into() });
    }

    /// Number of issues so far.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// True when no issue was recorded.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// `prefix.part`, or `part` at the root.
pub fn join(prefix: &str, part: &str) -> String {
    if prefix.is_empty() {
        part.to_string()
    } else {
        format!("{prefix}.{part}")
    }
}

/// A nested model input must be a mapping.
pub fn as_model<'a>(v: &'a PyValue, loc: &str, issues: &mut Issues) -> Option<&'a PyDict> {
    match v {
        PyValue::Dict(d) => Some(d),
        _ => {
            issues.push(loc, "model_type", "Input should be a valid dictionary or instance of Model");
            None
        }
    }
}

/// `extra="forbid"`: every key outside `known` is an issue.
pub fn forbid_extra(d: &PyDict, known: &[&str], loc: &str, issues: &mut Issues) {
    for k in d.keys() {
        if !known.contains(&k) {
            issues.push(&join(loc, k), "extra_forbidden", "Extra inputs are not permitted");
        }
    }
}

/// `extra="allow"`: the keys outside `known`, kept.
pub fn extra_of(d: &PyDict, known: &[&str]) -> PyDict {
    d.iter().filter(|(k, _)| !known.contains(k)).map(|(k, v)| (k.to_string(), v.clone())).collect()
}

/// A required field; `missing` when absent.
pub fn required<T>(
    d: &PyDict,
    key: &str,
    loc: &str,
    issues: &mut Issues,
    read: impl FnOnce(&PyValue, &str, &mut Issues) -> Option<T>,
) -> Option<T> {
    let at = join(loc, key);
    match d.get(key) {
        Some(v) => read(v, &at, issues),
        None => {
            issues.push(&at, "missing", "Field required");
            None
        }
    }
}

/// A field with a default used when the key is absent.
pub fn with_default<T>(
    d: &PyDict,
    key: &str,
    loc: &str,
    issues: &mut Issues,
    default: impl FnOnce() -> T,
    read: impl FnOnce(&PyValue, &str, &mut Issues) -> Option<T>,
) -> Option<T> {
    match d.get(key) {
        Some(v) => read(v, &join(loc, key), issues),
        None => Some(default()),
    }
}

/// An `X | None = None` field.
pub fn optional<T>(
    d: &PyDict,
    key: &str,
    loc: &str,
    issues: &mut Issues,
    read: impl FnOnce(&PyValue, &str, &mut Issues) -> Option<T>,
) -> Option<Option<T>> {
    match d.get(key) {
        None | Some(PyValue::None) => Some(None),
        Some(v) => read(v, &join(loc, key), issues).map(Some),
    }
}

/// A required `X | None` field (no default).
pub fn required_nullable<T>(
    d: &PyDict,
    key: &str,
    loc: &str,
    issues: &mut Issues,
    read: impl FnOnce(&PyValue, &str, &mut Issues) -> Option<T>,
) -> Option<Option<T>> {
    let at = join(loc, key);
    match d.get(key) {
        None => {
            issues.push(&at, "missing", "Field required");
            None
        }
        Some(PyValue::None) => Some(None),
        Some(v) => read(v, &at, issues).map(Some),
    }
}

/// `str`.
pub fn read_str(v: &PyValue, loc: &str, issues: &mut Issues) -> Option<String> {
    match v {
        PyValue::Str(s) => Some(s.clone()),
        _ => {
            issues.push(loc, "string_type", "Input should be a valid string");
            None
        }
    }
}

/// Lax `bool` coercion, without recording an issue.
pub fn lax_bool(v: &PyValue) -> Option<bool> {
    match v {
        PyValue::Bool(b) => Some(*b),
        PyValue::Int(0) => Some(false),
        PyValue::Int(1) => Some(true),
        PyValue::Float(f) if *f == 0.0 => Some(false),
        PyValue::Float(f) if *f == 1.0 => Some(true),
        PyValue::Str(s) => match s.to_lowercase().as_str() {
            "0" | "off" | "f" | "false" | "n" | "no" => Some(false),
            "1" | "on" | "t" | "true" | "y" | "yes" => Some(true),
            _ => None,
        },
        _ => None,
    }
}

/// `bool`.
pub fn read_bool(v: &PyValue, loc: &str, issues: &mut Issues) -> Option<bool> {
    let got = lax_bool(v);
    if got.is_none() {
        let kind = if matches!(v, PyValue::None | PyValue::List(_) | PyValue::Dict(_)) {
            "bool_type"
        } else {
            "bool_parsing"
        };
        issues.push(loc, kind, "Input should be a valid boolean");
    }
    got
}

/// `int`.
pub fn read_int(v: &PyValue, loc: &str, issues: &mut Issues) -> Option<i128> {
    match v {
        PyValue::Int(i) => Some(*i),
        PyValue::Bool(b) => Some(*b as i128),
        PyValue::Float(f) if f.is_finite() && f.fract() == 0.0 && f.abs() < 1.7e38 => Some(*f as i128),
        PyValue::Float(_) => {
            issues.push(loc, "int_from_float", "Input should be a valid integer, got a number with a fractional part");
            None
        }
        PyValue::Str(s) => {
            let t = py_strip(s);
            if let Ok(i) = t.parse::<i128>() {
                return Some(i);
            }
            match t.parse::<f64>() {
                Ok(f) if f.is_finite() && f.fract() == 0.0 && t.contains('.') => Some(f as i128),
                _ => {
                    issues.push(loc, "int_parsing", "Input should be a valid integer, unable to parse string as an integer");
                    None
                }
            }
        }
        _ => {
            issues.push(loc, "int_type", "Input should be a valid integer");
            None
        }
    }
}

/// `Literal[...]` of strings.
pub fn read_literal(v: &PyValue, allowed: &[&str], loc: &str, issues: &mut Issues) -> Option<String> {
    match v {
        PyValue::Str(s) if allowed.contains(&s.as_str()) => Some(s.clone()),
        _ => {
            let names: Vec<String> = allowed.iter().map(|a| format!("'{a}'")).collect();
            issues.push(loc, "literal_error", format!("Input should be {}", names.join(" or ")));
            None
        }
    }
}

/// `list[T]`.
pub fn read_list<T>(
    v: &PyValue,
    loc: &str,
    issues: &mut Issues,
    mut item: impl FnMut(&PyValue, &str, &mut Issues) -> Option<T>,
) -> Option<Vec<T>> {
    let PyValue::List(items) = v else {
        issues.push(loc, "list_type", "Input should be a valid list");
        return None;
    };
    let before = issues.len();
    let out: Vec<Option<T>> = items
        .iter()
        .enumerate()
        .map(|(n, x)| item(x, &join(loc, &n.to_string()), issues))
        .collect();
    if issues.len() > before {
        return None;
    }
    out.into_iter().collect()
}

/// `list[Any]`.
pub fn read_any_list(v: &PyValue, loc: &str, issues: &mut Issues) -> Option<Vec<PyValue>> {
    read_list(v, loc, issues, |x, _, _| Some(x.clone()))
}

/// `list[str]`.
pub fn read_str_list(v: &PyValue, loc: &str, issues: &mut Issues) -> Option<Vec<String>> {
    read_list(v, loc, issues, read_str)
}

/// `dict[str, Any]`.
pub fn read_any_dict(v: &PyValue, loc: &str, issues: &mut Issues) -> Option<PyDict> {
    match v {
        PyValue::Dict(d) => Some(d.clone()),
        _ => {
            issues.push(loc, "dict_type", "Input should be a valid dictionary");
            None
        }
    }
}

/// `dict[str, T]`, in key order.
pub fn read_dict<T>(
    v: &PyValue,
    loc: &str,
    issues: &mut Issues,
    mut item: impl FnMut(&PyValue, &str, &mut Issues) -> Option<T>,
) -> Option<Vec<(String, T)>> {
    let PyValue::Dict(d) = v else {
        issues.push(loc, "dict_type", "Input should be a valid dictionary");
        return None;
    };
    let before = issues.len();
    let out: Vec<(String, Option<T>)> =
        d.iter().map(|(k, x)| (k.to_string(), item(x, &join(loc, k), issues))).collect();
    if issues.len() > before {
        return None;
    }
    out.into_iter().map(|(k, v)| v.map(|v| (k, v))).collect()
}
