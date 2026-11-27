//! Railway-oriented results and the typed refusal record.
//!
//! Ports rop/result.py, rop/ok.py, rop/err.py and rop/refusal.py. The Python
//! `Ok`/`Err` dataclasses are the variants of `std::result::Result`; the
//! methods Python adds (`bind`, `map_error`, `recover`, the raising
//! `unwrap`/`unwrap_err`) come from [`RopResultExt`], and `sequence` and
//! `traverse` are free functions. [`Refusal`] validates and normalizes its
//! fields as `Refusal.__post_init__` does.
//!
//! Known limit: Python applies Unicode NFC normalization to refusal text;
//! no normalization crate is available here, so non-ASCII text is kept as
//! given (ASCII text is unaffected by NFC).

use super::pyval::{py_strip, str_repr};
use serde_json::{Map, Value};
use std::fmt;

/// `Result = Union[Ok[T], Err[E]]`, with refusals as the default error.
pub type RopResult<T, E = Refusal> = std::result::Result<T, E>;

/// The ValueError raised by `Err.unwrap()` or `Ok.unwrap_err()`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnwrapError {
    pub message: String,
}

impl fmt::Display for UnwrapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for UnwrapError {}

/// Methods of the Python `Ok`/`Err` classes that `std::result::Result` names differently.
pub trait RopResultExt<T, E>: Sized {
    /// `Ok.bind(f) = f(value)`, `Err.bind(f) = self`.
    fn bind<U>(self, f: impl FnOnce(T) -> RopResult<U, E>) -> RopResult<U, E>;
    /// `Ok.map_error(f) = self`, `Err.map_error(f) = Err(f(error))`.
    fn map_error<F>(self, f: impl FnOnce(E) -> F) -> RopResult<T, F>;
    /// `Ok.recover(f) = self`, `Err.recover(f) = f(error)`.
    fn recover<F>(self, f: impl FnOnce(E) -> RopResult<T, F>) -> RopResult<T, F>;
    /// `unwrap()`: the value, or the ValueError `cannot unwrap Err: {error}`.
    fn checked_unwrap(self) -> std::result::Result<T, UnwrapError>
    where
        E: fmt::Display;
    /// `unwrap_err()`: the error, or the ValueError `cannot unwrap_err from Ok`.
    fn checked_unwrap_err(self) -> std::result::Result<E, UnwrapError>;
}

impl<T, E> RopResultExt<T, E> for RopResult<T, E> {
    fn bind<U>(self, f: impl FnOnce(T) -> RopResult<U, E>) -> RopResult<U, E> {
        self.and_then(f)
    }
    fn map_error<F>(self, f: impl FnOnce(E) -> F) -> RopResult<T, F> {
        self.map_err(f)
    }
    fn recover<F>(self, f: impl FnOnce(E) -> RopResult<T, F>) -> RopResult<T, F> {
        self.or_else(f)
    }
    fn checked_unwrap(self) -> std::result::Result<T, UnwrapError>
    where
        E: fmt::Display,
    {
        self.map_err(|e| UnwrapError { message: format!("cannot unwrap Err: {e}") })
    }
    fn checked_unwrap_err(self) -> std::result::Result<E, UnwrapError> {
        match self {
            Ok(_) => Err(UnwrapError { message: "cannot unwrap_err from Ok".into() }),
            Err(e) => Ok(e),
        }
    }
}

/// Combine Results into one Result holding every value, stopping at the first Err.
pub fn sequence<T, E>(results: impl IntoIterator<Item = RopResult<T, E>>) -> RopResult<Vec<T>, E> {
    let mut values = Vec::new();
    for r in results {
        values.push(r?);
    }
    Ok(values)
}

/// Map each item to a Result and collect the values, stopping at the first Err.
pub fn traverse<I, U, E>(
    items: impl IntoIterator<Item = I>,
    mut f: impl FnMut(I) -> RopResult<U, E>,
) -> RopResult<Vec<U>, E> {
    let mut values = Vec::new();
    for item in items {
        values.push(f(item)?);
    }
    Ok(values)
}

/// The ValueError raised when a refusal field is malformed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefusalFieldError {
    pub message: String,
}

impl fmt::Display for RefusalFieldError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for RefusalFieldError {}

fn require_text(value: &str, field: &str) -> Result<String, RefusalFieldError> {
    let stripped = py_strip(value);
    if stripped.is_empty() {
        return Err(RefusalFieldError { message: format!("{field} must be a non-empty string") });
    }
    Ok(stripped.to_string())
}

/// `^[A-Za-z0-9][A-Za-z0-9._:/@-]*$`
fn is_identifier(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphanumeric() => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | ':' | '/' | '@' | '-'))
}

/// Canonical typed refusal record.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Refusal {
    code: String,
    message: String,
    locus: String,
    details: Vec<(String, String)>,
}

impl Refusal {
    /// Validate and normalize: code is a canonical identifier, message is
    /// non-empty text, a non-empty locus is non-empty after stripping, detail
    /// keys are non-empty and unique, and details are sorted.
    pub fn new(
        code: &str,
        message: &str,
        locus: &str,
        details: &[(&str, &str)],
    ) -> Result<Refusal, RefusalFieldError> {
        let code = require_text(code, "code")?;
        if !is_identifier(&code) {
            return Err(RefusalFieldError { message: "code must be a canonical identifier".into() });
        }
        let message = require_text(message, "message")?;
        let locus = if locus.is_empty() { String::new() } else { require_text(locus, "locus")? };
        let mut normalized = Vec::with_capacity(details.len());
        for (k, v) in details {
            normalized.push((require_text(k, "detail key")?, (*v).to_string()));
        }
        let mut keys: Vec<&String> = normalized.iter().map(|(k, _)| k).collect();
        keys.sort();
        keys.dedup();
        if keys.len() != normalized.len() {
            return Err(RefusalFieldError { message: "refusal detail keys must be unique".into() });
        }
        normalized.sort();
        Ok(Refusal { code, message, locus, details: normalized })
    }

    /// A refusal built by this crate from a literal code and a non-empty message.
    pub(crate) fn internal(code: &str, message: &str, locus: &str) -> Refusal {
        Refusal::new(code, message, locus, &[]).unwrap_or_else(|_| Refusal {
            code: code.to_string(),
            message: message.to_string(),
            locus: locus.to_string(),
            details: Vec::new(),
        })
    }

    pub fn code(&self) -> &str {
        &self.code
    }
    pub fn message(&self) -> &str {
        &self.message
    }
    pub fn locus(&self) -> &str {
        &self.locus
    }
    pub fn details(&self) -> &[(String, String)] {
        &self.details
    }

    /// `Refusal.to_dict()`.
    pub fn to_map(&self) -> Map<String, Value> {
        let mut details = Map::new();
        for (k, v) in &self.details {
            details.insert(k.clone(), Value::String(v.clone()));
        }
        let mut m = Map::new();
        m.insert("code".into(), Value::String(self.code.clone()));
        m.insert("message".into(), Value::String(self.message.clone()));
        m.insert("locus".into(), Value::String(self.locus.clone()));
        m.insert("details".into(), Value::Object(details));
        m
    }
}

impl fmt::Display for Refusal {
    /// The dataclass repr Python prints in `cannot unwrap Err: ...`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let pairs: Vec<String> =
            self.details.iter().map(|(k, v)| format!("({}, {})", str_repr(k), str_repr(v))).collect();
        let details = match pairs.len() {
            0 => "()".to_string(),
            1 => format!("({},)", pairs[0]),
            _ => format!("({})", pairs.join(", ")),
        };
        write!(
            f,
            "Refusal(code={}, message={}, locus={}, details={})",
            str_repr(&self.code),
            str_repr(&self.message),
            str_repr(&self.locus),
            details
        )
    }
}
