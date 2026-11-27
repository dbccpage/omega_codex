//! Accept/refuse types for the standalone calculi.
//!
//! Local stand-ins for `wdp.core.RefusalCode`, `Accepted` and `Refused` from
//! `code/python/src/wdp/core.py`. They are defined here so this directory does
//! not depend on the `wdp` port while it is in progress; they should be unified
//! with the `wdp` core types once both land. `Outcome<T>` is `Result<T, Refused>`:
//! `Ok` is Python's `Accepted`, `Err` is `Refused`.
//!
//! Python's `require_int` / `require_fraction` runtime firewalls (refusing floats
//! and booleans) have no counterpart: the Rust signatures take `BigInt` or
//! `BigRational`, so a float or a bool cannot be passed.

use std::fmt;

/// Refusal categories, matching `wdp.core.RefusalCode`.
///
/// Python's prime-triad router and witnessed-reasoning module also name
/// `RefusalCode.INVARIANT_VIOLATION`, which `wdp.core` does not define (the
/// attribute access would raise). Those paths use `CertificateMismatch` here.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RefusalCode {
    InvalidInput,
    CertificateMismatch,
    BudgetExhausted,
    Unbounded,
    NoRule,
    NotRetained,
    ScopeViolation,
}

impl RefusalCode {
    /// The Python enum value.
    pub fn as_str(self) -> &'static str {
        match self {
            RefusalCode::InvalidInput => "INVALID_INPUT",
            RefusalCode::CertificateMismatch => "CERTIFICATE_MISMATCH",
            RefusalCode::BudgetExhausted => "BUDGET_EXHAUSTED",
            RefusalCode::Unbounded => "UNBOUNDED",
            RefusalCode::NoRule => "NO_RULE",
            RefusalCode::NotRetained => "NOT_RETAINED",
            RefusalCode::ScopeViolation => "SCOPE_VIOLATION",
        }
    }
}

/// A typed refusal with a human-readable message.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refused {
    pub code: RefusalCode,
    pub message: String,
}

impl Refused {
    pub fn new(code: RefusalCode, message: impl Into<String>) -> Self {
        Refused {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code.as_str(), self.message)
    }
}

impl std::error::Error for Refused {}

/// `Ok` = accepted, `Err` = refused.
pub type Outcome<T> = Result<T, Refused>;

/// Shorthand for an `Err(Refused)`.
pub(crate) fn refuse<T>(code: RefusalCode, message: impl Into<String>) -> Outcome<T> {
    Err(Refused::new(code, message))
}
