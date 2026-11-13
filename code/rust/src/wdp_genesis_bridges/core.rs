//! Refusal outcomes shared by the genesis-bridge modules.
//!
//! Port of the parts of `code/python/src/wdp/core.py` that the genesis bridges
//! use (`RefusalCode`, `Accepted`/`Refused`). The Python runtime float and bool
//! firewall (`require_int`, `require_fraction`, `require_vector`) has no Rust
//! counterpart here: the APIs take `BigInt`, `BigRational` or integer indices,
//! so a float or bool cannot be passed in the first place.

use std::fmt;

/// Refusal categories used by the genesis bridges (a subset of the Python enum).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RefusalCode {
    InvalidInput,
    CertificateMismatch,
    NoRule,
    NotRetained,
    ScopeViolation,
}

/// A refused computation: a code and a human-readable message.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refusal {
    pub code: RefusalCode,
    pub message: String,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}: {}", self.code, self.message)
    }
}

/// `Ok` is the Python `Accepted`, `Err` is `Refused`.
pub type Outcome<T> = Result<T, Refusal>;

pub(crate) fn refuse<T>(code: RefusalCode, message: impl Into<String>) -> Outcome<T> {
    Err(Refusal {
        code,
        message: message.into(),
    })
}
