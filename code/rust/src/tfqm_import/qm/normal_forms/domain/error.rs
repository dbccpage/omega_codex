//! Error type shared by the domain ports.
//!
//! The Python modules raise `ValueError`, `TypeError`, `KeyError` and
//! `IndexError`; each Rust function that can fail returns this error with the
//! same class name and the same message text.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/src/domain/error.rs
//! (port of simplex-normal-forms 17a9adf the exception classes raised by normal_forms/domain/quantum_forms.py; no single Python file).
//! AuthorityEffect: None.

use std::fmt;

/// The Python exception class a domain error stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorKind {
    /// `ValueError`.
    Value,
    /// `TypeError`.
    Type,
    /// `KeyError`.
    Key,
    /// `IndexError`.
    Index,
}

/// A failure raised by a domain function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DomainError {
    /// Which Python exception class this error ports.
    pub kind: ErrorKind,
    /// The message text, identical to the Python message where it is fixed.
    pub message: String,
}

impl DomainError {
    /// A `ValueError` with the given message.
    pub fn value(message: impl Into<String>) -> Self {
        Self { kind: ErrorKind::Value, message: message.into() }
    }

    /// A `TypeError` with the given message.
    pub fn type_error(message: impl Into<String>) -> Self {
        Self { kind: ErrorKind::Type, message: message.into() }
    }

    /// A `KeyError` with the given message.
    pub fn key(message: impl Into<String>) -> Self {
        Self { kind: ErrorKind::Key, message: message.into() }
    }

    /// An `IndexError` with the given message.
    pub fn index(message: impl Into<String>) -> Self {
        Self { kind: ErrorKind::Index, message: message.into() }
    }

    /// The Python class name of this error.
    pub fn class_name(&self) -> &'static str {
        match self.kind {
            ErrorKind::Value => "ValueError",
            ErrorKind::Type => "TypeError",
            ErrorKind::Key => "KeyError",
            ErrorKind::Index => "IndexError",
        }
    }
}

impl fmt::Display for DomainError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for DomainError {}

/// Result alias for the domain ports.
pub type DomainResult<T> = Result<T, DomainError>;
