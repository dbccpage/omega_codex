//! dirichlet_error.rs
//! Base error types for Dirichlet parameter memory.

// contract:declared
pub const CONTRACT_ID: &'static str = "BASETYPE_DIRICHLET_ERROR";

use std::fmt;

#[derive(Clone, Debug, PartialEq)]
pub enum DirichletError {
    EmptyCategories,
    InvalidAlpha(f64),
    IndexOutOfBounds { idx: usize, n: usize },
    DimensionMismatch { expected: usize, got: usize },
    UnknownKey(String),
}

impl fmt::Display for DirichletError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DirichletError::EmptyCategories => write!(f, "no categories provided"),
            DirichletError::InvalidAlpha(a) => write!(f, "invalid alpha value: {} (must be > 0)", a),
            DirichletError::IndexOutOfBounds { idx, n } =>
                write!(f, "category index {} out of bounds (n={})", idx, n),
            DirichletError::DimensionMismatch { expected, got } =>
                write!(f, "dimension mismatch: expected {}, got {}", expected, got),
            DirichletError::UnknownKey(k) =>
                write!(f, "unknown problem class key: {}", k),
        }
    }
}

impl std::error::Error for DirichletError {}
