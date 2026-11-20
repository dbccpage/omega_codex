//! Exact fermion-sign and quantile-sketch normal forms (BSS-NF, MIC-NF,
//! epsilon-BQNF quantile sketch) and the error, scalar and Python-rendering
//! helpers they use. AuthorityEffect: None.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/src/domain/ (the
//! Rust port of simplex-normal-forms 17a9adf, checked there against pinned
//! Python reference outputs). Only `quantum_forms.rs` and its closure are
//! copied; only the module paths changed.

pub mod error;
pub mod pyfmt;
pub mod quantum_forms;
pub mod scalar;

pub use error::{DomainError, DomainResult, ErrorKind};
pub use scalar::Scalar;
