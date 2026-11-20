//! Normal-form checkers copied from the Rust port of the simplex-normal-forms
//! Python package (commit 17a9adf). AuthorityEffect: None.
//!
//! - [`cochain`]: BQNF incremental repair over the sales cochains, and the
//!   BQNF-FSIGN fermion-sign certificate gate.
//! - [`domain`]: the fermion-sign and quantile-sketch normal forms of
//!   `normal_forms/domain/quantum_forms.py`.
//!
//! Source: omega_codex code/rust/checks/normal_forms/src/. Each copied file
//! names its own source path. Results are runtime finite checks only; no
//! theorem or DAG status follows from them.

pub mod cochain;
pub mod domain;
