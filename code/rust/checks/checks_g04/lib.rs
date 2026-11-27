//! Repository checks, group 04. Each former `scripts/<name>.py` is a binary in `src/bin`;
//! the logic lives in the modules below so the tests in `tests/` can call it.
//!
//! All stated results are computed over integers, bit masks or `BigRational`; the only
//! floating point is the one-decimal percentage column of the audit's Markdown table.

pub mod audit_deps;
pub mod cli;
pub mod exact;
pub mod f2_degree_tower;
pub mod gamma_reconciliation;
pub mod holonomy_census;
pub mod hygiene;
pub mod local_tomography;
pub mod obstruction_readings;
pub mod papers;
pub mod pyjson;
pub mod tripartite;
