//! Omega Exam lane 1: finite Z2 sign/gauge problems in disguise.
//!
//! AuthorityEffect: None. Model replies are proposals. The host grades them
//! exactly with `omega_homology` and an independent `GaugeBoard` path. No
//! floats, and no functional is computed here (functionals live in
//! `omega_functional`).
pub mod answer;
pub mod arms;
pub mod composite;
pub mod ddc_rows;
pub mod disguise;
pub mod error;
pub mod grade;
pub mod host_solve;
pub mod instance;
pub mod learn;
pub mod ledger;
pub mod manifest;
pub mod model_port;
pub mod replay;
pub mod report;
pub mod runner;
pub mod script;
pub mod seed;

pub use error::BenchError;
