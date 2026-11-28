//! Finite kernels and diagnostics for the Codex spine (docs/codex_spine.md).
//!
//! Each item states its correspondence to Lean and its limits. Finite checks
//! provide evidence for the cases tested; diagnostic countermodels need not
//! instantiate the hypotheses of the Lean statement they examine.

pub mod floor;
pub mod floor_dependency_ledger;
pub mod distinction;
pub mod supply;
pub mod succession;
pub mod information;
pub mod identity;
pub mod own_language;
pub mod own_language_stage10;
pub mod check_search_cost;
pub mod certificate_verifier;
pub mod sign_cancellation;
pub mod signed_tensor_crossing;
