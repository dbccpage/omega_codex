//! Exact rational checkers behind four Gleason receipts in `dag/derivations/evidence/lean_receipts`:
//!
//! * `gleason_finite_model_receipt.json` ([`finite`]): Phase 2, the finite and exact-arithmetic
//!   Gleason model over Q(i)^3.
//! * `gleason_continuum_shadow_receipt.json` ([`shadow`]): Phase 3, the continuum shadow and
//!   9-ray tomography bridge.
//! * `gleason_continuum_development_receipt.json` ([`development`]): Phase 4, the continuum
//!   Gleason development.
//! * `continuum_derivation_spine_receipt.json` ([`spine`]): Phase 5, the 8-stage continuum
//!   derivation spine.
//!
//! AuthorityEffect: None. Every receipt check runs fixed finite instances in exact `BigRational`
//! and Gaussian-rational arithmetic, with no floating point. A passing check witnesses those
//! instances only; the general statements are the Lean modules the receipts name.
//!
//! [`lean_audit`] is the fail-closed axiom and inventory audit of the Gleason Lean modules
//! (`gleason-checks lean-audit`), with its expectation file `gleason_lean_audit.json`. It does
//! no arithmetic: it reads the pinned Lean sources and the text Lean prints for the emitted
//! audit file, and does not run Lean itself. AuthorityEffect: None.
//!
//! Every check returns [`Check`], so a failed identity comes back as an [`CheckError`] naming
//! the identity instead of a panic.

pub mod development;
pub mod exact;
pub mod finite;
pub mod gauss;
pub mod herm_form;
pub mod json;
pub mod ks_no_colouring;
pub mod lean_audit;
pub mod lean_source;
pub mod padic;
pub mod rays;
pub mod receipt;
pub mod scenario;
pub mod shadow;
pub mod spine;
pub mod tfq_0307;
pub mod tfq_1057_s10;
pub mod tfq_1057_s11;
pub mod tfq_1057_s12;
pub mod tfq_1057_s9;

/// A failed certificate: the identity or bound that did not hold, in words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckError(pub String);

impl std::fmt::Display for CheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for CheckError {}

/// The result of every check in this crate.
pub type Check<T> = Result<T, CheckError>;

/// Return `Err(CheckError)` with the formatted message unless the condition holds.
#[macro_export]
macro_rules! ensure {
    ($cond:expr, $($msg:tt)+) => {
        if !($cond) {
            return Err($crate::CheckError(format!($($msg)+)));
        }
    };
}

/// Return `Err(CheckError)` with the formatted message.
#[macro_export]
macro_rules! fail {
    ($($msg:tt)+) => {
        return Err($crate::CheckError(format!($($msg)+)))
    };
}
