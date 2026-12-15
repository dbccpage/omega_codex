//! # Meta-00 Selection Validity Contract
//!
//! Witness and violation types for validating a completed Meta-00
//! operator selection event.
//!
//! ## Classification
//! This is a **selection-event validity contract**. It validates that
//! an operator selection decision produced by Meta-00 satisfies Φ
//! discipline: both Φ_before and Φ_after must be finite, and the
//! delta must satisfy the declared constraint.
//!
//! ## Validated invariants
//! - **Φ_before finiteness:** `Φ(state_before)` must be finite
//! - **Φ_after finiteness:** `Φ(state_after)` must be finite
//! - **Φ delta validity:** `Φ_after - Φ_before` must satisfy the
//!   declared monotonicity constraint (e.g., non-increasing for lambdas)
//!
//! ## Matching validation file
//! `obstruction_engine/validation/meta_00_selection_validation.rs`

use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

/// Witness proving a Meta-00 selection event satisfies Φ discipline.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Meta00SelectionValidityWitness;

impl ValidationWitness for Meta00SelectionValidityWitness {
    fn property(&self) -> &'static str {
        "meta_00_selection_validity"
    }
}

/// Violations the Meta-00 selection validity check can emit.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Meta00SelectionValidityViolation {
    /// `Φ(state_before)` is NaN or Inf.
    NonFinitePhiBefore,
    /// `Φ(state_after)` is NaN or Inf.
    NonFinitePhiAfter,
    /// `Φ_after - Φ_before` violates the declared monotonicity constraint.
    InvalidPhiDelta,
}

impl ValidationViolation for Meta00SelectionValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NonFinitePhiBefore => "NON_FINITE_PHI_BEFORE",
            Self::NonFinitePhiAfter => "NON_FINITE_PHI_AFTER",
            Self::InvalidPhiDelta => "INVALID_PHI_DELTA",
        }
    }
}
