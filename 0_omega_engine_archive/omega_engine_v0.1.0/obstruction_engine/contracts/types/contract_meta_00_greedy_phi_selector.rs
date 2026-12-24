//! # Meta-00 Greedy Phi Selector Validity Contract
//!
//! Witness and violation types for the Meta-00 greedy Φ-based
//! operator selector configuration.
//!
//! ## Classification
//! This is a **configuration validity contract**, not a meta-rule itself.
//! It validates that the GreedyPhiSelector's parameters are well-formed
//! (finite thresholds, valid ranges) before the selector is used by
//! the engine's operator selection pipeline.
//!
//! ## Validated invariants
//! - **Threshold finiteness:** selector thresholds must be finite (no NaN/Inf)
//!
//! ## Matching validation file
//! `obstruction_engine/validation/meta_00_greedy_phi_selector_validation.rs`

use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

/// Witness proving the GreedyPhiSelector configuration is valid.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Meta00SelectorValidityWitness;

impl ValidationWitness for Meta00SelectorValidityWitness {
    fn property(&self) -> &'static str {
        "meta_00_selector_validity"
    }
}

/// Violations the GreedyPhiSelector validity check can emit.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Meta00SelectorValidityViolation {
    /// A selection threshold is NaN or Inf.
    NonFiniteThreshold,
}

impl ValidationViolation for Meta00SelectorValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NonFiniteThreshold => "NON_FINITE_THRESHOLD",
        }
    }
}
