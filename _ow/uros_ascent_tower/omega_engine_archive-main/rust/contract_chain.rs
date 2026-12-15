//! # Chain Validity Contract
//!
//! Witness and violation types for Chain0, Chain1, and Chain2 BaseType validation.
//!
//! ## Validated invariants
//! - **Coefficient finiteness:** all coefficients are finite (no NaN/Inf)
//!
//! ## Matching validation file
//! `obstruction_engine/validation/chain_validation.rs`

use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

/// Witness proving a Chain is structurally valid.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChainValidityWitness {
    pub dimension: usize,
}

impl ValidationWitness for ChainValidityWitness {
    fn property(&self) -> &'static str {
        "chain_validity"
    }
}

/// Violations that a Chain validity check can emit.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ChainValidityViolation {
    /// A coefficient at the given index is NaN or Inf.
    NonFiniteCoefficient { index: usize },
}

impl ValidationViolation for ChainValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NonFiniteCoefficient { .. } => "NON_FINITE_COEFFICIENT",
        }
    }
}
