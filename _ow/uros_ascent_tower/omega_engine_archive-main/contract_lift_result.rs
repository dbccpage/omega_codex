//! # LiftResult Contract
//!
//! Validation witness and violation types for the `LiftResult` struct.
//!
//! ## Contract
//!
//! | Invariant | Violation Code |
//! |-----------|----------------|
//! | `added_nodes > 0` | `ZERO_ADDED_NODES` |
//! | `added_edges > 0` | `ZERO_ADDED_EDGES` |
//! | `created_node_names.len() == added_nodes` | `NODE_NAMES_LENGTH_MISMATCH` |

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;
use crate::obstruction_engine::types::lift_primitive::LiftResult;
use serde::{Deserialize, Serialize};

pub const PROPERTY_LIFT_RESULT_VALIDITY: &str = "lift_result_validity";

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LiftResultWitness;

impl ValidationWitness for LiftResultWitness {
    fn property(&self) -> &'static str {
        PROPERTY_LIFT_RESULT_VALIDITY
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum LiftResultViolation {
    /// Lift produced zero added nodes.
    ZeroAddedNodes,
    /// Lift produced zero added edges.
    ZeroAddedEdges,
    /// `created_node_names` length does not match `added_nodes`.
    NodeNamesLengthMismatch { expected: usize, got: usize },
}

impl LiftResultViolation {
    pub fn all_codes() -> &'static [&'static str] {
        &[
            "ZERO_ADDED_NODES",
            "ZERO_ADDED_EDGES",
            "NODE_NAMES_LENGTH_MISMATCH",
        ]
    }
}

impl ValidationViolation for LiftResultViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::ZeroAddedNodes => "ZERO_ADDED_NODES",
            Self::ZeroAddedEdges => "ZERO_ADDED_EDGES",
            Self::NodeNamesLengthMismatch { .. } => "NODE_NAMES_LENGTH_MISMATCH",
        }
    }
}

/// Validate a `LiftResult` against its structural contract.
pub fn validate_lift_result(result: &LiftResult) -> Result<(), LiftResultViolation> {
    if result.added_nodes == 0 {
        return Err(LiftResultViolation::ZeroAddedNodes);
    }
    if result.added_edges == 0 {
        return Err(LiftResultViolation::ZeroAddedEdges);
    }
    if result.created_node_names.len() != result.added_nodes {
        return Err(LiftResultViolation::NodeNamesLengthMismatch {
            expected: result.added_nodes,
            got: result.created_node_names.len(),
        });
    }
    Ok(())
}
