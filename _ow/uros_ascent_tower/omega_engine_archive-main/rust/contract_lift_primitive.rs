//! # LiftPrimitive Contract
//!
//! Validation witness and violation types for the `LiftPrimitive` enum.
//!
//! ## Contract
//!
//! | Invariant | Violation Code |
//! |-----------|----------------|
//! | CycleHub cycle must have ≥ 3 indices | `CYCLE_TOO_SHORT` |
//! | CycleHub indices must be unique | `DUPLICATE_CYCLE_INDEX` |
//! | EdgeSplit edge must have distinct endpoints | `SELF_LOOP_EDGE` |

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;
use crate::obstruction_engine::types::lift_primitive::LiftPrimitive;
use serde::{Deserialize, Serialize};

pub const PROPERTY_LIFT_PRIMITIVE_VALIDITY: &str = "lift_primitive_validity";

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LiftPrimitiveWitness;

impl ValidationWitness for LiftPrimitiveWitness {
    fn property(&self) -> &'static str {
        PROPERTY_LIFT_PRIMITIVE_VALIDITY
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum LiftPrimitiveViolation {
    /// CycleHub requires ≥ 3 cycle indices.
    CycleTooShort { got: usize },
    /// CycleHub cycle indices contain duplicates.
    DuplicateCycleIndex { index: usize },
    /// EdgeSplit edge has identical endpoints (self-loop).
    SelfLoopEdge { node: usize },
}

impl LiftPrimitiveViolation {
    pub fn all_codes() -> &'static [&'static str] {
        &["CYCLE_TOO_SHORT", "DUPLICATE_CYCLE_INDEX", "SELF_LOOP_EDGE"]
    }
}

impl ValidationViolation for LiftPrimitiveViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::CycleTooShort { .. } => "CYCLE_TOO_SHORT",
            Self::DuplicateCycleIndex { .. } => "DUPLICATE_CYCLE_INDEX",
            Self::SelfLoopEdge { .. } => "SELF_LOOP_EDGE",
        }
    }
}

/// Validate a `LiftPrimitive` against its structural contract.
pub fn validate_lift_primitive(prim: &LiftPrimitive) -> Result<(), LiftPrimitiveViolation> {
    match prim {
        LiftPrimitive::CycleHub { cycle_indices } => {
            if cycle_indices.len() < 3 {
                return Err(LiftPrimitiveViolation::CycleTooShort {
                    got: cycle_indices.len(),
                });
            }
            let mut seen = std::collections::HashSet::new();
            for &idx in cycle_indices {
                if !seen.insert(idx) {
                    return Err(LiftPrimitiveViolation::DuplicateCycleIndex { index: idx });
                }
            }
        }
        LiftPrimitive::EdgeSplit { edge: (u, v) } => {
            if u == v {
                return Err(LiftPrimitiveViolation::SelfLoopEdge { node: *u });
            }
        }
        LiftPrimitive::CycleExpansion { cycle_indices } => {
            if cycle_indices.len() < 3 {
                return Err(LiftPrimitiveViolation::CycleTooShort {
                    got: cycle_indices.len(),
                });
            }
            let mut seen = std::collections::HashSet::new();
            for &idx in cycle_indices {
                if !seen.insert(idx) {
                    return Err(LiftPrimitiveViolation::DuplicateCycleIndex { index: idx });
                }
            }
        }
        LiftPrimitive::DimensionAddition { face_indices } => {
            // DimensionAddition: face indices must be non-empty and unique
            let mut seen = std::collections::HashSet::new();
            for &idx in face_indices {
                if !seen.insert(idx) {
                    return Err(LiftPrimitiveViolation::DuplicateCycleIndex { index: idx });
                }
            }
        }
    }
    Ok(())
}
