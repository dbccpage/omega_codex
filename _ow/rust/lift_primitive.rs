//! # Lift Primitives
//!
//! The minimal lift basis ℒ_min = ⟨EdgeSplit, CycleHub⟩ for the autopoietic
//! causal engine. Each primitive has a distinct structural role:
//!
//! - **CycleHub** (resolving): changes β₁, kills cycle obstruction class
//! - **EdgeSplit** (refinement): preserves β₁, subdivides carrier
//!
//! Lift primitives are **pure structural mutations** on `FinitePosetGraph + Section`.
//! They do NOT compute Φ. Φ is a read-only invariant computed by stateless
//! analysis components over the resulting state.
//!
//! Contract enforcement is stateless: compare `phi(before)` vs `phi(after)`
//! using `enforce_lift_contract`. This is called by tests and pipeline
//! orchestration — NOT by the lift itself.
//!
//! Ref: Paper 005 / v013 §18.6

use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use serde::{Deserialize, Serialize};

/// The two primitive generators of the minimal lift class ℒ_min.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LiftPrimitive {
    /// Resolving: adds hub vertex to cycle, changes β₁.
    /// Pure structural mutation — does NOT compute Φ.
    CycleHub { cycle_indices: Vec<usize> },

    /// Refinement: subdivides edge, preserves β₁.
    /// Pure structural mutation — does NOT compute Φ.
    EdgeSplit { edge: (usize, usize) },

    /// Resolving: adds per-node expansion (legacy meta_01 behavior).
    /// Pure structural mutation — does NOT compute Φ.
    CycleExpansion { cycle_indices: Vec<usize> },

    /// Resolving: Adds a higher-dimensional simplex (e.g. 2-simplex face) to kill a homological obstruction class.
    /// Pure structural mutation — does NOT compute Φ.
    DimensionAddition { face_indices: Vec<usize> },
}

impl LiftPrimitive {
    /// True if this primitive is resolving (must produce Φ↓).
    pub fn is_resolving(&self) -> bool {
        matches!(
            self,
            LiftPrimitive::CycleHub { .. } | LiftPrimitive::DimensionAddition { .. }
        )
    }

    /// True if this primitive is refinement-only (preserves β₁).
    pub fn is_refinement(&self) -> bool {
        matches!(
            self,
            LiftPrimitive::EdgeSplit { .. } | LiftPrimitive::CycleExpansion { .. }
        )
    }

    /// Human-readable name for trace/logging.
    pub fn kind_name(&self) -> &'static str {
        match self {
            LiftPrimitive::CycleHub { .. } => "CycleHub",
            LiftPrimitive::EdgeSplit { .. } => "EdgeSplit",
            LiftPrimitive::CycleExpansion { .. } => "CycleExpansion",
            LiftPrimitive::DimensionAddition { .. } => "DimensionAddition",
        }
    }
}

impl Sealed for LiftPrimitive {}
impl BaseType for LiftPrimitive {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

/// Result of applying a lift primitive to a carrier.
/// Pure structural record — no Φ inside.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LiftResult {
    /// Which primitive was applied.
    pub primitive: LiftPrimitive,
    /// Number of vertices added.
    pub added_nodes: usize,
    /// Number of edges added.
    pub added_edges: usize,
    /// Number of edges removed.
    pub removed_edges: usize,
    /// Names of created nodes.
    pub created_node_names: Vec<String>,
}

impl Sealed for LiftResult {}
impl BaseType for LiftResult {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

// ── Stateless contract enforcement ──────────────────────────────────────────

/// Runtime lift contract violations.
#[derive(Debug, Clone, PartialEq)]
pub enum LiftContractViolation {
    /// CycleHub did not produce strict Φ↓.
    CycleHubDidNotReduce { phi_before: f64, phi_after: f64 },
    /// Refinement lift incorrectly resolved obstruction (Φ reached ≈ 0).
    RefinementResolvedObstruction { phi_after: f64 },
    /// CycleExpansion did not produce strict Φ↓.
    CycleExpansionDidNotReduce { phi_before: f64, phi_after: f64 },
    /// DimensionAddition did not produce strict Φ↓.
    DimensionAdditionDidNotReduce { phi_before: f64, phi_after: f64 },
}

impl std::fmt::Display for LiftContractViolation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::CycleHubDidNotReduce {
                phi_before,
                phi_after,
            } => write!(
                f,
                "CycleHub must strictly decrease Φ: {phi_before} → {phi_after}"
            ),
            Self::RefinementResolvedObstruction { phi_after } => write!(
                f,
                "Refinement lift cannot resolve obstruction: Φ={phi_after}"
            ),
            Self::CycleExpansionDidNotReduce {
                phi_before,
                phi_after,
            } => write!(
                f,
                "CycleExpansion must strictly decrease Φ: {phi_before} → {phi_after}"
            ),
            Self::DimensionAdditionDidNotReduce {
                phi_before,
                phi_after,
            } => write!(
                f,
                "DimensionAddition must strictly decrease Φ: {phi_before} → {phi_after}"
            ),
        }
    }
}

/// Stateless lift contract enforcement.
///
/// This is a pure analysis function. It does NOT own state. It receives
/// `phi_before` and `phi_after` as values computed externally by
/// `phi(&obstruction)` or equivalent, and validates the contract.
///
/// # Contract
/// - **CycleHub** (resolving): `phi_after < phi_before` (strict Φ descent)
/// - **EdgeSplit** (refinement): `phi_after > phi_eps` (cannot resolve cycle obstruction)
///
/// Called by pipeline orchestration or test harnesses after lift + re-solve.
pub fn enforce_lift_contract(
    primitive: &LiftPrimitive,
    phi_before: f64,
    phi_after: f64,
    phi_eps: f64,
) -> Result<(), LiftContractViolation> {
    match primitive {
        LiftPrimitive::CycleHub { .. } => {
            if phi_after >= phi_before {
                return Err(LiftContractViolation::CycleHubDidNotReduce {
                    phi_before,
                    phi_after,
                });
            }
        }
        LiftPrimitive::DimensionAddition { .. } => {
            if phi_after >= phi_before {
                return Err(LiftContractViolation::DimensionAdditionDidNotReduce {
                    phi_before,
                    phi_after,
                });
            }
        }
        LiftPrimitive::EdgeSplit { .. } | LiftPrimitive::CycleExpansion { .. } => {
            if phi_after <= phi_eps {
                return Err(LiftContractViolation::RefinementResolvedObstruction { phi_after });
            }
        }
    }
    Ok(())
}
