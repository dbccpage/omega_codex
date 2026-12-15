//! # Obstruction Contract
//!
//! Defines the validation witness and violation types for the `Obstruction`
//! base type — the primary state primitive of the Anomalon kernel.
//!
//! ## Contract summary
//!
//! | Invariant              | Violation Code          |
//! |------------------------|-------------------------|
//! | `delta.len() == edges` | `DIMENSION_MISMATCH`    |
//! | All `delta` values finite | `NON_FINITE_DELTA_VALUE` |
//!
//! ## Architectural role
//!
//! `Obstruction` carries:
//! - `topology: Arc<Topology>` — the substrate (read-only, shared)
//! - `delta: Vec<f64>` — the defect vector (Čech coboundary mismatch)
//!
//! `Φ = Σ|δ_i|` is a derived invariant, NOT stored. It is computed by
//! `functionals::phi1::phi1(&obs)` on demand.
//!
//! All operators in the system act on `Obstruction`:
//! ```text
//! Operator::apply(Obstruction) -> Result<Obstruction, OperatorFailure>
//! ```
//!
//! Ref: .docs/architecture/obstruction.md

use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;
use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::types::obstruction::Obstruction;

pub const PROPERTY_OBSTRUCTION_VALIDITY: &str = "obstruction_validity";

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ObstructionWitness;

impl ValidationWitness for ObstructionWitness {
    fn property(&self) -> &'static str {
        PROPERTY_OBSTRUCTION_VALIDITY
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum ObstructionViolation {
    /// `delta.len()` does not match the topology's edge count.
    DimensionMismatch { expected: usize, got: usize },
    /// One or more entries in `delta` are NaN or infinite.
    NonFiniteDeltaValue,
}

impl ObstructionViolation {
    pub fn all_codes() -> &'static [&'static str] {
        &[
            "DIMENSION_MISMATCH",
            "NON_FINITE_DELTA_VALUE",
        ]
    }
}

impl ValidationViolation for ObstructionViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::DimensionMismatch { .. } => "DIMENSION_MISMATCH",
            Self::NonFiniteDeltaValue => "NON_FINITE_DELTA_VALUE",
        }
    }
}

/// Validate an `Obstruction` against its contract.
///
/// Returns `Ok(())` if the obstruction satisfies all invariants,
/// or `Err(violation)` on the first breach found.
pub fn validate_obstruction(obs: &Obstruction) -> Result<(), ObstructionViolation> {
    // Check finite values
    if obs.delta().iter().any(|v| !v.is_finite()) {
        return Err(ObstructionViolation::NonFiniteDeltaValue);
    }

    // Dimension consistency is checked against topology edge count.
    // Topology::Independent stores edge_count directly.
    // Topology::Graph derives it from the FinitePosetGraph.
    let expected_edges = match obs.topology() {
        crate::obstruction_engine::types::Topology::Independent { edge_count } => *edge_count,
        crate::obstruction_engine::types::Topology::Graph(g) => g.num_edges(),
    };
    if obs.delta().len() != expected_edges {
        return Err(ObstructionViolation::DimensionMismatch {
            expected: expected_edges,
            got: obs.delta().len(),
        });
    }

    Ok(())
}
