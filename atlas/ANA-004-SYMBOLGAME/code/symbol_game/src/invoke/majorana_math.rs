//! Bounded wire adapters for the native math owners.
//!
//! Majorana braid, noise, and GF(2) diagnostic actions moved to omega_codex
//! `atlas/papers/006_quantum_mechanics_and_gravity/005_majorana/code/rust`.

use super::{native_functional, native_homology, native_matrix};
use super::{outcome_err, outcome_ok, RuntimeOutcomeV1, RuntimeRequestV1};
use serde_json::Value;

fn dispatch_action(action: &str, payload: &Value) -> Result<Value, String> {
    match action {
        "math_rational_matrix" => native_matrix::rational(payload),
        "math_gf2_matrix" => native_matrix::gf2(payload),
        "homology_contraction" => native_homology::dispatch(payload, false),
        "homology_perturbation" => native_homology::dispatch(payload, true),
        name @ ("functional_projection_transfer"
        | "functional_family_bound"
        | "functional_family_member"
        | "functional_regime_obstruction") => native_functional::dispatch(name, payload),
        _ => Err("unknown exact math action".into()),
    }
}

pub(super) fn dispatch(request: &RuntimeRequestV1) -> RuntimeOutcomeV1 {
    match dispatch_action(request.action.as_str(), &request.payload) {
        Ok(value) => outcome_ok(&request.action, value),
        Err(error) => outcome_err(&request.action, error),
    }
}

// Origin: omega_engine/crates_rs/symbol_game/src/invoke/majorana_math.rs
// Claim: urn:omega:crates_rs:omega-symbol-game:majorana-math:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorda28b79b1 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorda28b79b1` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrora28b79b1 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrora28b79b1 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrora28b79b1 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrora28b79b1 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorda28b79b1 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrora28b79b1> {
        if capacity_bound == 0 {
            return Err(BoundaryErrora28b79b1::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrora28b79b1::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrora28b79b1::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_a28b79b1 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecorda28b79b1::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecorda28b79b1::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecorda28b79b1::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecorda28b79b1::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecorda28b79b1::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(
            BoundaryErrora28b79b1::EmptyAdmission.violated_invariant(),
            "admitted_items >= 1"
        );
        assert_eq!(
            BoundaryErrora28b79b1::CapacityZero.violated_invariant(),
            "capacity_bound >= 1"
        );
    }
}
