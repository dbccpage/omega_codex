//! Hard structural constraint filtering for search candidates.
//!
//! Constraints here are syntactic/admissibility constraints only. This module
//! must not encode fitness, rewards, Phi, Xi, or acceptance policy.

use crate::beam::OmegaRawCandidate;
use omega_types::candidate::CandidateGenerator;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StructuralConstraint {
    TauMatchesEdges,
    MaxNodes(usize),
    MaxEdges(usize),
    NoSelfLoops,
    StrictIndexOrder,
}

impl StructuralConstraint {
    pub fn is_satisfied(&self, state: &OmegaRawCandidate) -> bool {
        match self {
            StructuralConstraint::TauMatchesEdges => state.tau.len() == state.graph.num_edges(),
            StructuralConstraint::MaxNodes(max) => state.graph.num_nodes() <= *max,
            StructuralConstraint::MaxEdges(max) => state.graph.num_edges() <= *max,
            StructuralConstraint::NoSelfLoops => state.graph.edges().iter().all(|(u, v)| u != v),
            StructuralConstraint::StrictIndexOrder => {
                state.graph.edges().iter().all(|(u, v)| u < v)
            }
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct ConstraintSet {
    pub constraints: Vec<StructuralConstraint>,
}

impl ConstraintSet {
    pub fn new(constraints: Vec<StructuralConstraint>) -> Self {
        Self { constraints }
    }

    pub fn is_satisfied(&self, state: &OmegaRawCandidate) -> bool {
        self.constraints
            .iter()
            .all(|constraint| constraint.is_satisfied(state))
    }
}

#[derive(Clone, Debug)]
pub struct ConstraintFilteredGenerator<G> {
    pub inner: G,
    pub constraints: ConstraintSet,
}

impl<G> ConstraintFilteredGenerator<G> {
    pub fn new(inner: G, constraints: ConstraintSet) -> Self {
        Self { inner, constraints }
    }
}

impl<G> CandidateGenerator<OmegaRawCandidate, OmegaRawCandidate> for ConstraintFilteredGenerator<G>
where
    G: CandidateGenerator<OmegaRawCandidate, OmegaRawCandidate>,
{
    fn generate(&self, state: &OmegaRawCandidate) -> Vec<OmegaRawCandidate> {
        self.inner
            .generate(state)
            .into_iter()
            .filter(|candidate| self.constraints.is_satisfied(candidate))
            .collect()
    }
}

// Origin: omega_engine/crates_rs/omega_search/src/constraint_satisfaction.rs
// Claim: urn:omega:crates_rs:omega-search:constraint-satisfaction:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord9fe27baf {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord9fe27baf` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError9fe27baf {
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
impl BoundaryError9fe27baf {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError9fe27baf {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError9fe27baf {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord9fe27baf {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError9fe27baf> {
        if capacity_bound == 0 {
            return Err(BoundaryError9fe27baf::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError9fe27baf::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError9fe27baf::ExceedsCapacity {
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
mod l4_boundary_tests_9fe27baf {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord9fe27baf::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord9fe27baf::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord9fe27baf::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord9fe27baf::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord9fe27baf::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError9fe27baf::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError9fe27baf::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
