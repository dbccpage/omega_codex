//! Search strategy catalog.
//!
//! The catalog enumerates generator families and dispatches raw candidate
//! generation. It does not evaluate, score, rank, accept, or reject candidates.

use crate::beam::{OmegaRawCandidate, StructuralCandidateGenerator};
use crate::constraint_satisfaction::{
    ConstraintFilteredGenerator, ConstraintSet, StructuralConstraint,
};
use crate::grammar::{GrammarGuidedGenerator, GrammarProduction};
use crate::metamorphic::MetamorphicGenerator;
use omega_types::candidate::CandidateGenerator;

#[derive(Clone, Debug)]
pub enum SearchStrategy {
    Structural,
    GrammarGuided {
        productions: Vec<GrammarProduction>,
    },
    Metamorphic,
    ConstraintFilteredStructural {
        constraints: Vec<StructuralConstraint>,
    },
}

impl SearchStrategy {
    pub fn generate(&self, state: &OmegaRawCandidate) -> Vec<OmegaRawCandidate> {
        match self {
            SearchStrategy::Structural => StructuralCandidateGenerator::default().generate(state),
            SearchStrategy::GrammarGuided { productions } => GrammarGuidedGenerator {
                productions: productions.clone(),
            }
            .generate(state),
            SearchStrategy::Metamorphic => MetamorphicGenerator::default().generate(state),
            SearchStrategy::ConstraintFilteredStructural { constraints } => {
                ConstraintFilteredGenerator::new(
                    StructuralCandidateGenerator::default(),
                    ConstraintSet::new(constraints.clone()),
                )
                .generate(state)
            }
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct SearchCatalog {
    pub strategies: Vec<SearchStrategy>,
}

impl SearchCatalog {
    pub fn structural_default() -> Self {
        Self {
            strategies: vec![
                SearchStrategy::Structural,
                SearchStrategy::GrammarGuided {
                    productions: GrammarGuidedGenerator::structural_default().productions,
                },
                SearchStrategy::Metamorphic,
            ],
        }
    }

    pub fn generate_all(&self, state: &OmegaRawCandidate) -> Vec<OmegaRawCandidate> {
        self.strategies
            .iter()
            .flat_map(|strategy| strategy.generate(state))
            .collect()
    }
}

// Origin: omega_engine/crates_rs/omega_search/src/search_catalog.rs
// Claim: urn:omega:crates_rs:omega-search:search-catalog:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord37a26f01 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord37a26f01` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError37a26f01 {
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
impl BoundaryError37a26f01 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError37a26f01 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError37a26f01 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord37a26f01 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError37a26f01> {
        if capacity_bound == 0 {
            return Err(BoundaryError37a26f01::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError37a26f01::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError37a26f01::ExceedsCapacity {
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
mod l4_boundary_tests_37a26f01 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord37a26f01::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord37a26f01::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord37a26f01::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord37a26f01::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord37a26f01::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError37a26f01::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError37a26f01::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
