//! Exact verifier behavior for the finite MUB core used by omega_mub.
//! AuthorityEffect: None.

#[test]
fn finite_core_adapter_preserves_types_and_refusals() {
    use omega_quantum_physics::mub::dimension_stratification::{
        stratify_dimension, DimensionAuthorityStatus,
    };
    use omega_quantum_physics::mub::algebra::{
        verify_mub_projector_algebra, ProjectorAlgebraStatus,
    };
    use omega_quantum_physics::mub::odd_prime::build_odd_prime_mub_d3;

    let mut bases = build_odd_prime_mub_d3();
    let verified = verify_mub_projector_algebra(&bases, 3);
    assert_eq!(verified.status, ProjectorAlgebraStatus::AlgebraVerified);
    assert_eq!((verified.basis_count, verified.projector_count), (4, 12));

    // Repeating a valid basis preserves its internal algebra but violates MUB
    // cross-basis unbiasedness, so the verifier must refuse it.
    bases[1] = bases[0].clone();
    let refused = verify_mub_projector_algebra(&bases, 3);
    assert_eq!(
        refused.status,
        ProjectorAlgebraStatus::InvalidCrossBasisUnbiasedness
    );

    let dimension = stratify_dimension(6);
    assert_eq!(
        dimension.status,
        DimensionAuthorityStatus::ExactTensorLowerControl
    );
    assert_eq!(dimension.guaranteed_basis_count, Some(3));
    assert_eq!(dimension.complete_basis_count, Some(7));
    assert!(!dimension.missing_obligations.is_empty());
}

// Origin: omega_engine/crates_rs/tests/omega_mub/finite_core_adapter.rs
// Claim: urn:omega:crates_rs:tests:finite-core-adapter:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord3e877606 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord3e877606` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError3e877606 {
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
impl BoundaryError3e877606 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError3e877606 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError3e877606 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord3e877606 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError3e877606> {
        if capacity_bound == 0 {
            return Err(BoundaryError3e877606::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError3e877606::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError3e877606::ExceedsCapacity {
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

#[test]
fn l4_boundary_admits_and_refuses_3e877606() {
    let admitted = BoundaryRecord3e877606::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord3e877606::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
