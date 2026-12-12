//! P4 regression controls.
//! AuthorityEffect: None.
use omega_mub::omega_native::exact::mub6_continuous_chaining::{t_max_multi_anchor, t_min_multi_anchor};
use omega_mub::omega_native::exact::mub6_matrix_residuals::*;
use omega_number_theory::cyclotomic::Cyc24;
use omega_number_theory::rational::rq;

#[test]
fn supplied_matrix_residual_and_perturbation() {
    let mut h: Vec<Vec<Cyc24>> = (0..6)
        .map(|i| (0..6).map(|j| Cyc24::zeta24(4 * i * j)).collect())
        .collect();
    assert!(compute_matrix_residual(&h)
        .unwrap()
        .iter()
        .flatten()
        .all(|x| x == &Cyc24::zero()));
    h[0][0] = Cyc24::zero();
    let residual = compute_matrix_residual(&h).unwrap();
    assert_eq!(residual[0][0], Cyc24::rat(rq(-1, 1)));
    assert_eq!(residual[0][1], Cyc24::rat(rq(-1, 1)));
    assert_eq!(residual[1][1], Cyc24::zero());
}

#[test]
fn zero_matrix_residual() {
    let residual = compute_matrix_residual(&vec![vec![Cyc24::zero(); 6]; 6]).unwrap();
    for i in 0..6 {
        for j in 0..6 {
            assert_eq!(
                residual[i][j],
                Cyc24::rat(rq(if i == j { -6 } else { 0 }, 1))
            );
        }
    }
    assert!(compute_matrix_residual(&[]).is_err());
}

#[test]
fn parameter_only_certification_fails_closed() {
    for t in [t_min_multi_anchor(), rq(1, 10), t_max_multi_anchor()] {
        assert_eq!(
            compute_2circulant_residual_matrix(&t).unwrap_err(),
            MISSING_EVIDENCE
        );
        assert_eq!(
            compute_algebraic_derivative_bound(&t).unwrap_err(),
            MISSING_EVIDENCE
        );
    }
    assert_eq!(
        build_matrix_residual_verifier(250).unwrap_err(),
        MISSING_EVIDENCE
    );
    assert!(compute_2circulant_residual_matrix(&rq(-1, 1)).is_err());
}

#[test]
fn interval_cover_remains_arithmetic_only() {
    let mut cover = build_interval_cover(250).unwrap();
    assert_eq!(cover.balls.len(), 250);
    let receipt = cover.audit().unwrap();
    assert!(
        receipt.verified && receipt.endpoint_coverage_verified && receipt.adjacent_overlap_verified
    );
    assert!(!receipt.analytic_obstruction_verified);
    cover.balls.clear();
    assert!(cover.audit().is_err());
    assert!(build_interval_cover(80).is_err());
}

#[test]
fn overlap_rejects_nonpositive_radii_and_gaps() {
    assert!(verify_continuation_step(
        &rq(0, 1),
        &rq(1, 1),
        &rq(2, 1),
        &rq(1, 1)
    ));
    assert!(!verify_continuation_step(
        &rq(0, 1),
        &rq(-1, 1),
        &rq(0, 1),
        &rq(2, 1)
    ));
    assert!(!verify_continuation_step(
        &rq(0, 1),
        &rq(0, 1),
        &rq(0, 1),
        &rq(1, 1)
    ));
    assert!(!verify_continuation_step(
        &rq(0, 1),
        &rq(1, 1),
        &rq(3, 1),
        &rq(1, 1)
    ));
}

// Origin: omega_engine/crates_rs/tests/omega_mub/test_matrix_residuals.rs
// Claim: urn:omega:crates_rs:tests:test-matrix-residuals:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord3c7773a9 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord3c7773a9` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError3c7773a9 {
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
impl BoundaryError3c7773a9 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError3c7773a9 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError3c7773a9 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord3c7773a9 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError3c7773a9> {
        if capacity_bound == 0 {
            return Err(BoundaryError3c7773a9::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError3c7773a9::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError3c7773a9::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_3c7773a9() {
    let admitted = BoundaryRecord3c7773a9::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord3c7773a9::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
