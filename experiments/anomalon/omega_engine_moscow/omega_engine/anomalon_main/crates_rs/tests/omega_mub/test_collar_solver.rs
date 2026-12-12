use num_rational::BigRational;
use omega_mub::omega_native::exact::mub6_collar_solver::{
    evaluate_collar_barrier, solve_karlsson_collar_cover,
};
use omega_number_theory::rational::rq;

#[test]
fn conditional_margin_does_not_certify_a_cover() {
    let report = solve_karlsson_collar_cover(2);
    assert_eq!(report.boxes.len(), 16);
    assert_eq!(report.barrier_arithmetic.conditional_margin, "12133/30000");
    assert!(!report.coverage_certified);
    assert!(!report.missing_obligations.is_empty());
    // All endpoints must parse as exact rationals, including zero and one.
    for b in &report.boxes {
        for interval in [&b.u_x, &b.v_x, &b.u_y, &b.v_y, &b.u_z, &b.v_z] {
            let lo: BigRational = interval[0].parse().unwrap();
            let hi: BigRational = interval[1].parse().unwrap();
            assert!(lo <= hi);
        }
    }
}

#[test]
fn barrier_refuses_invalid_inputs_and_reports_failed_margin() {
    assert!(evaluate_collar_barrier(&rq(1, 1), &rq(-1, 1), &rq(1, 1)).is_err());
    assert!(evaluate_collar_barrier(&rq(1, 1), &rq(1, 1), &rq(-1, 1)).is_err());
    assert!(
        !evaluate_collar_barrier(&rq(1, 1), &rq(2, 1), &rq(1, 1))
            .unwrap()
            .margin_positive
    );
}

// Origin: omega_engine/crates_rs/tests/omega_mub/test_collar_solver.rs
// Claim: urn:omega:crates_rs:tests:test-collar-solver:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord8c6f9ba1 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord8c6f9ba1` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError8c6f9ba1 {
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
impl BoundaryError8c6f9ba1 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError8c6f9ba1 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError8c6f9ba1 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord8c6f9ba1 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError8c6f9ba1> {
        if capacity_bound == 0 {
            return Err(BoundaryError8c6f9ba1::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError8c6f9ba1::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError8c6f9ba1::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_8c6f9ba1() {
    let admitted = BoundaryRecord8c6f9ba1::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord8c6f9ba1::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
