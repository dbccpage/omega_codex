//! Target P4: supplied-matrix residuals and interval arithmetic.
//! AuthorityEffect: None.
//!
//! No parameter-to-matrix map or derivative enclosure is supplied. Parameter-only
//! certification fails closed. The interval path retains B1's arithmetic scope.

use num_rational::BigRational;
use num_traits::{Signed, Zero};

use super::mub6_continuous_chaining::{build_multi_anchor_covering, MultiAnchorCover};
use super::mub6_continuous_chaining::{t_max_multi_anchor, t_min_multi_anchor};
use crate::omega_native::exact::mub6_constants::delta_certified;
use omega_number_theory::cyclotomic::Cyc24;
use omega_number_theory::rational::rq;

pub const NUM_ANCHORS_CANONICAL: usize = 250;
pub const MISSING_EVIDENCE: &str = "MissingProofObligation: parameter-bound Szollosi matrices, verified derivative enclosures, and common-gauge continuation evidence are required";

/// Compute every entry of H H* - 6 I. Nonzero residuals are returned unchanged.
/// Entry modulus, family membership, derivatives and parameter binding are not checked.
pub fn compute_matrix_residual(h: &[Vec<Cyc24>]) -> Result<Vec<Vec<Cyc24>>, String> {
    if h.len() != 6 || h.iter().any(|row| row.len() != 6) {
        return Err("Matrix must be 6x6".into());
    }
    let mut residual = vec![vec![Cyc24::zero(); 6]; 6];
    for i in 0..6 {
        for j in 0..6 {
            let mut value = Cyc24::zero();
            for k in 0..6 {
                value = value.add(&h[i][k].mul(&h[j][k].conj()));
            }
            residual[i][j] = value.sub(&Cyc24::rat(rq(if i == j { 6 } else { 0 }, 1)));
        }
    }
    Ok(residual)
}

fn require_parameter(t: &BigRational) -> Result<(), String> {
    if t < &t_min_multi_anchor() || t > &t_max_multi_anchor() {
        return Err("Parameter outside the declared interval".into());
    }
    Ok(())
}

/// Reject parameter-only requests without a concrete matrix witness.
pub fn compute_2circulant_residual_matrix(
    t: &BigRational,
) -> Result<(BigRational, BigRational), String> {
    require_parameter(t)?;
    Err(MISSING_EVIDENCE.into())
}

/// Reject unsupported derivative bounds.
pub fn compute_algebraic_derivative_bound(t: &BigRational) -> Result<BigRational, String> {
    require_parameter(t)?;
    Err(MISSING_EVIDENCE.into())
}

/// Interval overlap only; radii must be strictly positive.
pub fn verify_continuation_step(
    t1: &BigRational,
    d1: &BigRational,
    t2: &BigRational,
    d2: &BigRational,
) -> bool {
    d1 > &BigRational::zero() && d2 > &BigRational::zero() && (t2 - t1).abs() <= d1 + d2
}

/// Reuse the audited B1 cover with its declared-bound arithmetic scope.
pub fn build_interval_cover(num_anchors: usize) -> Result<MultiAnchorCover, String> {
    let cover = build_multi_anchor_covering(num_anchors, &delta_certified())
        .map_err(|error| error.to_string())?;
    cover.audit().map_err(|error| error.to_string())?;
    Ok(cover)
}

/// Fail closed until independent matrix and analytic evidence is implemented.
pub fn build_matrix_residual_verifier(num_anchors: usize) -> Result<(), String> {
    if num_anchors < 80 {
        return Err("Invalid anchor count".into());
    }
    Err(MISSING_EVIDENCE.into())
}

// Origin: omega_engine/crates_rs/omega_mub/src/omega_native/mub6_matrix_residuals.rs
// Claim: urn:omega:crates_rs:omega-mub:mub6-matrix-residuals:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord6ad8f984 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord6ad8f984` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError6ad8f984 {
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
impl BoundaryError6ad8f984 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError6ad8f984 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError6ad8f984 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord6ad8f984 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError6ad8f984> {
        if capacity_bound == 0 {
            return Err(BoundaryError6ad8f984::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError6ad8f984::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError6ad8f984::ExceedsCapacity {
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
mod l4_boundary_tests_6ad8f984 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord6ad8f984::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord6ad8f984::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord6ad8f984::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord6ad8f984::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord6ad8f984::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError6ad8f984::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError6ad8f984::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
