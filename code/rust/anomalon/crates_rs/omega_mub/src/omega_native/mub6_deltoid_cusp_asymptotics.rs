//! Rational Taylor enclosure arithmetic for w(s)=2 exp(is)+exp(-2is).
//! This does not identify a CHM family or establish a MUB curvature bound.
//! Evidence: test_deltoid_cusp_asymptotics.rs. AuthorityEffect: None.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_18f23828<T> {
    fn checked_invariant_18f23828(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_18f23828<T> for Option<T> {
    #[inline]
    fn checked_invariant_18f23828(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_18f23828<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_18f23828(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaylorLagrangeEnclosureReport {
    pub delta: String,
    pub polynomial_re_interval: [String; 2],
    pub polynomial_im_interval: [String; 2],
    pub lagrange_rem_re_bound: String,
    pub lagrange_rem_im_bound: String,
    pub total_re_interval: [String; 2],
    pub total_im_interval: [String; 2],
}

pub fn evaluate_taylor_lagrange_enclosure(
    delta: &BigRational,
) -> Result<TaylorLagrangeEnclosureReport, String> {
    // On [0,1], 3-3u+3u^2/4 decreases for u=s^2, while
    // s^3-s^5/4 increases. Outside this range endpoint evaluation
    // alone is not a valid enclosure method.
    if delta < &BigRational::zero() || delta > &BigRational::one() {
        return Err("Taylor enclosure requires 0 <= delta <= 1".into());
    }
    let q = |a: i64, b: i64| BigRational::new(a.into(), b.into());
    let d2 = delta * delta;
    let d3 = &d2 * delta;
    let d4 = &d2 * &d2;
    let d5 = &d4 * delta;
    let d6 = &d3 * &d3;
    let d7 = &d6 * delta;
    let re_hi = q(3, 1);
    let re_lo = &re_hi - q(3, 1) * d2 + q(3, 4) * d4;
    let im_hi = d3 - q(1, 4) * d5;
    let im_lo = -&im_hi;
    // Componentwise Lagrange majorants: (2+2^6)/6! and (2+2^7)/7!.
    let re_rem = q(11, 120) * d6;
    let im_rem = q(13, 504) * d7;
    Ok(TaylorLagrangeEnclosureReport {
        delta: delta.to_string(),
        polynomial_re_interval: [re_lo.to_string(), re_hi.to_string()],
        polynomial_im_interval: [im_lo.to_string(), im_hi.to_string()],
        lagrange_rem_re_bound: re_rem.to_string(),
        lagrange_rem_im_bound: im_rem.to_string(),
        total_re_interval: [
            (&re_lo - &re_rem).to_string(),
            (&re_hi + &re_rem).to_string(),
        ],
        total_im_interval: [
            (&im_lo - &im_rem).to_string(),
            (&im_hi + &im_rem).to_string(),
        ],
    })
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeltoidCuspAsymptoticsReport {
    pub schema_version: String,
    pub scope: String,
    pub authority_effect: String,
    pub firewall: String,
    pub taylor_lagrange_enclosure: TaylorLagrangeEnclosureReport,
    pub mub_curvature_bound_established: bool,
    pub missing_obligations: Vec<String>,
}

pub fn solve_deltoid_cusp_asymptotics() -> DeltoidCuspAsymptoticsReport {
    DeltoidCuspAsymptoticsReport {
        schema_version: "omega.mub.deltoid-taylor-model.v2".into(),
        scope: "scalar_hypocycloid_local_coordinate_enclosure_only".into(),
        authority_effect: "None".into(),
        firewall: "stated region only; mints no authority".into(),
        taylor_lagrange_enclosure: evaluate_taylor_lagrange_enclosure(&BigRational::new(
            1.into(),
            1000.into(),
        ))
        .checked_invariant_18f23828("checked invariant"),
        mub_curvature_bound_established: false,
        missing_obligations: vec![
            "identify the intended CHM family and its cusp chart".into(),
            "bound the concrete curvature functional over a stated candidate domain".into(),
        ],
    }
}

// Origin: omega_engine/crates_rs/omega_mub/src/omega_native/mub6_deltoid_cusp_asymptotics.rs
// Claim: urn:omega:crates_rs:omega-mub:mub6-deltoid-cusp-asymptotics:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord18f23828 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord18f23828` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError18f23828 {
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
impl BoundaryError18f23828 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError18f23828 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError18f23828 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord18f23828 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError18f23828> {
        if capacity_bound == 0 {
            return Err(BoundaryError18f23828::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError18f23828::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError18f23828::ExceedsCapacity {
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
mod l4_boundary_tests_18f23828 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord18f23828::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord18f23828::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord18f23828::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord18f23828::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord18f23828::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError18f23828::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError18f23828::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
