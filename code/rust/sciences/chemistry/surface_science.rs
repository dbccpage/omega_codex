//! `surface_science` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `surface_science` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SurfaceScience {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl SurfaceScience {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Origin: code/rust/src/sciences/chemistry/src/surface_science.rs
// Claim: urn:omega:crates_rs:omega-chemistry:surface-science:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordfb6357ca {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordfb6357ca` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorfb6357ca {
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
impl BoundaryErrorfb6357ca {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorfb6357ca {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorfb6357ca {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordfb6357ca {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorfb6357ca> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorfb6357ca::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorfb6357ca::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorfb6357ca::ExceedsCapacity {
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
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = SurfaceScience::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(SurfaceScience::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OccupancyError {
    kind: &'static str,
    left: u128,
    right: u128,
}

impl OccupancyError {
    const fn new(kind: &'static str, left: u128, right: u128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> u128 { self.left }
    pub const fn right(&self) -> u128 { self.right }
}

/// Site occupancy as a reduced nonnegative rational occupied/sites.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OccupancyRatio {
    sites: u64,
    occupied: u64,
    numer: u64,
    denom: u64,
}



impl OccupancyRatio {
    pub fn try_new(sites: u64, occupied: u64) -> Result<Self, OccupancyError> {
        if sites == 0 {
            return Err(OccupancyError::new("a surface has at least one site", 0, 0));
        }
        if occupied > sites {
            return Err(OccupancyError::new("occupancy exceeds sites", u128::from(occupied), u128::from(sites)));
        }
        let divisor = engine_number_theory::rational::gcd_u64(occupied, sites);
        let numer = occupied.checked_div(divisor).ok_or_else(|| OccupancyError::new("numerator reduction failed", u128::from(occupied), u128::from(divisor)))?;
        let denom = sites.checked_div(divisor).ok_or_else(|| OccupancyError::new("denominator reduction failed", u128::from(sites), u128::from(divisor)))?;
        if denom == 0 {
            return Err(OccupancyError::new("reduced denominator vanished", u128::from(sites), u128::from(divisor)));
        }
        Ok(Self { sites, occupied, numer, denom })
    }

    pub const fn sites(&self) -> u64 { self.sites }
    pub const fn occupied(&self) -> u64 { self.occupied }
    pub const fn numer(&self) -> u64 { self.numer }
    pub const fn denom(&self) -> u64 { self.denom }
}

#[cfg(test)]
mod occupancy_checks {
    use super::OccupancyRatio;

    #[test]
    fn two_of_four_sites_reduce_to_one_half() {
        let occupancy = OccupancyRatio::try_new(4, 2);
        assert_eq!(occupancy.as_ref().map(OccupancyRatio::numer), Ok(1));
        assert_eq!(occupancy.as_ref().map(OccupancyRatio::denom), Ok(2));
    }

    #[test]
    fn overfilling_is_refused() {
        assert_eq!(OccupancyRatio::try_new(3, 4).map(|_| ()).map_err(|e| e.kind()), Err("occupancy exceeds sites"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_fb6357ca {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordfb6357ca::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordfb6357ca::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordfb6357ca::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordfb6357ca::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordfb6357ca::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorfb6357ca::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorfb6357ca::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}

#[cfg(test)]
mod math_ownership_unsigned_gcd {
    use super::*;

    #[test]
    fn canonical_gcd_preserves_reduction_and_domain_guards() {
        let full = OccupancyRatio::try_new(u64::MAX, u64::MAX).unwrap();
        assert_eq!((full.numer(), full.denom()), (1, 1));
        let empty = OccupancyRatio::try_new(u64::MAX, 0).unwrap();
        assert_eq!((empty.numer(), empty.denom()), (0, 1));
        let error = OccupancyRatio::try_new(0, 1).unwrap_err();
        assert_eq!((error.kind(), error.left(), error.right()), ("a surface has at least one site", 0, 0));
    }
}
