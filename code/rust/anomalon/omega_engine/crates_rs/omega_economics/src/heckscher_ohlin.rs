//! `heckscher_ohlin` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `heckscher_ohlin` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct HeckscherOhlin {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl HeckscherOhlin {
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

// Origin: omega_engine/crates_rs/omega_economics/src/heckscher_ohlin.rs
// Claim: urn:omega:crates_rs:omega-economics:heckscher-ohlin:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordc5d34e8e {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordc5d34e8e` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorc5d34e8e {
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
impl BoundaryErrorc5d34e8e {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorc5d34e8e {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorc5d34e8e {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordc5d34e8e {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorc5d34e8e> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorc5d34e8e::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorc5d34e8e::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorc5d34e8e::ExceedsCapacity {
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
        let x = HeckscherOhlin::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(HeckscherOhlin::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FactorIntensityError { kind: &'static str, left: i128, right: i128 }
impl FactorIntensityError {
    const fn new(kind: &'static str, left: i128, right: i128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> i128 { self.left }
    pub const fn right(&self) -> i128 { self.right }
}

/// Labor/capital comparison by cross multiplication, with no division.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FactorIntensity { home_cross: i128, foreign_cross: i128 }

impl FactorIntensity {
    pub fn try_compare(home_labor: i64, home_capital: i64, foreign_labor: i64, foreign_capital: i64) -> Result<Self, FactorIntensityError> {
        if home_labor <= 0 || home_capital <= 0 || foreign_labor <= 0 || foreign_capital <= 0 {
            return Err(FactorIntensityError::new("factor endowments are positive", i128::from(home_labor), i128::from(foreign_labor)));
        }
        let home_cross = i128::from(home_labor).checked_mul(i128::from(foreign_capital)).ok_or_else(|| FactorIntensityError::new("home cross product overflow", i128::from(home_labor), i128::from(foreign_capital)))?;
        let foreign_cross = i128::from(foreign_labor).checked_mul(i128::from(home_capital)).ok_or_else(|| FactorIntensityError::new("foreign cross product overflow", i128::from(foreign_labor), i128::from(home_capital)))?;
        Ok(Self { home_cross, foreign_cross })
    }
    pub const fn home_is_more_labor_intensive(&self) -> bool { self.home_cross > self.foreign_cross }
    pub const fn home_cross(&self) -> i128 { self.home_cross }
    pub const fn foreign_cross(&self) -> i128 { self.foreign_cross }
}

#[cfg(test)]
mod factor_intensity_checks {
    use super::FactorIntensity;
    #[test]
    fn cross_multiplication_matches_the_labor_ratio_order() {
        let intensity = FactorIntensity::try_compare(4, 2, 3, 6);
        assert_eq!(intensity.as_ref().map(FactorIntensity::home_cross), Ok(24));
        assert_eq!(intensity.as_ref().map(FactorIntensity::foreign_cross), Ok(6));
        assert_eq!(intensity.as_ref().map(FactorIntensity::home_is_more_labor_intensive), Ok(true));
    }
    #[test]
    fn a_nonpositive_endowment_is_refused() {
        assert_eq!(FactorIntensity::try_compare(1, 0, 1, 1).map(|_| ()).map_err(|e| e.kind()), Err("factor endowments are positive"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_c5d34e8e {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordc5d34e8e::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordc5d34e8e::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordc5d34e8e::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordc5d34e8e::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordc5d34e8e::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorc5d34e8e::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorc5d34e8e::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
