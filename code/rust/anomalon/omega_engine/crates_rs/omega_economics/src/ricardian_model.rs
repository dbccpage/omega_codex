//! `ricardian_model` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `ricardian_model` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RicardianModel {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl RicardianModel {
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

// Origin: omega_engine/crates_rs/omega_economics/src/ricardian_model.rs
// Claim: urn:omega:crates_rs:omega-economics:ricardian-model:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord429ba54d {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord429ba54d` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError429ba54d {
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
impl BoundaryError429ba54d {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError429ba54d {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError429ba54d {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord429ba54d {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError429ba54d> {
        if capacity_bound == 0 {
            return Err(BoundaryError429ba54d::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError429ba54d::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError429ba54d::ExceedsCapacity {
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
        let x = RicardianModel::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(RicardianModel::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComparativeCostError { kind: &'static str, left: i128, right: i128 }
impl ComparativeCostError {
    const fn new(kind: &'static str, left: i128, right: i128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> i128 { self.left }
    pub const fn right(&self) -> i128 { self.right }
}

/// Comparative advantage by cross products of positive integer labor costs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComparativeCost { home_cross: i128, foreign_cross: i128 }

impl ComparativeCost {
    pub fn try_labor(home_cloth: i64, home_wine: i64, foreign_cloth: i64, foreign_wine: i64) -> Result<Self, ComparativeCostError> {
        if home_cloth <= 0 || home_wine <= 0 || foreign_cloth <= 0 || foreign_wine <= 0 {
            return Err(ComparativeCostError::new("labor costs are positive", i128::from(home_cloth), i128::from(foreign_cloth)));
        }
        let home_cross = i128::from(home_cloth).checked_mul(i128::from(foreign_wine)).ok_or_else(|| ComparativeCostError::new("home cross overflow", i128::from(home_cloth), i128::from(foreign_wine)))?;
        let foreign_cross = i128::from(home_wine).checked_mul(i128::from(foreign_cloth)).ok_or_else(|| ComparativeCostError::new("foreign cross overflow", i128::from(home_wine), i128::from(foreign_cloth)))?;
        Ok(Self { home_cross, foreign_cross })
    }
    pub const fn home_has_cloth_advantage(&self) -> bool { self.home_cross < self.foreign_cross }
    pub const fn home_cross(&self) -> i128 { self.home_cross }
    pub const fn foreign_cross(&self) -> i128 { self.foreign_cross }
}

#[cfg(test)]
mod comparative_cost_checks {
    use super::ComparativeCost;
    #[test]
    fn the_lower_cross_product_is_the_cloth_advantage() {
        let cost = ComparativeCost::try_labor(2, 4, 3, 2);
        assert_eq!(cost.as_ref().map(ComparativeCost::home_cross), Ok(4));
        assert_eq!(cost.as_ref().map(ComparativeCost::foreign_cross), Ok(12));
        assert_eq!(cost.as_ref().map(ComparativeCost::home_has_cloth_advantage), Ok(true));
    }
    #[test]
    fn a_nonpositive_labor_cost_is_refused() {
        assert_eq!(ComparativeCost::try_labor(0, 1, 1, 1).map(|_| ()).map_err(|e| e.kind()), Err("labor costs are positive"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_429ba54d {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord429ba54d::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord429ba54d::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord429ba54d::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord429ba54d::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord429ba54d::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError429ba54d::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError429ba54d::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
