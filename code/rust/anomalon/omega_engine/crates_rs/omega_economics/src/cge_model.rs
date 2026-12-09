//! `cge_model` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `cge_model` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CgeModel {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl CgeModel {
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

// Origin: omega_engine/crates_rs/omega_economics/src/cge_model.rs
// Claim: urn:omega:crates_rs:omega-economics:cge-model:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord49b6e5e6 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord49b6e5e6` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError49b6e5e6 {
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
impl BoundaryError49b6e5e6 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError49b6e5e6 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError49b6e5e6 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord49b6e5e6 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError49b6e5e6> {
        if capacity_bound == 0 {
            return Err(BoundaryError49b6e5e6::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError49b6e5e6::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError49b6e5e6::ExceedsCapacity {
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
        let x = CgeModel::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(CgeModel::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WalrasError { kind: &'static str, left: i128, right: i128 }
impl WalrasError {
    const fn new(kind: &'static str, left: i128, right: i128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> i128 { self.left }
    pub const fn right(&self) -> i128 { self.right }
}

/// Integer excess demands admitted only when their checked sum is zero.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WalrasExcess { markets: u64, excess_sum: i128 }

impl WalrasExcess {
    pub fn try_balanced(excess: &[i64]) -> Result<Self, WalrasError> {
        if excess.is_empty() {
            return Err(WalrasError::new("a market list is nonempty", 0, 0));
        }
        let mut excess_sum = 0i128;
        for value in excess {
            excess_sum = excess_sum.checked_add(i128::from(*value)).ok_or_else(|| WalrasError::new("excess sum overflow", excess_sum, i128::from(*value)))?;
        }
        if excess_sum != 0 {
            return Err(WalrasError::new("Walras sum is not zero", excess_sum, 0));
        }
        let markets = u64::try_from(excess.len()).map_err(|_| WalrasError::new("market count exceeds u64", excess.len() as i128, i128::from(u64::MAX)))?;
        Ok(Self { markets, excess_sum })
    }
    pub const fn markets(&self) -> u64 { self.markets }
    pub const fn excess_sum(&self) -> i128 { self.excess_sum }
}

#[cfg(test)]
mod walras_checks {
    use super::WalrasExcess;
    #[test]
    fn opposing_excesses_sum_to_zero() {
        let excess = WalrasExcess::try_balanced(&[2, -3, 1]);
        assert_eq!(excess.as_ref().map(WalrasExcess::excess_sum), Ok(0));
        assert_eq!(excess.as_ref().map(WalrasExcess::markets), Ok(3));
    }
    #[test]
    fn a_nonzero_sum_is_refused() {
        assert_eq!(WalrasExcess::try_balanced(&[1, 1]).map(|_| ()).map_err(|e| e.kind()), Err("Walras sum is not zero"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_49b6e5e6 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord49b6e5e6::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord49b6e5e6::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord49b6e5e6::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord49b6e5e6::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord49b6e5e6::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError49b6e5e6::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError49b6e5e6::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
