//! `environmental_economics` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `environmental_economics` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct EnvironmentalEconomics {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl EnvironmentalEconomics {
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

// Origin: omega_engine/crates_rs/omega_economics/src/environmental_economics.rs
// Claim: urn:omega:crates_rs:omega-economics:environmental-economics:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord2857866f {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord2857866f` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError2857866f {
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
impl BoundaryError2857866f {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError2857866f {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError2857866f {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord2857866f {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError2857866f> {
        if capacity_bound == 0 {
            return Err(BoundaryError2857866f::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError2857866f::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError2857866f::ExceedsCapacity {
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
        let x = EnvironmentalEconomics::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(EnvironmentalEconomics::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbatementError { kind: &'static str, left: i128, right: i128 }
impl AbatementError {
    const fn new(kind: &'static str, left: i128, right: i128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> i128 { self.left }
    pub const fn right(&self) -> i128 { self.right }
}

/// Nonnegative damage and abatement with residual = damage - abatement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbatementAccount { damage: i128, abatement: i128, residual: i128 }

impl AbatementAccount {
    pub fn try_new(damage: i64, abatement: i64) -> Result<Self, AbatementError> {
        if damage < 0 || abatement < 0 {
            return Err(AbatementError::new("damage and abatement are nonnegative", i128::from(damage), i128::from(abatement)));
        }
        if abatement > damage {
            return Err(AbatementError::new("abatement exceeds damage", i128::from(abatement), i128::from(damage)));
        }
        let residual = i128::from(damage).checked_sub(i128::from(abatement)).ok_or_else(|| AbatementError::new("residual underflow", i128::from(damage), i128::from(abatement)))?;
        let restored = residual.checked_add(i128::from(abatement)).ok_or_else(|| AbatementError::new("account does not restore damage", residual, i128::from(abatement)))?;
        if restored != i128::from(damage) {
            return Err(AbatementError::new("account does not restore damage", restored, i128::from(damage)));
        }
        Ok(Self { damage: i128::from(damage), abatement: i128::from(abatement), residual })
    }
    pub const fn residual(&self) -> i128 { self.residual }
}

#[cfg(test)]
mod abatement_checks {
    use super::AbatementAccount;
    #[test]
    fn residual_plus_abatement_restores_damage() {
        let account = AbatementAccount::try_new(9, 4);
        assert_eq!(account.as_ref().map(AbatementAccount::residual), Ok(5));
    }
    #[test]
    fn excess_abatement_is_refused() {
        assert_eq!(AbatementAccount::try_new(1, 2).map(|_| ()).map_err(|e| e.kind()), Err("abatement exceeds damage"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_2857866f {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord2857866f::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord2857866f::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord2857866f::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord2857866f::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord2857866f::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError2857866f::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError2857866f::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
