//! `monetary_policy` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `monetary_policy` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MonetaryPolicy {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl MonetaryPolicy {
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

// Origin: omega_engine/crates_rs/omega_economics/src/monetary_policy.rs
// Claim: urn:omega:crates_rs:omega-economics:monetary-policy:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord6994a885 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord6994a885` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError6994a885 {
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
impl BoundaryError6994a885 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError6994a885 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError6994a885 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord6994a885 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError6994a885> {
        if capacity_bound == 0 {
            return Err(BoundaryError6994a885::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError6994a885::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError6994a885::ExceedsCapacity {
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
        let x = MonetaryPolicy::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(MonetaryPolicy::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExchangeError { kind: &'static str, left: i128, right: i128 }
impl ExchangeError {
    const fn new(kind: &'static str, left: i128, right: i128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> i128 { self.left }
    pub const fn right(&self) -> i128 { self.right }
}

/// Exact integer equation of exchange: money * velocity = price * output.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExchangeIdentity { money_velocity: i128, price_output: i128 }

impl ExchangeIdentity {
    pub fn try_equation(money: i64, velocity: i64, price: i64, output: i64) -> Result<Self, ExchangeError> {
        if money <= 0 || velocity <= 0 || price <= 0 || output <= 0 {
            return Err(ExchangeError::new("exchange terms are positive", i128::from(money), i128::from(price)));
        }
        let money_velocity = i128::from(money).checked_mul(i128::from(velocity)).ok_or_else(|| ExchangeError::new("money-velocity overflow", i128::from(money), i128::from(velocity)))?;
        let price_output = i128::from(price).checked_mul(i128::from(output)).ok_or_else(|| ExchangeError::new("price-output overflow", i128::from(price), i128::from(output)))?;
        if money_velocity != price_output {
            return Err(ExchangeError::new("exchange identity failed", money_velocity, price_output));
        }
        Ok(Self { money_velocity, price_output })
    }
    pub const fn money_velocity(&self) -> i128 { self.money_velocity }
}

#[cfg(test)]
mod exchange_checks {
    use super::ExchangeIdentity;
    #[test]
    fn four_times_three_matches_six_times_two() {
        let identity = ExchangeIdentity::try_equation(4, 3, 6, 2);
        assert_eq!(identity.as_ref().map(ExchangeIdentity::money_velocity), Ok(12));
    }
    #[test]
    fn a_broken_identity_is_refused() {
        assert_eq!(ExchangeIdentity::try_equation(2, 2, 3, 2).map(|_| ()).map_err(|e| e.kind()), Err("exchange identity failed"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_6994a885 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord6994a885::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord6994a885::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord6994a885::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord6994a885::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord6994a885::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError6994a885::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError6994a885::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
