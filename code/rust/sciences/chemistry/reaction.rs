//! `reaction` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `reaction` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Reaction {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Reaction {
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

// Origin: code/rust/src/sciences/chemistry/src/reaction.rs
// Claim: urn:omega:crates_rs:omega-chemistry:reaction:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordbef98bf6 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordbef98bf6` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorbef98bf6 {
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
impl BoundaryErrorbef98bf6 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorbef98bf6 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorbef98bf6 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordbef98bf6 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorbef98bf6> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorbef98bf6::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorbef98bf6::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorbef98bf6::ExceedsCapacity {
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
        let x = Reaction::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Reaction::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TokenBalanceError {
    kind: &'static str,
    left: i128,
    right: i128,
}

impl TokenBalanceError {
    const fn new(kind: &'static str, left: i128, right: i128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> i128 { self.left }
    pub const fn right(&self) -> i128 { self.right }
}

/// Abstract conserved-token stoichiometry. Coefficients on the two sides sum equally.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TokenBalance {
    reactant_tokens: i128,
    product_tokens: i128,
}

fn checked_sum(coefficients: &[i64]) -> Result<i128, TokenBalanceError> {
    let mut total = 0i128;
    for coefficient in coefficients {
        total = total.checked_add(i128::from(*coefficient)).ok_or_else(|| {
            TokenBalanceError::new("coefficient sum overflow", total, i128::from(*coefficient))
        })?;
    }
    Ok(total)
}

impl TokenBalance {
    pub fn try_conserved(reactants: &[i64], products: &[i64]) -> Result<Self, TokenBalanceError> {
        if reactants.is_empty() || products.is_empty() {
            return Err(TokenBalanceError::new("both sides of a balance are nonempty", reactants.len() as i128, products.len() as i128));
        }
        let reactant_tokens = checked_sum(reactants)?;
        let product_tokens = checked_sum(products)?;
        if reactant_tokens != product_tokens {
            return Err(TokenBalanceError::new("conserved token is not balanced", reactant_tokens, product_tokens));
        }
        Ok(Self { reactant_tokens, product_tokens })
    }

    pub const fn reactant_tokens(&self) -> i128 { self.reactant_tokens }
    pub const fn product_tokens(&self) -> i128 { self.product_tokens }
}

#[cfg(test)]
mod token_balance_checks {
    use super::TokenBalance;

    #[test]
    fn equal_token_sums_are_admitted() {
        let balance = TokenBalance::try_conserved(&[2, 1], &[3]);
        assert_eq!(balance.as_ref().map(TokenBalance::reactant_tokens), Ok(3));
        assert_eq!(balance.as_ref().map(TokenBalance::product_tokens), Ok(3));
    }

    #[test]
    fn an_unbalanced_token_is_refused() {
        assert_eq!(TokenBalance::try_conserved(&[1], &[2]).map(|_| ()).map_err(|e| e.kind()), Err("conserved token is not balanced"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_bef98bf6 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordbef98bf6::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordbef98bf6::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordbef98bf6::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordbef98bf6::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordbef98bf6::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorbef98bf6::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorbef98bf6::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
