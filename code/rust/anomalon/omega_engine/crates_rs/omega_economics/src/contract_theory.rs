//! `contract_theory` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_8f5e09a9;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_8f5e09a9<T> = std::result::Result<T, BoundaryError_8f5e09a9>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `contract_theory` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ContractTheory {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ContractTheory {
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

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = ContractTheory::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ContractTheory::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TwoEffortContract {
    utility_low: i64,
    utility_high: i64,
    outside: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContractError {
    CostOrder,
    NegativeCost,
    WageOrder,
    Overflow,
    IndividualRationality,
    Incentive,
}

// Origin: omega_engine/crates_rs/omega_economics/src/contract_theory.rs
// Claim: urn:omega:crates_rs:omega-economics:contract-theory:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ContractError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ContractError {}

impl TwoEffortContract {
    /// One agent, two efforts: both utilities clear the outside option and high effort is preferred.
    pub fn try_new(cost_low: i64, cost_high: i64, wage_low: i64, wage_high: i64, outside: i64) -> Result<Self, ContractError> {
        if cost_low < 0 || cost_high < 0 {
            return Err(ContractError::NegativeCost);
        }
        if cost_high <= cost_low {
            return Err(ContractError::CostOrder);
        }
        if wage_high < wage_low {
            return Err(ContractError::WageOrder);
        }
        let utility_low = wage_low.checked_sub(cost_low).ok_or(ContractError::Overflow)?;
        let utility_high = wage_high.checked_sub(cost_high).ok_or(ContractError::Overflow)?;
        if utility_low < outside || utility_high < outside {
            return Err(ContractError::IndividualRationality);
        }
        if utility_high < utility_low {
            return Err(ContractError::Incentive);
        }
        Ok(Self { utility_low, utility_high, outside })
    }

    pub fn utilities(&self) -> (i64, i64) { (self.utility_low, self.utility_high) }
}

#[cfg(test)]
mod contract_checks {
    use super::*;

    #[test]
    fn wage_premium_covers_the_higher_cost() {
        let contract = TwoEffortContract::try_new(1, 3, 5, 9, 0);
        assert!(matches!(contract, Ok(c) if c.utilities() == (4, 6)));
    }

    #[test]
    fn incentive_constraint_refuses_a_thin_premium() {
        assert!(matches!(TwoEffortContract::try_new(1, 3, 5, 6, 0), Err(ContractError::Incentive)));
    }
}
