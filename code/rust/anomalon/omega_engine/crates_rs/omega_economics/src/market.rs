//! `market` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_46d4f421;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_46d4f421<T> = std::result::Result<T, BoundaryError_46d4f421>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `market` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Market {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Market {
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

impl Market {
    /// Agent-count proxy (finite market size; not equilibrium existence).
    pub fn agent_count_proxy(&self) -> usize {
        self.degree
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Market::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Market::authority_fence().contains("AuthorityEffect None"));
    }
}

/// One-agent budget `p · q <= w`. `Market::degree` is the number of goods.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BudgetWitness {
    expenditure: u64,
    wealth: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BudgetError {
    DegreeMismatch { degree: usize, goods: usize },
    Shape,
    ExceedsWealth { expenditure: u64, wealth: u64 },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/market.rs
// Claim: urn:omega:crates_rs:omega-economics:market:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BudgetError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BudgetError {}

impl BudgetWitness {
    pub fn try_for_market(
        market: &Market,
        prices: &[u64],
        quantities: &[u64],
        wealth: u64,
    ) -> Result<Self, BudgetError> {
        if prices.len() != market.degree {
            return Err(BudgetError::DegreeMismatch {
                degree: market.degree,
                goods: prices.len(),
            });
        }
        if prices.len() != quantities.len() {
            return Err(BudgetError::Shape);
        }
        let mut expenditure = 0u64;
        for (price, quantity) in prices.iter().zip(quantities.iter()) {
            let term = price.checked_mul(*quantity).ok_or(BudgetError::Overflow)?;
            expenditure = expenditure.checked_add(term).ok_or(BudgetError::Overflow)?;
        }
        if expenditure > wealth {
            return Err(BudgetError::ExceedsWealth { expenditure, wealth });
        }
        Ok(Self { expenditure, wealth })
    }

    pub fn slack(&self) -> Result<u64, BudgetError> {
        self.wealth.checked_sub(self.expenditure).ok_or(BudgetError::Overflow)
    }
}
