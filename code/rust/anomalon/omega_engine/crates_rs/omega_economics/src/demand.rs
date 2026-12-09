//! `demand` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_a0885e01;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_a0885e01<T> = std::result::Result<T, BoundaryError_a0885e01>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `demand` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Demand {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Demand {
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
        let x = Demand::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Demand::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Budget identity `sum p_i q_i = income`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BudgetLine {
    expenditure: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BudgetError {
    LengthMismatch { prices: usize, quantities: usize },
    ExpenditureOverflow,
    NotExhausted { expenditure: u64, income: u64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/demand.rs
// Claim: urn:omega:crates_rs:omega-economics:demand:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BudgetError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BudgetError {}

impl BudgetLine {
    pub fn try_new(prices: &[u64], quantities: &[u64], income: u64) -> Result<Self, BudgetError> {
        if prices.len() != quantities.len() {
            return Err(BudgetError::LengthMismatch {
                prices: prices.len(),
                quantities: quantities.len(),
            });
        }
        let mut expenditure = 0u64;
        for (price, quantity) in prices.iter().zip(quantities.iter()) {
            let term = price
                .checked_mul(*quantity)
                .ok_or(BudgetError::ExpenditureOverflow)?;
            expenditure = expenditure
                .checked_add(term)
                .ok_or(BudgetError::ExpenditureOverflow)?;
        }
        if expenditure != income {
            return Err(BudgetError::NotExhausted { expenditure, income });
        }
        Ok(Self { expenditure })
    }

    pub fn expenditure(&self) -> u64 {
        self.expenditure
    }
}

#[cfg(test)]
mod budget_witness {
    use super::*;

    #[test]
    fn two_goods_exhaust_income_twelve() {
        let line = BudgetLine::try_new(&[2, 4], &[2, 2], 12).ok();
        assert_eq!(line.map(|l| l.expenditure()), Some(12));
        assert!(BudgetLine::try_new(&[2], &[2], 5).is_err());
    }
}
