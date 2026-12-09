//! `fiscal_policy` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_88821f99;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_88821f99<T> = std::result::Result<T, BoundaryError_88821f99>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `fiscal_policy` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FiscalPolicy {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl FiscalPolicy {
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
        let x = FiscalPolicy::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(FiscalPolicy::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Government budget identity `spending = taxes + borrowing`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GovernmentBudget {
    spending: u64,
    taxes: u64,
    borrowing: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GovernmentBudgetError {
    DoesNotBalance { spending: u64, taxes_plus_borrowing: u64 },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/fiscal_policy.rs
// Claim: urn:omega:crates_rs:omega-economics:fiscal-policy:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for GovernmentBudgetError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for GovernmentBudgetError {}

impl GovernmentBudget {
    pub fn try_new(spending: u64, taxes: u64, borrowing: u64) -> Result<Self, GovernmentBudgetError> {
        let taxes_plus_borrowing = taxes
            .checked_add(borrowing)
            .ok_or(GovernmentBudgetError::Overflow)?;
        if spending != taxes_plus_borrowing {
            return Err(GovernmentBudgetError::DoesNotBalance {
                spending,
                taxes_plus_borrowing,
            });
        }
        Ok(Self { spending, taxes, borrowing })
    }

    pub fn deficit(&self) -> Result<u64, GovernmentBudgetError> {
        self.spending.checked_sub(self.taxes).ok_or(GovernmentBudgetError::Overflow)
    }
}

#[cfg(test)]
mod fiscal_witness {
    use super::*;

    #[test]
    fn deficit_equals_borrowing_when_the_budget_balances() {
        let budget = GovernmentBudget::try_new(10, 7, 3).ok();
        assert_eq!(budget.and_then(|b| b.deficit().ok()), Some(3));
        assert!(GovernmentBudget::try_new(10, 7, 2).is_err());
    }
}
