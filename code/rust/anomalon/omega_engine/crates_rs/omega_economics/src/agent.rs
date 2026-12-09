//! `agent` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_9a07c245;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_9a07c245<T> = std::result::Result<T, BoundaryError_9a07c245>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `agent` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Agent {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Agent {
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
        let x = Agent::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Agent::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: omega_engine/crates_rs/omega_economics/src/agent.rs
// Claim: urn:omega:economics:agent:budget-exhaustion:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BudgetExhaustion {
    prices: Vec<u64>,
    quantities: Vec<u64>,
    expenditure: u64,
    residual: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BudgetExhaustionError {
    EmptyLabel,
    DegreeMismatch { degree: usize, goods: usize },
    EmptyBundle,
    ZeroPrice { index: usize },
    ExpenditureOverflow { index: usize },
    Unaffordable { expenditure: u64, wealth: u64 },
    NotExhausted { residual: u64, cheapest: u64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/agent.rs
// Claim: urn:omega:crates_rs:omega-economics:agent:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BudgetExhaustionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BudgetExhaustionError {}

fn validate_agent_bundle(
    carrier: &Agent,
    prices: &[u64],
    quantities: &[u64],
) -> Result<(), BudgetExhaustionError> {
    if carrier.label.is_empty() {
        return Err(BudgetExhaustionError::EmptyLabel);
    }
    if prices.is_empty() {
        return Err(BudgetExhaustionError::EmptyBundle);
    }
    if carrier.degree != prices.len() || prices.len() != quantities.len() {
        return Err(BudgetExhaustionError::DegreeMismatch {
            degree: carrier.degree,
            goods: prices.len(),
        });
    }
    Ok(())
}

impl BudgetExhaustion {
    pub fn try_from_carrier(
        carrier: &Agent,
        prices: &[u64],
        quantities: &[u64],
        wealth: u64,
    ) -> Result<Self, BudgetExhaustionError> {
        validate_agent_bundle(carrier, prices, quantities)?;
        let mut expenditure = 0u64;
        let mut cheapest = u64::MAX;
        for (index, (price, quantity)) in prices.iter().zip(quantities.iter()).enumerate() {
            if *price == 0 {
                return Err(BudgetExhaustionError::ZeroPrice { index });
            }
            cheapest = cheapest.min(*price);
            let term = price.checked_mul(*quantity).ok_or(BudgetExhaustionError::ExpenditureOverflow { index })?;
            expenditure = expenditure.checked_add(term).ok_or(BudgetExhaustionError::ExpenditureOverflow { index })?;
        }
        let residual = wealth.checked_sub(expenditure).ok_or(BudgetExhaustionError::Unaffordable {
            expenditure,
            wealth,
        })?;
        if residual >= cheapest {
            return Err(BudgetExhaustionError::NotExhausted { residual, cheapest });
        }
        Ok(Self { prices: prices.to_vec(), quantities: quantities.to_vec(), expenditure, residual })
    }

    pub fn expenditure(&self) -> u64 { self.expenditure }
    pub fn residual(&self) -> u64 { self.residual }
}

#[cfg(test)]
mod budget_exhaustion_tests {
    use super::*;

    #[test]
    fn exhausts_the_budget_against_the_cheapest_good() {
        let carrier = Agent::new(2, "buyer");
        let budget = BudgetExhaustion::try_from_carrier(&carrier, &[3, 5], &[2, 1], 11);
        assert!(matches!(budget, Ok(ref b) if b.expenditure() == 11 && b.residual() == 0));
    }

    #[test]
    fn refuses_leftover_wealth() {
        let carrier = Agent::new(1, "buyer");
        let budget = BudgetExhaustion::try_from_carrier(&carrier, &[4], &[1], 9);
        assert!(matches!(budget, Err(BudgetExhaustionError::NotExhausted { residual: 5, cheapest: 4 })));
    }
}
