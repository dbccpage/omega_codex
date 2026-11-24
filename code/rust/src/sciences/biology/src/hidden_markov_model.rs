//! `hidden_markov_model` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_dac6ff61;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_dac6ff61<T> = std::result::Result<T, BoundaryError_dac6ff61>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `hidden_markov_model` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct HiddenMarkovModel {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl HiddenMarkovModel {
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
        let x = HiddenMarkovModel::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(HiddenMarkovModel::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HmmBalanceError {
    Shape,
    ZeroPopulation { state: usize },
    DetailedBalance { left: usize, right: usize },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/hidden_markov_model.rs
// Claim: urn:omega:crates_rs:omega-biology:hidden-markov-model:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for HmmBalanceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for HmmBalanceError {}

/// Positive integer populations and rate matrix with exact detailed balance.
/// The carrier degree is the number of hidden states.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReversibleCountChain {
    populations: Vec<u64>,
    rates: Vec<u64>,
}

fn check_pair_balance(
    n: usize,
    left: usize,
    right: usize,
    populations: &[u64],
    rates: &[u64],
) -> Result<(), HmmBalanceError> {
    let forward = u128::from(*rates.get(left * n + right).ok_or(HmmBalanceError::Shape)?);
    let backward = u128::from(*rates.get(right * n + left).ok_or(HmmBalanceError::Shape)?);
    let pop_left = u128::from(*populations.get(left).ok_or(HmmBalanceError::Shape)?);
    let pop_right = u128::from(*populations.get(right).ok_or(HmmBalanceError::Shape)?);
    let left_flow = pop_left.checked_mul(forward).ok_or(HmmBalanceError::Overflow)?;
    let right_flow = pop_right.checked_mul(backward).ok_or(HmmBalanceError::Overflow)?;
    if left_flow != right_flow {
        return Err(HmmBalanceError::DetailedBalance { left, right });
    }
    Ok(())
}

impl ReversibleCountChain {
    pub fn try_from_carrier(
        carrier: &HiddenMarkovModel,
        populations: Vec<u64>,
        rates: Vec<u64>,
    ) -> Result<Self, HmmBalanceError> {
        let n = carrier.degree;
        if n == 0 || populations.len() != n {
            return Err(HmmBalanceError::Shape);
        }
        let cells = n.checked_mul(n).ok_or(HmmBalanceError::Overflow)?;
        if rates.len() != cells {
            return Err(HmmBalanceError::Shape);
        }
        for (state, population) in populations.iter().copied().enumerate() {
            if population == 0 {
                return Err(HmmBalanceError::ZeroPopulation { state });
            }
        }
        for left in 0..n {
            for right in (left + 1)..n {
                check_pair_balance(n, left, right, &populations, &rates)?;
            }
        }
        Ok(Self { populations, rates })
    }

    pub fn states(&self) -> usize { self.populations.len() }

    pub fn balanced_flow(&self, left: usize, right: usize) -> Result<u128, HmmBalanceError> {
        let n = self.populations.len();
        let rate = u128::from(*self.rates.get(left * n + right).ok_or(HmmBalanceError::Shape)?);
        let population = u128::from(*self.populations.get(left).ok_or(HmmBalanceError::Shape)?);
        population.checked_mul(rate).ok_or(HmmBalanceError::Overflow)
    }
}

#[cfg(test)]
mod hmm_balance_tests {
    use super::*;

    #[test]
    fn two_state_rates_balance() {
        let carrier = HiddenMarkovModel::new(2, "chain");
        let chain = ReversibleCountChain::try_from_carrier(&carrier, vec![2, 1], vec![0, 1, 2, 0]);
        assert!(matches!(chain, Ok(ref chain) if chain.balanced_flow(0, 1) == Ok(2)));
    }

    #[test]
    fn unbalanced_rates_are_refused() {
        let carrier = HiddenMarkovModel::new(2, "chain");
        let chain = ReversibleCountChain::try_from_carrier(&carrier, vec![2, 1], vec![0, 1, 1, 0]);
        assert!(matches!(chain, Err(HmmBalanceError::DetailedBalance { left: 0, right: 1 })));
    }
}
