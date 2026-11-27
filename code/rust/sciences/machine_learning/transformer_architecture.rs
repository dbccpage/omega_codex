//! `transformer_architecture` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_9463f1cb;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_9463f1cb<T> = std::result::Result<T, BoundaryError_9463f1cb>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `transformer_architecture` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct TransformerArchitecture {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl TransformerArchitecture {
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
        let x = TransformerArchitecture::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(TransformerArchitecture::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AttentionError {
    Shape,
    ZeroDenominator,
    CausalLeak { row: usize, column: usize },
    RowSum { row: usize, sum: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/transformer_architecture.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:transformer-architecture:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for AttentionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for AttentionError {}

/// Causal integer attention: row `i` sums to the denominator and is zero after `i`.
/// Carrier degree is the sequence length.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CausalAttention {
    length: usize,
    denom: u64,
    weights: Vec<u64>,
}

fn verify_causal_row(
    n: usize,
    row: usize,
    denom: u64,
    weights: &[u64],
) -> Result<(), AttentionError> {
    let mut sum = 0u64;
    for column in 0..n {
        let weight = *weights.get(row * n + column).ok_or(AttentionError::Shape)?;
        if column > row && weight != 0 {
            return Err(AttentionError::CausalLeak { row, column });
        }
        sum = sum.checked_add(weight).ok_or(AttentionError::Overflow)?;
    }
    if sum != denom {
        return Err(AttentionError::RowSum { row, sum });
    }
    Ok(())
}

impl CausalAttention {
    pub fn try_from_carrier(carrier: &TransformerArchitecture, denom: u64, weights: Vec<u64>) -> Result<Self, AttentionError> {
        let n = carrier.degree;
        if n == 0 {
            return Err(AttentionError::Shape);
        }
        if denom == 0 {
            return Err(AttentionError::ZeroDenominator);
        }
        let cells = n.checked_mul(n).ok_or(AttentionError::Overflow)?;
        if weights.len() != cells {
            return Err(AttentionError::Shape);
        }
        for row in 0..n {
            verify_causal_row(n, row, denom, &weights)?;
        }
        Ok(Self { length: n, denom, weights })
    }

    pub fn length(&self) -> usize { self.length }
    pub fn denom(&self) -> u64 { self.denom }
    pub fn weights(&self) -> &[u64] { &self.weights }
}

#[cfg(test)]
mod attention_tests {
    use super::*;

    #[test]
    fn a_length_two_causal_mask_is_row_stochastic() {
        let carrier = TransformerArchitecture::new(2, "causal");
        let attention = CausalAttention::try_from_carrier(&carrier, 2, vec![2, 0, 1, 1]);
        assert!(matches!(attention, Ok(ref attention) if attention.denom() == 2));
    }

    #[test]
    fn a_future_weight_is_refused() {
        let carrier = TransformerArchitecture::new(2, "causal");
        let attention = CausalAttention::try_from_carrier(&carrier, 2, vec![1, 1, 1, 1]);
        assert!(matches!(attention, Err(AttentionError::CausalLeak { row: 0, column: 1 })));
    }
}
