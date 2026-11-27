//! `policy` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `policy` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Policy {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Policy {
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

/// Checked private-field witness. Existing constructors are unchanged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyWeightWitness {
    actions: u64,
    denominator: u64,
    weight_sum: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolicyWeightWitnessError {
    EmptyLabel,
    ZeroActions,
    ZeroDenominator,
    WeightLength { weights: u64, actions: u64 },
    WeightAboveDenominator { weight: u64, denominator: u64 },
    WeightSumMismatch { weight_sum: u64, denominator: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/policy.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:policy:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PolicyWeightWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PolicyWeightWitnessError {}

fn sum_policy_weights(weights: &[u64], denominator: u64) -> Result<u64, PolicyWeightWitnessError> {
    let mut weight_sum = 0u64;
    for &weight in weights {
        if weight > denominator {
            return Err(PolicyWeightWitnessError::WeightAboveDenominator { weight, denominator });
        }
        weight_sum = weight_sum.checked_add(weight).ok_or(PolicyWeightWitnessError::Overflow)?;
    }
    if weight_sum != denominator {
        return Err(PolicyWeightWitnessError::WeightSumMismatch { weight_sum, denominator });
    }
    Ok(weight_sum)
}

impl PolicyWeightWitness {
    pub fn certify(policy: &Policy, weights: &[u64], denominator: u64) -> Result<Self, PolicyWeightWitnessError> {
        if policy.label.trim().is_empty() { return Err(PolicyWeightWitnessError::EmptyLabel); }
        let actions = u64::try_from(policy.degree).map_err(|_| PolicyWeightWitnessError::Overflow)?;
        if actions == 0 { return Err(PolicyWeightWitnessError::ZeroActions); }
        if denominator == 0 { return Err(PolicyWeightWitnessError::ZeroDenominator); }
        let weight_len = u64::try_from(weights.len()).map_err(|_| PolicyWeightWitnessError::Overflow)?;
        if weight_len != actions { return Err(PolicyWeightWitnessError::WeightLength { weights: weight_len, actions }); }
        let weight_sum = sum_policy_weights(weights, denominator)?;
        Ok(Self { actions, denominator, weight_sum })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Policy::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Policy::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let policy = Policy::new(2, "pi");
        assert!(matches!(PolicyWeightWitness::certify(&policy, &[1, 2], 3), Ok(w) if w.weight_sum == 3));
        assert!(matches!(PolicyWeightWitness::certify(&policy, &[1, 1], 3), Err(PolicyWeightWitnessError::WeightSumMismatch { .. })));
    }
}
