//! `reinforcement_learning` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_6dc63b12;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_6dc63b12<T> = std::result::Result<T, BoundaryError_6dc63b12>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `reinforcement_learning` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ReinforcementLearning {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ReinforcementLearning {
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
        let x = ReinforcementLearning::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ReinforcementLearning::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: code/rust/src/sciences/machine_learning/src/reinforcement_learning.rs
// Claim: urn:omega:ml:reinforcement:return-prefix:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReturnPrefix {
    steps: usize,
    total: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReturnPrefixError {
    EmptyLabel,
    EmptyTrajectory,
    DegreeMismatch { degree: usize, rewards: usize },
    Overflow { index: usize },
    PrefixMismatch { index: usize, computed: i64, claimed: i64 },
    TotalMismatch { computed: i64, claimed: i64 },
}

// Origin: code/rust/src/sciences/machine_learning/src/reinforcement_learning.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:reinforcement-learning:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ReturnPrefixError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ReturnPrefixError {}

fn verify_forward_prefix(
    rewards: &[i64],
    claimed_prefix: &[i64],
) -> Result<i64, ReturnPrefixError> {
    let mut forward = 0i64;
    for (index, (&reward, &claimed)) in rewards.iter().zip(claimed_prefix.iter()).enumerate() {
        forward = forward
            .checked_add(reward)
            .ok_or(ReturnPrefixError::Overflow { index })?;
        if forward != claimed {
            return Err(ReturnPrefixError::PrefixMismatch {
                index,
                computed: forward,
                claimed,
            });
        }
    }
    Ok(forward)
}

fn verify_backward_prefix(
    rewards: &[i64],
    claimed_prefix: &[i64],
    forward: i64,
) -> Result<(), ReturnPrefixError> {
    let mut backward = 0i64;
    for index in (0..rewards.len()).rev() {
        let expected = forward
            .checked_sub(backward)
            .ok_or(ReturnPrefixError::Overflow { index })?;
        let claimed = claimed_prefix[index];
        if expected != claimed {
            return Err(ReturnPrefixError::PrefixMismatch {
                index,
                computed: expected,
                claimed,
            });
        }
        backward = backward
            .checked_add(rewards[index])
            .ok_or(ReturnPrefixError::Overflow { index })?;
    }
    Ok(())
}

impl ReturnPrefix {
    pub fn try_from_carrier(
        carrier: &ReinforcementLearning,
        rewards: &[i64],
        claimed_prefix: &[i64],
        claimed_total: i64,
    ) -> Result<Self, ReturnPrefixError> {
        if carrier.label.is_empty() {
            return Err(ReturnPrefixError::EmptyLabel);
        }
        if rewards.is_empty() {
            return Err(ReturnPrefixError::EmptyTrajectory);
        }
        if rewards.len() != carrier.degree || claimed_prefix.len() != carrier.degree {
            return Err(ReturnPrefixError::DegreeMismatch {
                degree: carrier.degree,
                rewards: rewards.len(),
            });
        }
        let forward = verify_forward_prefix(rewards, claimed_prefix)?;
        verify_backward_prefix(rewards, claimed_prefix, forward)?;
        if forward != claimed_total {
            return Err(ReturnPrefixError::TotalMismatch {
                computed: forward,
                claimed: claimed_total,
            });
        }
        Ok(Self {
            steps: rewards.len(),
            total: forward,
        })
    }

    pub fn steps(&self) -> usize {
        self.steps
    }

    pub fn total(&self) -> i64 {
        self.total
    }
}

#[cfg(test)]
mod return_prefix_tests {
    use super::*;

    #[test]
    fn prefix_inverts_to_the_reward_sum() {
        let carrier = ReinforcementLearning::new(3, "rl");
        let witness = ReturnPrefix::try_from_carrier(&carrier, &[4, -1, 3], &[4, 3, 6], 6);
        assert!(matches!(witness, Ok(ref w) if w.steps() == 3 && w.total() == 6));
    }

    #[test]
    fn refuses_a_broken_prefix() {
        let carrier = ReinforcementLearning::new(3, "rl");
        let wrong = ReturnPrefix::try_from_carrier(&carrier, &[4, -1, 3], &[4, 4, 6], 6);
        assert!(matches!(
            wrong,
            Err(ReturnPrefixError::PrefixMismatch { index: 1, computed: 3, claimed: 4 })
        ));
    }
}
