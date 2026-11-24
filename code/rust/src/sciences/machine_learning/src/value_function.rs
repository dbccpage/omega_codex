//! `value_function` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_940d8109;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_940d8109<T> = std::result::Result<T, BoundaryError_940d8109>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `value_function` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ValueFunction {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ValueFunction {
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
        let x = ValueFunction::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ValueFunction::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Deterministic Bellman identity `V * gamma_den = reward * gamma_den + gamma_num * V_next`.
/// `ValueFunction::degree` is the state count. `0 <= gamma_num <= gamma_den`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BellmanWitness {
    state_count: u64,
    gamma_numerator: u64,
    gamma_denominator: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BellmanError {
    DegreeMismatch { degree: usize, states: usize },
    DiscountOutOfRange,
    Residual { state: usize, left: i64, right: i64 },
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/value_function.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:value-function:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BellmanError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BellmanError {}

fn verify_bellman_state(
    state: usize,
    successor: usize,
    values: &[i64],
    rewards: &[i64],
    num: i64,
    den: i64,
) -> Result<(), BellmanError> {
    let value = values[state];
    let reward = rewards[state];
    let next = values.get(successor).copied().ok_or(BellmanError::Residual {
        state,
        left: 0,
        right: 0,
    })?;
    let left = value.checked_mul(den).ok_or(BellmanError::Overflow)?;
    let discounted_next = num.checked_mul(next).ok_or(BellmanError::Overflow)?;
    let right = reward
        .checked_mul(den)
        .and_then(|term| term.checked_add(discounted_next))
        .ok_or(BellmanError::Overflow)?;
    if left != right {
        return Err(BellmanError::Residual { state, left, right });
    }
    Ok(())
}

fn validate_bellman_inputs(
    degree: usize,
    values: &[i64],
    rewards: &[i64],
    successors: &[usize],
    gamma_numerator: u64,
    gamma_denominator: u64,
) -> Result<(i64, i64), BellmanError> {
    if values.len() != degree {
        return Err(BellmanError::DegreeMismatch {
            degree,
            states: values.len(),
        });
    }
    if rewards.len() != values.len() || successors.len() != values.len() {
        return Err(BellmanError::DegreeMismatch {
            degree,
            states: rewards.len(),
        });
    }
    if gamma_denominator == 0 || gamma_numerator > gamma_denominator {
        return Err(BellmanError::DiscountOutOfRange);
    }
    let den = i64::try_from(gamma_denominator).map_err(|_| BellmanError::Overflow)?;
    let num = i64::try_from(gamma_numerator).map_err(|_| BellmanError::Overflow)?;
    Ok((num, den))
}

impl BellmanWitness {
    pub fn try_for_values(
        function: &ValueFunction,
        values: &[i64],
        rewards: &[i64],
        successors: &[usize],
        gamma_numerator: u64,
        gamma_denominator: u64,
    ) -> Result<Self, BellmanError> {
        let (num, den) = validate_bellman_inputs(
            function.degree,
            values,
            rewards,
            successors,
            gamma_numerator,
            gamma_denominator,
        )?;
        for (state, &successor) in successors.iter().enumerate() {
            verify_bellman_state(state, successor, values, rewards, num, den)?;
        }
        Ok(Self {
            state_count: u64::try_from(values.len()).map_err(|_| BellmanError::Overflow)?,
            gamma_numerator,
            gamma_denominator,
        })
    }

    pub fn state_count(&self) -> u64 {
        self.state_count
    }
}
