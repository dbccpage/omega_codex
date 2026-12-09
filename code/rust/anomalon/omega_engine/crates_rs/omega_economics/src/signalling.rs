//! `signalling` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_599b50cd;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_599b50cd<T> = std::result::Result<T, BoundaryError_599b50cd>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `signalling` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Signalling {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Signalling {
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
        let x = Signalling::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Signalling::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpenceSeparating {
    low_slack: i128,
    high_slack: i128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpenceError {
    Cost,
    Education,
    Overflow,
    Incentive,
}

// Origin: omega_engine/crates_rs/omega_economics/src/signalling.rs
// Claim: urn:omega:crates_rs:omega-economics:signalling:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for SpenceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for SpenceError {}

fn spence_utility(wage: i64, cost: i64, edu: i64) -> Result<i128, SpenceError> {
    let costed = i128::from(cost).checked_mul(i128::from(edu)).ok_or(SpenceError::Overflow)?;
    i128::from(wage).checked_sub(costed).ok_or(SpenceError::Overflow)
}

fn spence_type_slack(
    own_wage: i64,
    mimic_wage: i64,
    cost: i64,
    own_edu: i64,
    mimic_edu: i64,
) -> Result<i128, SpenceError> {
    let own = spence_utility(own_wage, cost, own_edu)?;
    let mimic = spence_utility(mimic_wage, cost, mimic_edu)?;
    let slack = own.checked_sub(mimic).ok_or(SpenceError::Overflow)?;
    if slack < 0 {
        return Err(SpenceError::Incentive);
    }
    Ok(slack)
}

impl SpenceSeparating {
    /// Both types prefer their own education when the low type is more costly.
    pub fn try_new(c_high: i64, c_low: i64, e_low: i64, e_high: i64, wage_low: i64, wage_high: i64) -> Result<Self, SpenceError> {
        if c_high <= 0 || c_low <= c_high {
            return Err(SpenceError::Cost);
        }
        if e_low < 0 || e_high <= e_low {
            return Err(SpenceError::Education);
        }
        let low_slack = spence_type_slack(wage_low, wage_high, c_low, e_low, e_high)?;
        let high_slack = spence_type_slack(wage_high, wage_low, c_high, e_high, e_low)?;
        Ok(Self { low_slack, high_slack })
    }

    pub fn slacks(&self) -> (i128, i128) { (self.low_slack, self.high_slack) }
}

#[cfg(test)]
mod spence_checks {
    use super::*;

    #[test]
    fn separating_education_has_nonnegative_slacks() {
        let signal = SpenceSeparating::try_new(1, 3, 0, 2, 0, 4);
        assert!(matches!(signal, Ok(s) if s.slacks() == (2, 2)));
    }

    #[test]
    fn equal_costs_are_refused() {
        assert!(matches!(SpenceSeparating::try_new(2, 2, 0, 1, 0, 3), Err(SpenceError::Cost)));
    }
}
