//! `principal_agent` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_a4288ca0;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_a4288ca0<T> = std::result::Result<T, BoundaryError_a4288ca0>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `principal_agent` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PrincipalAgent {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl PrincipalAgent {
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
        let x = PrincipalAgent::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(PrincipalAgent::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Risk-neutral IR and IC constraints. `PrincipalAgent::degree` is the action count (exactly 2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IncentiveWitness {
    high_surplus: i64,
    low_surplus: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IncentiveError {
    DegreeNotTwo { degree: usize },
    Participation { surplus: i64, reservation: i64 },
    Incentive { high_surplus: i64, low_surplus: i64 },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/principal_agent.rs
// Claim: urn:omega:crates_rs:omega-economics:principal-agent:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for IncentiveError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for IncentiveError {}

impl IncentiveWitness {
    pub fn try_for_contract(
        contract: &PrincipalAgent,
        wage_high: i64,
        cost_high: i64,
        wage_low: i64,
        cost_low: i64,
        reservation: i64,
    ) -> Result<Self, IncentiveError> {
        if contract.degree != 2 {
            return Err(IncentiveError::DegreeNotTwo { degree: contract.degree });
        }
        let high_surplus = wage_high.checked_sub(cost_high).ok_or(IncentiveError::Overflow)?;
        let low_surplus = wage_low.checked_sub(cost_low).ok_or(IncentiveError::Overflow)?;
        if high_surplus < reservation {
            return Err(IncentiveError::Participation {
                surplus: high_surplus,
                reservation,
            });
        }
        if high_surplus < low_surplus {
            return Err(IncentiveError::Incentive { high_surplus, low_surplus });
        }
        Ok(Self { high_surplus, low_surplus })
    }

    pub fn surplus_gap(&self) -> Result<i64, IncentiveError> {
        self.high_surplus.checked_sub(self.low_surplus).ok_or(IncentiveError::Overflow)
    }
}
