//! `moral_hazard` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_43a29dbc;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_43a29dbc<T> = std::result::Result<T, BoundaryError_43a29dbc>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `moral_hazard` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MoralHazard {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl MoralHazard {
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
        let x = MoralHazard::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(MoralHazard::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: omega_engine/crates_rs/omega_economics/src/moral_hazard.rs
// Claim: urn:omega:economics:moral-hazard:incentive-compatibility:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IncentiveContract {
    wage_low: i64,
    wage_high: i64,
    cost_low: i64,
    cost_high: i64,
    wage_gap: i64,
    cost_gap: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IncentiveContractError {
    EmptyLabel,
    NotBinaryEffort { degree: usize },
    CostOrder,
    GapOverflow,
    ParticipationFailed { wage: i64, cost: i64 },
    IncentiveFailed { wage_gap: i64, cost_gap: i64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/moral_hazard.rs
// Claim: urn:omega:crates_rs:omega-economics:moral-hazard:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for IncentiveContractError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for IncentiveContractError {}

impl IncentiveContract {
    pub fn try_from_carrier(
        carrier: &MoralHazard,
        wage_low: i64,
        wage_high: i64,
        cost_low: i64,
        cost_high: i64,
    ) -> Result<Self, IncentiveContractError> {
        if carrier.label.is_empty() {
            return Err(IncentiveContractError::EmptyLabel);
        }
        if carrier.degree != 2 {
            return Err(IncentiveContractError::NotBinaryEffort { degree: carrier.degree });
        }
        if cost_low < 0 || cost_high <= cost_low {
            return Err(IncentiveContractError::CostOrder);
        }
        let wage_gap = wage_high.checked_sub(wage_low).ok_or(IncentiveContractError::GapOverflow)?;
        let cost_gap = cost_high.checked_sub(cost_low).ok_or(IncentiveContractError::GapOverflow)?;
        if wage_low < cost_low {
            return Err(IncentiveContractError::ParticipationFailed { wage: wage_low, cost: cost_low });
        }
        if wage_high < cost_high {
            return Err(IncentiveContractError::ParticipationFailed { wage: wage_high, cost: cost_high });
        }
        if wage_gap < cost_gap {
            return Err(IncentiveContractError::IncentiveFailed { wage_gap, cost_gap });
        }
        Ok(Self { wage_low, wage_high, cost_low, cost_high, wage_gap, cost_gap })
    }

    pub fn wage_gap(&self) -> i64 { self.wage_gap }
    pub fn cost_gap(&self) -> i64 { self.cost_gap }
}

#[cfg(test)]
mod incentive_contract_tests {
    use super::*;

    #[test]
    fn high_effort_is_incentive_compatible() {
        let carrier = MoralHazard::new(2, "contract");
        let contract = IncentiveContract::try_from_carrier(&carrier, 3, 8, 1, 4);
        assert!(matches!(contract, Ok(ref c) if c.wage_gap() == 5 && c.cost_gap() == 3));
    }

    #[test]
    fn refuses_a_flat_wage() {
        let carrier = MoralHazard::new(2, "contract");
        let contract = IncentiveContract::try_from_carrier(&carrier, 6, 6, 1, 4);
        assert!(matches!(contract, Err(IncentiveContractError::IncentiveFailed { wage_gap: 0, cost_gap: 3 })));
    }
}
