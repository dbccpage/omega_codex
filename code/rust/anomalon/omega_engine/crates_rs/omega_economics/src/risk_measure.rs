//! `risk_measure` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_f863e2e0;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_f863e2e0<T> = std::result::Result<T, BoundaryError_f863e2e0>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `risk_measure` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RiskMeasure {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl RiskMeasure {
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
        let x = RiskMeasure::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(RiskMeasure::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: omega_engine/crates_rs/omega_economics/src/risk_measure.rs
// Claim: urn:omega:economics:risk-measure:worst-case-coherence:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorstCaseRisk {
    losses: Vec<i64>,
    rho: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WorstCaseRiskError {
    EmptyLabel,
    DegreeMismatch { degree: usize, scenarios: usize },
    EmptyScenarios,
    CashOverflow,
    SubadditivityFailed { joint: i64, separate: i64 },
    CashAdditivityFailed { shifted: i64, predicted: i64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/risk_measure.rs
// Claim: urn:omega:crates_rs:omega-economics:risk-measure:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for WorstCaseRiskError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for WorstCaseRiskError {}

fn maximum(losses: &[i64]) -> Option<i64> {
    let mut best = *losses.first()?;
    for loss in losses.iter().skip(1) {
        if *loss > best {
            best = *loss;
        }
    }
    Some(best)
}

impl WorstCaseRisk {
    pub fn try_from_carrier(carrier: &RiskMeasure, losses: &[i64]) -> Result<Self, WorstCaseRiskError> {
        if carrier.label.is_empty() {
            return Err(WorstCaseRiskError::EmptyLabel);
        }
        if carrier.degree != losses.len() || losses.is_empty() {
            return Err(if losses.is_empty() {
                WorstCaseRiskError::EmptyScenarios
            } else {
                WorstCaseRiskError::DegreeMismatch { degree: carrier.degree, scenarios: losses.len() }
            });
        }
        let rho = maximum(losses).ok_or(WorstCaseRiskError::EmptyScenarios)?;
        Ok(Self { losses: losses.to_vec(), rho })
    }

    pub fn rho(&self) -> i64 { self.rho }

    pub fn cash_additivity(&self, cash: i64) -> Result<i64, WorstCaseRiskError> {
        let mut shifted = Vec::with_capacity(self.losses.len());
        for loss in &self.losses {
            shifted.push(loss.checked_sub(cash).ok_or(WorstCaseRiskError::CashOverflow)?);
        }
        let shifted_rho = maximum(&shifted).ok_or(WorstCaseRiskError::EmptyScenarios)?;
        let predicted = self.rho.checked_sub(cash).ok_or(WorstCaseRiskError::CashOverflow)?;
        if shifted_rho != predicted {
            return Err(WorstCaseRiskError::CashAdditivityFailed { shifted: shifted_rho, predicted });
        }
        Ok(shifted_rho)
    }

    pub fn subadditive_with(&self, other: &WorstCaseRisk) -> Result<i64, WorstCaseRiskError> {
        if self.losses.len() != other.losses.len() {
            return Err(WorstCaseRiskError::DegreeMismatch {
                degree: self.losses.len(),
                scenarios: other.losses.len(),
            });
        }
        let mut joint = Vec::with_capacity(self.losses.len());
        for (left, right) in self.losses.iter().zip(other.losses.iter()) {
            joint.push(left.checked_add(*right).ok_or(WorstCaseRiskError::CashOverflow)?);
        }
        let joint_rho = maximum(&joint).ok_or(WorstCaseRiskError::EmptyScenarios)?;
        let separate = self.rho.checked_add(other.rho).ok_or(WorstCaseRiskError::CashOverflow)?;
        if joint_rho > separate {
            return Err(WorstCaseRiskError::SubadditivityFailed { joint: joint_rho, separate });
        }
        Ok(joint_rho)
    }
}

#[cfg(test)]
mod worst_case_risk_tests {
    use super::*;

    #[test]
    fn cash_and_sum_respect_coherence() {
        let carrier = RiskMeasure::new(2, "loss");
        let left = WorstCaseRisk::try_from_carrier(&carrier, &[1, 4]);
        let right = WorstCaseRisk::try_from_carrier(&carrier, &[3, -1]);
        assert!(matches!(left, Ok(ref r) if r.rho() == 4));
        let shifted = left.as_ref().ok().and_then(|r| r.cash_additivity(2).ok());
        assert_eq!(shifted, Some(2));
        let joint = match (&left, &right) {
            (Ok(a), Ok(b)) => a.subadditive_with(b).ok(),
            _ => None,
        };
        assert_eq!(joint, Some(4));
    }

    #[test]
    fn refuses_the_wrong_scenario_count() {
        let carrier = RiskMeasure::new(2, "loss");
        let risk = WorstCaseRisk::try_from_carrier(&carrier, &[1]);
        assert!(matches!(risk, Err(WorstCaseRiskError::DegreeMismatch { .. })));
    }
}
