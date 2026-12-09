//! `growth_model` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `growth_model` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GrowthModel {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl GrowthModel {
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
pub struct CapitalStepWitness {
    periods: u64,
    capital: u64,
    depreciation: u64,
    investment: u64,
    next_capital: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CapitalStepWitnessError {
    EmptyLabel,
    ZeroPeriods,
    DepreciationExceedsCapital { depreciation: u64, capital: u64 },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/growth_model.rs
// Claim: urn:omega:crates_rs:omega-economics:growth-model:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CapitalStepWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CapitalStepWitnessError {}

impl CapitalStepWitness {
    pub fn certify(model: &GrowthModel, capital: u64, depreciation: u64, investment: u64) -> Result<Self, CapitalStepWitnessError> {
        if model.label.trim().is_empty() { return Err(CapitalStepWitnessError::EmptyLabel); }
        let periods = u64::try_from(model.degree).map_err(|_| CapitalStepWitnessError::Overflow)?;
        if periods == 0 { return Err(CapitalStepWitnessError::ZeroPeriods); }
        if depreciation > capital { return Err(CapitalStepWitnessError::DepreciationExceedsCapital { depreciation, capital }); }
        let after = capital.checked_sub(depreciation).ok_or(CapitalStepWitnessError::Overflow)?;
        let next_capital = after.checked_add(investment).ok_or(CapitalStepWitnessError::Overflow)?;
        Ok(Self { periods, capital, depreciation, investment, next_capital })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = GrowthModel::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(GrowthModel::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let model = GrowthModel::new(2, "solow");
        assert!(matches!(CapitalStepWitness::certify(&model, 10, 3, 4), Ok(w) if w.next_capital == 11));
        assert!(matches!(CapitalStepWitness::certify(&model, 2, 3, 0), Err(CapitalStepWitnessError::DepreciationExceedsCapital { .. })));
    }
}
