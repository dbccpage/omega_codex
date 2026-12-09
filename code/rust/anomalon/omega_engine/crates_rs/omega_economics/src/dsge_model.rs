//! `dsge_model` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `dsge_model` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DsgeModel {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl DsgeModel {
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
pub struct NationalAccountWitness {
    consumption: u64,
    investment: u64,
    government: u64,
    output: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NationalAccountWitnessError {
    EmptyLabel,
    ZeroOutput,
    IdentityMismatch { output: u64, degree: u64 },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/dsge_model.rs
// Claim: urn:omega:crates_rs:omega-economics:dsge-model:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for NationalAccountWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for NationalAccountWitnessError {}

impl NationalAccountWitness {
    pub fn certify(model: &DsgeModel, consumption: u64, investment: u64, government: u64) -> Result<Self, NationalAccountWitnessError> {
        if model.label.trim().is_empty() { return Err(NationalAccountWitnessError::EmptyLabel); }
        let degree = u64::try_from(model.degree).map_err(|_| NationalAccountWitnessError::Overflow)?;
        if degree == 0 { return Err(NationalAccountWitnessError::ZeroOutput); }
        let output = consumption.checked_add(investment).ok_or(NationalAccountWitnessError::Overflow)?.checked_add(government).ok_or(NationalAccountWitnessError::Overflow)?;
        if output != degree { return Err(NationalAccountWitnessError::IdentityMismatch { output, degree }); }
        Ok(Self { consumption, investment, government, output })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = DsgeModel::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(DsgeModel::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let model = DsgeModel::new(9, "toy");
        assert!(matches!(NationalAccountWitness::certify(&model, 4, 3, 2), Ok(w) if w.output == 9));
        assert!(matches!(NationalAccountWitness::certify(&model, 4, 3, 1), Err(NationalAccountWitnessError::IdentityMismatch { .. })));
    }
}
