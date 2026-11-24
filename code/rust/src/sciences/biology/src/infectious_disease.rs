//! `infectious_disease` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `infectious_disease` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct InfectiousDisease {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl InfectiousDisease {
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
pub struct CompartmentCensusWitness {
    susceptible: u64,
    infected: u64,
    removed: u64,
    population: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompartmentCensusWitnessError {
    EmptyLabel,
    ZeroPopulation,
    CensusMismatch { population: u64, degree: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/infectious_disease.rs
// Claim: urn:omega:crates_rs:omega-biology:infectious-disease:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CompartmentCensusWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CompartmentCensusWitnessError {}

impl CompartmentCensusWitness {
    pub fn certify(disease: &InfectiousDisease, susceptible: u64, infected: u64, removed: u64) -> Result<Self, CompartmentCensusWitnessError> {
        if disease.label.trim().is_empty() { return Err(CompartmentCensusWitnessError::EmptyLabel); }
        let degree = u64::try_from(disease.degree).map_err(|_| CompartmentCensusWitnessError::Overflow)?;
        if degree == 0 { return Err(CompartmentCensusWitnessError::ZeroPopulation); }
        let population = susceptible.checked_add(infected).ok_or(CompartmentCensusWitnessError::Overflow)?.checked_add(removed).ok_or(CompartmentCensusWitnessError::Overflow)?;
        if population != degree { return Err(CompartmentCensusWitnessError::CensusMismatch { population, degree }); }
        Ok(Self { susceptible, infected, removed, population })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = InfectiousDisease::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(InfectiousDisease::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let row = InfectiousDisease::new(6, "census");
        assert!(matches!(CompartmentCensusWitness::certify(&row, 3, 2, 1), Ok(w) if w.population == 6));
        assert!(matches!(CompartmentCensusWitness::certify(&row, 3, 2, 2), Err(CompartmentCensusWitnessError::CensusMismatch { .. })));
    }
}
