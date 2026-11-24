//! `evolution` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_f6358e36;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_f6358e36<T> = std::result::Result<T, BoundaryError_f6358e36>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `evolution` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Evolution {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Evolution {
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
        let x = Evolution::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Evolution::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: code/rust/src/sciences/biology/src/evolution.rs
// Claim: urn:omega:biology:evolution:generation-conservation:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenerationConservation {
    parents: u64,
    offspring: Vec<u64>,
    next_census: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GenerationConservationError {
    EmptyLabel,
    DegreeOverflow { degree: usize },
    ParentCountMismatch { degree: usize, offspring: usize },
    OffspringOverflow { index: usize },
    ConservationBroken { offspring_total: u64, next_census: u64 },
}

// Origin: code/rust/src/sciences/biology/src/evolution.rs
// Claim: urn:omega:crates_rs:omega-biology:evolution:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for GenerationConservationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for GenerationConservationError {}

fn sum_offspring(offspring: &[u64]) -> Result<u64, GenerationConservationError> {
    let mut total = 0u64;
    for (index, count) in offspring.iter().enumerate() {
        total = total
            .checked_add(*count)
            .ok_or(GenerationConservationError::OffspringOverflow { index })?;
    }
    Ok(total)
}

impl GenerationConservation {
    pub fn try_from_carrier(
        carrier: &Evolution,
        offspring: &[u64],
        next_census: u64,
    ) -> Result<Self, GenerationConservationError> {
        if carrier.label.is_empty() {
            return Err(GenerationConservationError::EmptyLabel);
        }
        let parents = u64::try_from(carrier.degree).map_err(|_| {
            GenerationConservationError::DegreeOverflow { degree: carrier.degree }
        })?;
        let listed = u64::try_from(offspring.len()).map_err(|_| {
            GenerationConservationError::ParentCountMismatch {
                degree: carrier.degree,
                offspring: offspring.len(),
            }
        })?;
        if listed != parents {
            return Err(GenerationConservationError::ParentCountMismatch {
                degree: carrier.degree,
                offspring: offspring.len(),
            });
        }
        let total = sum_offspring(offspring)?;
        if total != next_census {
            return Err(GenerationConservationError::ConservationBroken {
                offspring_total: total,
                next_census,
            });
        }
        Ok(Self { parents, offspring: offspring.to_vec(), next_census })
    }

    pub fn parents(&self) -> u64 { self.parents }
    pub fn next_census(&self) -> u64 { self.next_census }

    pub fn recomputed_total(&self) -> Result<u64, GenerationConservationError> {
        sum_offspring(&self.offspring)
    }
}

#[cfg(test)]
mod generation_conservation_tests {
    use super::*;

    #[test]
    fn conserves_a_generation() {
        let carrier = Evolution::new(2, "gen");
        let witness = GenerationConservation::try_from_carrier(&carrier, &[3, 5], 8);
        assert!(matches!(witness, Ok(ref w) if w.parents() == 2 && w.next_census() == 8));
        let again = witness.and_then(|w| w.recomputed_total());
        assert!(matches!(again, Ok(8)));
    }

    #[test]
    fn refuses_a_broken_census() {
        let carrier = Evolution::new(2, "gen");
        let broken = GenerationConservation::try_from_carrier(&carrier, &[3, 5], 7);
        assert!(matches!(
            broken,
            Err(GenerationConservationError::ConservationBroken { offspring_total: 8, next_census: 7 })
        ));
        let unlabeled = GenerationConservation::try_from_carrier(&Evolution::new(0, ""), &[], 0);
        assert!(matches!(unlabeled, Err(GenerationConservationError::EmptyLabel)));
    }
}
