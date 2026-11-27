//! `persistence_of_evolution` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_5e0e308c;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_5e0e308c<T> = std::result::Result<T, BoundaryError_5e0e308c>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `persistence_of_evolution` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PersistenceOfEvolution {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl PersistenceOfEvolution {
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
        let x = PersistenceOfEvolution::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(PersistenceOfEvolution::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: code/rust/src/sciences/biology/src/persistence_of_evolution.rs
// Claim: urn:omega:biology:persistence:bar-census:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistenceCensus {
    bars: Vec<(u64, u64)>,
    filtration: u64,
    alive: u64,
    total_persistence: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PersistenceCensusError {
    EmptyLabel,
    DegreeOverflow { degree: usize },
    InvertedBar { index: usize, birth: u64, death: u64 },
    PersistenceOverflow { index: usize },
    AliveOverflow,
}

// Origin: code/rust/src/sciences/biology/src/persistence_of_evolution.rs
// Claim: urn:omega:crates_rs:omega-biology:persistence-of-evolution:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PersistenceCensusError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PersistenceCensusError {}

fn bar_persistence(birth: u64, death: u64) -> Option<u64> {
    death.checked_sub(birth)
}

impl PersistenceCensus {
    pub fn try_from_carrier(
        carrier: &PersistenceOfEvolution,
        bars: &[(u64, u64)],
    ) -> Result<Self, PersistenceCensusError> {
        if carrier.label.is_empty() {
            return Err(PersistenceCensusError::EmptyLabel);
        }
        let filtration = u64::try_from(carrier.degree).map_err(|_| {
            PersistenceCensusError::DegreeOverflow { degree: carrier.degree }
        })?;
        let mut total_persistence = 0u64;
        let mut alive = 0u64;
        for (index, (birth, death)) in bars.iter().copied().enumerate() {
            if birth > death {
                return Err(PersistenceCensusError::InvertedBar { index, birth, death });
            }
            let persistence = bar_persistence(birth, death)
                .ok_or(PersistenceCensusError::PersistenceOverflow { index })?;
            total_persistence = total_persistence
                .checked_add(persistence)
                .ok_or(PersistenceCensusError::PersistenceOverflow { index })?;
            if birth <= filtration && filtration < death {
                alive = alive.checked_add(1).ok_or(PersistenceCensusError::AliveOverflow)?;
            }
        }
        Ok(Self { bars: bars.to_vec(), filtration, alive, total_persistence })
    }

    pub fn alive(&self) -> u64 { self.alive }
    pub fn total_persistence(&self) -> u64 { self.total_persistence }
    pub fn filtration(&self) -> u64 { self.filtration }

    pub fn recomputed_alive(&self) -> Result<u64, PersistenceCensusError> {
        let mut alive = 0u64;
        for (birth, death) in &self.bars {
            if *birth <= self.filtration && self.filtration < *death {
                alive = alive.checked_add(1).ok_or(PersistenceCensusError::AliveOverflow)?;
            }
        }
        Ok(alive)
    }
}

#[cfg(test)]
mod persistence_census_tests {
    use super::*;

    #[test]
    fn counts_bars_alive_at_the_carrier_degree() {
        let carrier = PersistenceOfEvolution::new(2, "bars");
        let census = PersistenceCensus::try_from_carrier(&carrier, &[(0, 2), (2, 5), (1, 1)]);
        assert!(matches!(census, Ok(ref c) if c.alive() == 1 && c.total_persistence() == 5));
        let alive = census.and_then(|c| c.recomputed_alive());
        assert!(matches!(alive, Ok(1)));
    }

    #[test]
    fn refuses_an_inverted_bar() {
        let carrier = PersistenceOfEvolution::new(0, "bars");
        let bad = PersistenceCensus::try_from_carrier(&carrier, &[(4, 1)]);
        assert!(matches!(bad, Err(PersistenceCensusError::InvertedBar { index: 0, .. })));
    }
}
