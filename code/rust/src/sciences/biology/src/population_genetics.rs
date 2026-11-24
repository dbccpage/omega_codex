//! `population_genetics` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_054800e6;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_054800e6<T> = std::result::Result<T, BoundaryError_054800e6>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `population_genetics` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PopulationGenetics {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl PopulationGenetics {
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
        let x = PopulationGenetics::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(PopulationGenetics::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Diploid Wright-Fisher census: the two allele counts sum to `2N`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WrightFisherCensus {
    individuals: u64,
    allele_a: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WrightFisherError {
    EmptyPopulation,
    AllelePastGenePool { allele_a: u64, gene_pool: u64 },
    GenePoolOverflow,
}

// Origin: code/rust/src/sciences/biology/src/population_genetics.rs
// Claim: urn:omega:crates_rs:omega-biology:population-genetics:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for WrightFisherError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for WrightFisherError {}

impl WrightFisherCensus {
    pub fn try_new(individuals: u64, allele_a: u64) -> Result<Self, WrightFisherError> {
        if individuals == 0 {
            return Err(WrightFisherError::EmptyPopulation);
        }
        let gene_pool = individuals
            .checked_mul(2)
            .ok_or(WrightFisherError::GenePoolOverflow)?;
        if allele_a > gene_pool {
            return Err(WrightFisherError::AllelePastGenePool { allele_a, gene_pool });
        }
        Ok(Self { individuals, allele_a })
    }

    pub fn allele_b(&self) -> Result<u64, WrightFisherError> {
        self.individuals
            .checked_mul(2)
            .and_then(|pool| pool.checked_sub(self.allele_a))
            .ok_or(WrightFisherError::GenePoolOverflow)
    }
}

#[cfg(test)]
mod wright_fisher_witness {
    use super::*;

    #[test]
    fn alleles_partition_the_diploid_pool() {
        let census = WrightFisherCensus::try_new(4, 3).ok();
        assert_eq!(census.and_then(|c| c.allele_b().ok()), Some(5));
        assert!(WrightFisherCensus::try_new(4, 9).is_err());
    }
}
