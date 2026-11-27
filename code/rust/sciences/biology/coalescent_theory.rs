//! `coalescent_theory` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_f6ceea74;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_f6ceea74<T> = std::result::Result<T, BoundaryError_f6ceea74>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `coalescent_theory` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CoalescentTheory {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl CoalescentTheory {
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
        let x = CoalescentTheory::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(CoalescentTheory::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Kingman sample: pair count `k(k-1)/2` and `k-1` events down to one lineage.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KingmanSample {
    lineages: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KingmanError {
    EmptySample,
    PairOverflow,
}

// Origin: code/rust/src/sciences/biology/src/coalescent_theory.rs
// Claim: urn:omega:crates_rs:omega-biology:coalescent-theory:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for KingmanError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for KingmanError {}

impl KingmanSample {
    pub fn try_new(lineages: u64) -> Result<Self, KingmanError> {
        if lineages == 0 {
            return Err(KingmanError::EmptySample);
        }
        Ok(Self { lineages })
    }

    pub fn lineages(&self) -> u64 {
        self.lineages
    }

    pub fn unordered_pairs(&self) -> Result<u64, KingmanError> {
        if self.lineages < 2 {
            return Ok(0);
        }
        self.lineages
            .checked_sub(1)
            .and_then(|m| self.lineages.checked_mul(m))
            .map(|v| v / 2)
            .ok_or(KingmanError::PairOverflow)
    }

    /// Coalescent events from `k` lineages to the most recent common ancestor.
    pub fn events_to_mrca(&self) -> Result<u64, KingmanError> {
        self.lineages.checked_sub(1).ok_or(KingmanError::PairOverflow)
    }
}

#[cfg(test)]
mod kingman_witness {
    use super::*;

    #[test]
    fn five_lineages_have_ten_pairs_and_four_events() {
        let sample = KingmanSample::try_new(5).ok();
        let pairs = sample.as_ref().and_then(|s| s.unordered_pairs().ok());
        let events = sample.as_ref().and_then(|s| s.events_to_mrca().ok());
        assert_eq!(pairs, Some(10));
        assert_eq!(events, Some(4));
        assert!(KingmanSample::try_new(0).is_err());
    }
}
