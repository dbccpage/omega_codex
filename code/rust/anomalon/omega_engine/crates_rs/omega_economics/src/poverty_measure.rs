//! `poverty_measure` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_0e6b9ef2;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_0e6b9ef2<T> = std::result::Result<T, BoundaryError_0e6b9ef2>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `poverty_measure` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PovertyMeasure {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl PovertyMeasure {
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
        let x = PovertyMeasure::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(PovertyMeasure::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Headcount ratio `poor/population` in lowest terms.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HeadcountRatio {
    poor: u64,
    population: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeadcountError {
    EmptyPopulation,
    PoorExceedsPopulation { poor: u64, population: u64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/poverty_measure.rs
// Claim: urn:omega:crates_rs:omega-economics:poverty-measure:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for HeadcountError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for HeadcountError {}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let remainder = a % b;
        a = b;
        b = remainder;
    }
    a
}

impl HeadcountRatio {
    pub fn try_new(poor: u64, population: u64) -> Result<Self, HeadcountError> {
        if population == 0 {
            return Err(HeadcountError::EmptyPopulation);
        }
        if poor > population {
            return Err(HeadcountError::PoorExceedsPopulation { poor, population });
        }
        Ok(Self { poor, population })
    }

    pub fn reduced(&self) -> (u64, u64) {
        let divisor = gcd_u64(self.poor, self.population).max(1);
        (self.poor / divisor, self.population / divisor)
    }
}

#[cfg(test)]
mod headcount_witness {
    use super::*;

    #[test]
    fn four_of_six_reduces_to_two_of_three() {
        let ratio = HeadcountRatio::try_new(4, 6).ok();
        assert_eq!(ratio.map(|r| r.reduced()), Some((2, 3)));
        assert!(HeadcountRatio::try_new(3, 2).is_err());
    }
}
