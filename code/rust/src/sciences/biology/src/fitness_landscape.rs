//! `fitness_landscape` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_59e8e8eb;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_59e8e8eb<T> = std::result::Result<T, BoundaryError_59e8e8eb>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `fitness_landscape` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FitnessLandscape {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl FitnessLandscape {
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

// Origin: code/rust/src/sciences/biology/src/fitness_landscape.rs
// Claim: urn:omega:crates_rs:omega-biology:fitness-landscape:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = FitnessLandscape::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(FitnessLandscape::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Hamming-1 local peaks of an integer fitness table on `{0,1}^L`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocalPeakCensus {
    length: usize,
    peaks: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FitnessError {
    Length,
    Shape,
    NoGlobalPeak,
}

impl std::fmt::Display for FitnessError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Length => write!(f, "genotype length must be in 1..=12"),
            Self::Shape => write!(f, "fitness table length must be 2^L"),
            Self::NoGlobalPeak => write!(f, "a global maximum was not a local peak"),
        }
    }
}

impl std::error::Error for FitnessError {}

fn is_local_peak(
    genotype: usize,
    length: usize,
    value: i64,
    fitness: &[i64],
) -> Result<bool, FitnessError> {
    for bit in 0..length {
        let neighbor = genotype ^ (1usize << bit);
        if *fitness.get(neighbor).ok_or(FitnessError::Shape)? > value {
            return Ok(false);
        }
    }
    Ok(true)
}

fn validate_fitness_shape(length: usize, fitness: &[i64]) -> Result<usize, FitnessError> {
    if length == 0 || length > 12 {
        return Err(FitnessError::Length);
    }
    let states = 1usize << length;
    if fitness.len() != states {
        return Err(FitnessError::Shape);
    }
    Ok(states)
}

impl LocalPeakCensus {
    pub fn census(length: usize, fitness: &[i64]) -> Result<Self, FitnessError> {
        let states = validate_fitness_shape(length, fitness)?;
        let mut peaks = Vec::new();
        let mut global = 0usize;
        for genotype in 0..states {
            let value = *fitness.get(genotype).ok_or(FitnessError::Shape)?;
            if value > *fitness.get(global).ok_or(FitnessError::Shape)? {
                global = genotype;
            }
            if is_local_peak(genotype, length, value, fitness)? {
                peaks.push(genotype);
            }
        }
        if !peaks.contains(&global) {
            return Err(FitnessError::NoGlobalPeak);
        }
        Ok(Self { length, peaks })
    }

    pub fn length(&self) -> usize {
        self.length
    }

    pub fn peaks(&self) -> &[usize] {
        &self.peaks
    }
}

#[cfg(test)]
mod exact_fitness_tests {
    use super::*;

    #[test]
    fn the_unique_maximum_is_the_only_peak() {
        let census = LocalPeakCensus::census(2, &[0, 1, 0, 2]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(census.length(), 2);
        assert_eq!(census.peaks(), &[3]);
    }
}
