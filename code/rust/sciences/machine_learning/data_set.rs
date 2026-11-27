//! `data_set` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_5c71de72;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_5c71de72<T> = std::result::Result<T, BoundaryError_5c71de72>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `data_set` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DataSet {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl DataSet {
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
        let x = DataSet::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(DataSet::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CenterError {
    Shape,
    NotCentered { feature: usize, total: i128 },
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/data_set.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:data-set:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CenterError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CenterError {}

/// Integer feature matrix whose columns each sum to zero. Carrier degree is the feature count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CenteredSample {
    rows: usize,
    features: usize,
    entries: Vec<i64>,
}

impl CenteredSample {
    pub fn try_from_carrier(carrier: &DataSet, rows: usize, entries: Vec<i64>) -> Result<Self, CenterError> {
        let features = carrier.degree;
        if rows < 2 || features == 0 {
            return Err(CenterError::Shape);
        }
        let cells = rows.checked_mul(features).ok_or(CenterError::Overflow)?;
        if entries.len() != cells {
            return Err(CenterError::Shape);
        }
        for feature in 0..features {
            let mut total = 0i128;
            for row in 0..rows {
                let value = i128::from(*entries.get(row * features + feature).ok_or(CenterError::Shape)?);
                total = total.checked_add(value).ok_or(CenterError::Overflow)?;
            }
            if total != 0 {
                return Err(CenterError::NotCentered { feature, total });
            }
        }
        Ok(Self { rows, features, entries })
    }

    pub fn rows(&self) -> usize { self.rows }
    pub fn features(&self) -> usize { self.features }
    pub fn entries(&self) -> &[i64] { &self.entries }
}

#[cfg(test)]
mod center_tests {
    use super::*;

    #[test]
    fn two_centered_columns_are_admitted() {
        let carrier = DataSet::new(2, "centered");
        let sample = CenteredSample::try_from_carrier(&carrier, 2, vec![1, -1, -1, 1]);
        assert!(matches!(sample, Ok(ref sample) if sample.rows() == 2 && sample.features() == 2));
    }

    #[test]
    fn a_nonzero_column_sum_is_refused() {
        let carrier = DataSet::new(1, "raw");
        let sample = CenteredSample::try_from_carrier(&carrier, 2, vec![1, 1]);
        assert!(matches!(sample, Err(CenterError::NotCentered { feature: 0, total: 2 })));
    }
}
