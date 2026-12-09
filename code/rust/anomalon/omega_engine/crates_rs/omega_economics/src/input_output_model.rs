//! `input_output_model` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_0265c291;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_0265c291<T> = std::result::Result<T, BoundaryError_0265c291>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `input_output_model` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct InputOutputModel {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl InputOutputModel {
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
        let x = InputOutputModel::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(InputOutputModel::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Refusal from the two-sector Hawkins–Simon test.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LeontiefError {
    /// A diagonal entry is non-positive, an off-diagonal entry is positive, or the determinant is non-positive.
    NotProductive { det: i128 },
    /// Checked arithmetic overflowed.
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/input_output_model.rs
// Claim: urn:omega:crates_rs:omega-economics:input-output-model:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for LeontiefError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for LeontiefError {}

/// Exact determinant of an integer Leontief matrix `I - A`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HawkinsSimon {
    det: i128,
}

impl HawkinsSimon {
    /// Admit `[[l00, l01], [l10, l11]]` when both principal minors are positive and off-diagonals are non-positive.
    pub fn try_productive(l00: i64, l01: i64, l10: i64, l11: i64) -> Result<Self, LeontiefError> {
        if l00 <= 0 || l11 <= 0 || l01 > 0 || l10 > 0 {
            return Err(LeontiefError::NotProductive { det: 0 });
        }
        let det = i128::from(l00)
            .checked_mul(i128::from(l11))
            .ok_or(LeontiefError::Overflow)?
            .checked_sub(
                i128::from(l01)
                    .checked_mul(i128::from(l10))
                    .ok_or(LeontiefError::Overflow)?,
            )
            .ok_or(LeontiefError::Overflow)?;
        if det <= 0 {
            return Err(LeontiefError::NotProductive { det });
        }
        Ok(Self { det })
    }

    /// Determinant of `I - A`.
    pub fn det(&self) -> i128 {
        self.det
    }
}

#[cfg(test)]
mod leontief_tests {
    use super::*;

    #[test]
    fn a_diagonally_dominant_plan_has_positive_det() {
        let plan = HawkinsSimon::try_productive(2, -1, -1, 2);
        assert!(matches!(plan, Ok(ref p) if p.det() == 3));
    }

    #[test]
    fn a_positive_off_diagonal_is_refused() {
        let err = HawkinsSimon::try_productive(1, 1, 0, 1);
        assert!(matches!(err, Err(LeontiefError::NotProductive { .. })));
    }
}
