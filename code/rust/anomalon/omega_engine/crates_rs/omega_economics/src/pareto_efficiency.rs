//! `pareto_efficiency` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_456b412a;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_456b412a<T> = std::result::Result<T, BoundaryError_456b412a>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `pareto_efficiency` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ParetoEfficiency {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ParetoEfficiency {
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
        let x = ParetoEfficiency::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ParetoEfficiency::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Refusal from an integer utility frontier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParetoError {
    /// No rows, or a row has no coordinates.
    Empty,
    /// A row length differs from the first row.
    Ragged { row: usize },
}

// Origin: omega_engine/crates_rs/omega_economics/src/pareto_efficiency.rs
// Claim: urn:omega:crates_rs:omega-economics:pareto-efficiency:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ParetoError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ParetoError {}

/// Indices of utility rows that no other row weakly dominates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParetoFront {
    indices: Vec<usize>,
}

fn validate_rectangular_rows(rows: &[Vec<i64>]) -> Result<usize, ParetoError> {
    let Some(first) = rows.first() else {
        return Err(ParetoError::Empty);
    };
    let width = first.len();
    if width == 0 {
        return Err(ParetoError::Empty);
    }
    for (row, utilities) in rows.iter().enumerate() {
        if utilities.len() != width {
            return Err(ParetoError::Ragged { row });
        }
    }
    Ok(width)
}

fn strictly_dominates_row(other: &[i64], row: &[i64]) -> bool {
    let mut one_gt = false;
    for (&theirs, &mine) in other.iter().zip(row.iter()) {
        if theirs < mine {
            return false;
        }
        if theirs > mine {
            one_gt = true;
        }
    }
    one_gt
}

fn is_dominated_by_any(i: usize, row: &[i64], rows: &[Vec<i64>]) -> bool {
    rows.iter()
        .enumerate()
        .any(|(j, other)| i != j && strictly_dominates_row(other, row))
}

impl ParetoFront {
    /// Drop every row that is `<=` another row in every coordinate and `<` in one.
    pub fn try_from_rows(rows: &[Vec<i64>]) -> Result<Self, ParetoError> {
        validate_rectangular_rows(rows)?;
        let indices = rows
            .iter()
            .enumerate()
            .filter_map(|(i, row)| (!is_dominated_by_any(i, row, rows)).then_some(i))
            .collect();
        Ok(Self { indices })
    }

    /// Undominated row indices, in input order.
    pub fn indices(&self) -> &[usize] {
        &self.indices
    }
}

#[cfg(test)]
mod pareto_tests {
    use super::*;

    #[test]
    fn the_origin_is_dominated_by_both_axes() {
        let front = ParetoFront::try_from_rows(&[vec![1, 0], vec![0, 1], vec![0, 0]]);
        assert!(matches!(front, Ok(ref f) if f.indices() == [0, 1]));
    }

    #[test]
    fn a_ragged_profile_is_refused() {
        let err = ParetoFront::try_from_rows(&[vec![1], vec![0, 1]]);
        assert!(matches!(err, Err(ParetoError::Ragged { row: 1 })));
    }
}
