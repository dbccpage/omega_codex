//! `nash_equilibrium` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_7e60b98d;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_7e60b98d<T> = std::result::Result<T, BoundaryError_7e60b98d>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `nash_equilibrium` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct NashEquilibrium {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl NashEquilibrium {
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

impl NashEquilibrium {
    /// Strategy-profile size proxy (finite; does not certify mutual best response).
    pub fn profile_size_proxy(&self) -> usize {
        self.degree
    }
}

// Origin: omega_engine/crates_rs/omega_economics/src/nash_equilibrium.rs
// Claim: urn:omega:crates_rs:omega-economics:nash-equilibrium:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = NashEquilibrium::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(NashEquilibrium::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Pure Nash cells of a finite two-player integer bimatrix.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PureNashProfile {
    rows: usize,
    cols: usize,
    cells: Vec<(usize, usize)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PureNashError {
    Empty,
    Shape,
    Overflow,
}

impl std::fmt::Display for PureNashError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Empty => write!(f, "bimatrix needs at least one row and column"),
            Self::Shape => write!(f, "payoff tables must both have rows*cols entries"),
            Self::Overflow => write!(f, "row*col does not fit in usize"),
        }
    }
}

impl std::error::Error for PureNashError {}

impl PureNashProfile {
    pub fn enumerate(
        row_payoffs: &[i64],
        col_payoffs: &[i64],
        rows: usize,
        cols: usize,
    ) -> Result<Self, PureNashError> {
        if rows == 0 || cols == 0 {
            return Err(PureNashError::Empty);
        }
        let cells = rows.checked_mul(cols).ok_or(PureNashError::Overflow)?;
        if row_payoffs.len() != cells || col_payoffs.len() != cells {
            return Err(PureNashError::Shape);
        }
        let mut nash = Vec::new();
        for i in 0..rows {
            for j in 0..cols {
                let here = i * cols + j;
                let row_ok = (0..rows).all(|k| {
                    row_payoffs[k * cols + j] <= row_payoffs[here]
                });
                let col_ok = (0..cols).all(|l| col_payoffs[i * cols + l] <= col_payoffs[here]);
                if row_ok && col_ok {
                    nash.push((i, j));
                }
            }
        }
        Ok(Self {
            rows,
            cols,
            cells: nash,
        })
    }

    pub fn cells(&self) -> &[(usize, usize)] {
        &self.cells
    }

    pub fn shape(&self) -> (usize, usize) {
        (self.rows, self.cols)
    }
}

#[cfg(test)]
mod exact_nash_tests {
    use super::*;

    #[test]
    fn prisoners_dilemma_has_only_mutual_defect() {
        let row = [-1, -3, 0, -2];
        let col = [-1, 0, -3, -2];
        let profile = PureNashProfile::enumerate(&row, &col, 2, 2).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(profile.cells(), &[(1, 1)]);
        assert_eq!(profile.shape(), (2, 2));
    }

    #[test]
    fn refuses_a_ragged_table() {
        assert_eq!(
            PureNashProfile::enumerate(&[1, 2, 3], &[1, 2, 3], 2, 2),
            Err(PureNashError::Shape)
        );
    }
}
