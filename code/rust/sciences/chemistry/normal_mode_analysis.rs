//! `normal_mode_analysis` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_bdf5f572;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_bdf5f572<T> = std::result::Result<T, BoundaryError_bdf5f572>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `normal_mode_analysis` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct NormalModeAnalysis {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl NormalModeAnalysis {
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

// Origin: code/rust/src/sciences/chemistry/src/normal_mode_analysis.rs
// Claim: urn:omega:crates_rs:omega-chemistry:normal-mode-analysis:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = NormalModeAnalysis::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(NormalModeAnalysis::authority_fence().contains("AuthorityEffect None"));
    }
}

/// A symmetric integer Hessian and one certified null vector.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HessianNullMode {
    dimension: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModeError {
    Bound,
    Shape,
    Symmetry,
    NotNull { coordinate: usize, residual: i128 },
    Overflow,
}

impl std::fmt::Display for ModeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Bound => write!(f, "Hessian dimension must be in 1..=4"),
            Self::Shape => write!(f, "Hessian or probe has the wrong length"),
            Self::Symmetry => write!(f, "Hessian must be symmetric"),
            Self::NotNull { coordinate, residual } => {
                write!(f, "coordinate {coordinate} residual is {residual}")
            }
            Self::Overflow => write!(f, "checked Hessian product overflow"),
        }
    }
}

impl std::error::Error for ModeError {}

fn verify_hessian_symmetry(dimension: usize, hessian: &[i64]) -> Result<(), ModeError> {
    for row in 0..dimension {
        for col in 0..dimension {
            let left = hessian.get(row * dimension + col).ok_or(ModeError::Shape)?;
            let right = hessian.get(col * dimension + row).ok_or(ModeError::Shape)?;
            if left != right {
                return Err(ModeError::Symmetry);
            }
        }
    }
    Ok(())
}

fn verify_null_row(
    dimension: usize,
    row: usize,
    hessian: &[i64],
    mode: &[i64],
) -> Result<(), ModeError> {
    let mut residual = 0i128;
    for col in 0..dimension {
        let entry = i128::from(*hessian.get(row * dimension + col).ok_or(ModeError::Shape)?);
        let coord = i128::from(*mode.get(col).ok_or(ModeError::Shape)?);
        residual = residual
            .checked_add(entry.checked_mul(coord).ok_or(ModeError::Overflow)?)
            .ok_or(ModeError::Overflow)?;
    }
    if residual != 0 {
        return Err(ModeError::NotNull { coordinate: row, residual });
    }
    Ok(())
}

impl HessianNullMode {
    pub fn certify(dimension: usize, hessian: &[i64], mode: &[i64]) -> Result<Self, ModeError> {
        if !(1..=4).contains(&dimension) {
            return Err(ModeError::Bound);
        }
        let cells = dimension.checked_mul(dimension).ok_or(ModeError::Overflow)?;
        if hessian.len() != cells || mode.len() != dimension {
            return Err(ModeError::Shape);
        }
        verify_hessian_symmetry(dimension, hessian)?;
        for row in 0..dimension {
            verify_null_row(dimension, row, hessian, mode)?;
        }
        Ok(Self { dimension })
    }

    pub fn dimension(&self) -> usize {
        self.dimension
    }
}

#[cfg(test)]
mod exact_mode_tests {
    use super::*;

    #[test]
    fn the_all_ones_vector_is_null_for_a_graph_laplacian_edge() {
        let mode = HessianNullMode::certify(2, &[1, -1, -1, 1], &[1, 1]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(mode.dimension(), 2);
    }

    #[test]
    fn a_nonsymmetric_matrix_is_refused() {
        assert_eq!(
            HessianNullMode::certify(2, &[1, 2, 0, 1], &[0, 0]),
            Err(ModeError::Symmetry)
        );
    }
}
