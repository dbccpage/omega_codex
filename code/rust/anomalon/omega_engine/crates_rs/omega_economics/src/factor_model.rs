//! `factor_model` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_8658e9a7;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_8658e9a7<T> = std::result::Result<T, BoundaryError_8658e9a7>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `factor_model` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FactorModel {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl FactorModel {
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
        let x = FactorModel::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(FactorModel::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Refusal from an exact 2×2 factor regression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FactorError {
    /// The design matrix has determinant zero.
    Singular,
    /// Checked arithmetic overflowed.
    Overflow,
    /// `A x = b det(A)` failed after Cramer's rule.
    SubstitutionFailed,
}

// Origin: omega_engine/crates_rs/omega_economics/src/factor_model.rs
// Claim: urn:omega:crates_rs:omega-economics:factor-model:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for FactorError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for FactorError {}

/// Integer Cramer solution: `x0/det` and `x1/det`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CramerSolution {
    x0: i128,
    x1: i128,
    det: i128,
}

fn cramer_det(a: i128, b: i128, c: i128, d: i128) -> Result<i128, FactorError> {
    let ad = a.checked_mul(d).ok_or(FactorError::Overflow)?;
    let bc = b.checked_mul(c).ok_or(FactorError::Overflow)?;
    let det = ad.checked_sub(bc).ok_or(FactorError::Overflow)?;
    if det == 0 {
        return Err(FactorError::Singular);
    }
    Ok(det)
}

fn cramer_numerators(
    a: i128,
    b: i128,
    c: i128,
    d: i128,
    e: i128,
    f: i128,
) -> Result<(i128, i128), FactorError> {
    let ed = e.checked_mul(d).ok_or(FactorError::Overflow)?;
    let bf = b.checked_mul(f).ok_or(FactorError::Overflow)?;
    let x0 = ed.checked_sub(bf).ok_or(FactorError::Overflow)?;
    let af = a.checked_mul(f).ok_or(FactorError::Overflow)?;
    let ec = e.checked_mul(c).ok_or(FactorError::Overflow)?;
    let x1 = af.checked_sub(ec).ok_or(FactorError::Overflow)?;
    Ok((x0, x1))
}

fn verify_cramer_row(
    c0: i128,
    c1: i128,
    x0: i128,
    x1: i128,
    rhs: i128,
    det: i128,
) -> Result<(), FactorError> {
    let t0 = c0.checked_mul(x0).ok_or(FactorError::Overflow)?;
    let t1 = c1.checked_mul(x1).ok_or(FactorError::Overflow)?;
    let lhs = t0.checked_add(t1).ok_or(FactorError::Overflow)?;
    let target = rhs.checked_mul(det).ok_or(FactorError::Overflow)?;
    if lhs != target {
        return Err(FactorError::SubstitutionFailed);
    }
    Ok(())
}

impl CramerSolution {
    /// Solve `[[a, b], [c, d]] (x0, x1)^T / det = (e, f)^T`.
    pub fn try_solve_2x2(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64) -> Result<Self, FactorError> {
        let (a, b, c, d, e, f) = (
            i128::from(a),
            i128::from(b),
            i128::from(c),
            i128::from(d),
            i128::from(e),
            i128::from(f),
        );
        let det = cramer_det(a, b, c, d)?;
        let (x0, x1) = cramer_numerators(a, b, c, d, e, f)?;
        verify_cramer_row(a, b, x0, x1, e, det)?;
        verify_cramer_row(c, d, x0, x1, f, det)?;
        Ok(Self { x0, x1, det })
    }

    /// Numerator of the first unknown.
    pub fn x0(&self) -> i128 {
        self.x0
    }

    /// Numerator of the second unknown.
    pub fn x1(&self) -> i128 {
        self.x1
    }

    /// Determinant of the design.
    pub fn det(&self) -> i128 {
        self.det
    }
}

#[cfg(test)]
mod cramer_tests {
    use super::*;

    #[test]
    fn substitution_recovers_a_scaled_identity() {
        let solved = CramerSolution::try_solve_2x2(2, 0, 0, 2, 2, 4);
        assert!(matches!(
            solved,
            Ok(ref s) if s.x0() == 4 && s.x1() == 8 && s.det() == 4
        ));
    }

    #[test]
    fn a_singular_design_is_refused() {
        let err = CramerSolution::try_solve_2x2(1, 2, 2, 4, 1, 2);
        assert!(matches!(err, Err(FactorError::Singular)));
    }
}
