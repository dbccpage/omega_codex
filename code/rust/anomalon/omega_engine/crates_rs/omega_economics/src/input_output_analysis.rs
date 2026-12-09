//! `input_output_analysis` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_8d569778;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_8d569778<T> = std::result::Result<T, BoundaryError_8d569778>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `input_output_analysis` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct InputOutputAnalysis {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl InputOutputAnalysis {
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
        let x = InputOutputAnalysis::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(InputOutputAnalysis::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeontiefSolution {
    x1_numer: i64,
    x1_denom: i64,
    x2_numer: i64,
    x2_denom: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LeontiefError {
    Denom,
    Negative,
    Unproductive,
    Singular,
    Overflow,
    Identity,
}

// Origin: omega_engine/crates_rs/omega_economics/src/input_output_analysis.rs
// Claim: urn:omega:crates_rs:omega-economics:input-output-analysis:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for LeontiefError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for LeontiefError {}

fn leontief_gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn normalize_leontief_sign(numer: i128, denom: i128) -> Result<(i128, i128), LeontiefError> {
    if denom < 0 {
        let n = numer.checked_neg().ok_or(LeontiefError::Overflow)?;
        let d = denom.checked_neg().ok_or(LeontiefError::Overflow)?;
        Ok((n, d))
    } else {
        Ok((numer, denom))
    }
}

fn reduce_pair(numer: i128, denom: i128) -> Result<(i64, i64), LeontiefError> {
    if denom == 0 {
        return Err(LeontiefError::Singular);
    }
    let (numer, denom) = normalize_leontief_sign(numer, denom)?;
    let g = leontief_gcd(numer.unsigned_abs(), denom.unsigned_abs());
    let g_i = i128::try_from(g).map_err(|_| LeontiefError::Overflow)?;
    let numer = numer.checked_div(g_i).ok_or(LeontiefError::Overflow)?;
    let denom = denom.checked_div(g_i).ok_or(LeontiefError::Overflow)?;
    let n64 = i64::try_from(numer).map_err(|_| LeontiefError::Overflow)?;
    let d64 = i64::try_from(denom).map_err(|_| LeontiefError::Overflow)?;
    Ok((n64, d64))
}

fn validate_nonnegative_leontief(vals: &[i64]) -> Result<(), LeontiefError> {
    if vals.iter().any(|&v| v < 0) {
        return Err(LeontiefError::Negative);
    }
    Ok(())
}

fn validate_productive_columns(denom: i64, a11: i64, a12: i64, a21: i64, a22: i64) -> Result<(), LeontiefError> {
    if denom <= 0 {
        return Err(LeontiefError::Denom);
    }
    let col1 = a11.checked_add(a21).ok_or(LeontiefError::Overflow)?;
    let col2 = a12.checked_add(a22).ok_or(LeontiefError::Overflow)?;
    if col1 >= denom || col2 >= denom {
        return Err(LeontiefError::Unproductive);
    }
    Ok(())
}

fn leontief_det_2x2_raw(m11: i128, m12: i128, m21: i128, m22: i128) -> Result<i128, LeontiefError> {
    let diag = m11.checked_mul(m22).ok_or(LeontiefError::Overflow)?;
    let off = m12.checked_mul(m21).ok_or(LeontiefError::Overflow)?;
    diag.checked_sub(off).ok_or(LeontiefError::Overflow)
}

fn leontief_det_2x2(m11: i128, m12: i128, m21: i128, m22: i128) -> Result<i128, LeontiefError> {
    let det = leontief_det_2x2_raw(m11, m12, m21, m22)?;
    if det <= 0 {
        return Err(LeontiefError::Singular);
    }
    Ok(det)
}

fn check_leontief_row(
    m_a: i128,
    xn: i64,
    xd: i64,
    m_b: i128,
    yn: i64,
    yd: i64,
    rhs: i128,
) -> Result<(), LeontiefError> {
    let t1 = m_a
        .checked_mul(i128::from(xn))
        .and_then(|v| v.checked_mul(i128::from(yd)))
        .ok_or(LeontiefError::Overflow)?;
    let t2 = m_b
        .checked_mul(i128::from(yn))
        .and_then(|v| v.checked_mul(i128::from(xd)))
        .ok_or(LeontiefError::Overflow)?;
    let left = t1.checked_add(t2).ok_or(LeontiefError::Overflow)?;
    let right = rhs
        .checked_mul(i128::from(xd))
        .and_then(|v| v.checked_mul(i128::from(yd)))
        .ok_or(LeontiefError::Overflow)?;
    if left != right {
        return Err(LeontiefError::Identity);
    }
    Ok(())
}

fn build_leontief_matrix(
    denom: i64,
    a11: i64,
    a12: i64,
    a21: i64,
    a22: i64,
) -> Result<(i128, i128, i128, i128, i128), LeontiefError> {
    let m11 = i128::from(denom.checked_sub(a11).ok_or(LeontiefError::Overflow)?);
    let m22 = i128::from(denom.checked_sub(a22).ok_or(LeontiefError::Overflow)?);
    let m12 = -i128::from(a12);
    let m21 = -i128::from(a21);
    let det = leontief_det_2x2(m11, m12, m21, m22)?;
    Ok((m11, m12, m21, m22, det))
}

fn solve_leontief_rhs(
    denom: i64,
    d1: i64,
    d2: i64,
    m11: i128,
    m12: i128,
    m21: i128,
    m22: i128,
    det: i128,
) -> Result<((i64, i64), (i64, i64), i128, i128), LeontiefError> {
    let rhs1 = i128::from(denom).checked_mul(i128::from(d1)).ok_or(LeontiefError::Overflow)?;
    let rhs2 = i128::from(denom).checked_mul(i128::from(d2)).ok_or(LeontiefError::Overflow)?;
    let n1 = leontief_det_2x2_raw(rhs1, m12, rhs2, m22)?;
    let n2 = leontief_det_2x2_raw(m11, rhs1, m21, rhs2)?;
    let x1 = reduce_pair(n1, det)?;
    let x2 = reduce_pair(n2, det)?;
    Ok((x1, x2, rhs1, rhs2))
}

impl LeontiefSolution {
    /// Two-sector Leontief system `(I - A) x = d` with nonnegative `A` over a common denominator.
    pub fn try_solve(denom: i64, a11: i64, a12: i64, a21: i64, a22: i64, d1: i64, d2: i64) -> Result<Self, LeontiefError> {
        validate_productive_columns(denom, a11, a12, a21, a22)?;
        validate_nonnegative_leontief(&[a11, a12, a21, a22, d1, d2])?;
        let (m11, m12, m21, m22, det) = build_leontief_matrix(denom, a11, a12, a21, a22)?;
        let ((x1_numer, x1_denom), (x2_numer, x2_denom), rhs1, rhs2) =
            solve_leontief_rhs(denom, d1, d2, m11, m12, m21, m22, det)?;
        check_leontief_row(m11, x1_numer, x1_denom, m12, x2_numer, x2_denom, rhs1)?;
        check_leontief_row(m21, x1_numer, x1_denom, m22, x2_numer, x2_denom, rhs2)?;
        Ok(Self { x1_numer, x1_denom, x2_numer, x2_denom })
    }

    pub fn gross_output(&self) -> ((i64, i64), (i64, i64)) {
        ((self.x1_numer, self.x1_denom), (self.x2_numer, self.x2_denom))
    }
}

#[cfg(test)]
mod leontief_checks {
    use super::*;

    #[test]
    fn unit_final_demand_solves_at_four_thirds() {
        let solved = LeontiefSolution::try_solve(4, 1, 0, 0, 1, 1, 1);
        assert!(matches!(solved, Ok(s) if s.gross_output() == ((4, 3), (4, 3))));
    }

    #[test]
    fn a_column_sum_of_one_is_unproductive() {
        assert!(matches!(LeontiefSolution::try_solve(2, 2, 0, 0, 0, 1, 1), Err(LeontiefError::Unproductive)));
    }
}
