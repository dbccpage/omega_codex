//! Finite signed tensor-network crossing kernel, exact rational rank/RREF, subset-DP contraction
//! cost certifier, constructive party pseudometrics, and guarded DER-193 width-3 compiler.
//!
//! Mirrors `lean4/Computation/SignedTensorCrossing.lean` and
//! `atlas/archive/007_computation_and_information/000_from_u0_to_computation/lean4/FromU0ToComputation/SignedTensorReframing.lean`.
//! Scope: finite exact checks and constructive rational certificates on the cases tested.
//! Nothing here bears on P versus NP (OWE-51), unconditional SAT runtimes, Lorentzian spacetime
//! geometry, or matter-geometry dynamics. Exact integer and `ExactRat` arithmetic only, zero floats.
//! New code.

use crate::ExactRat;
use std::fmt;

// ============================================================================
// 0. Fail-Closed Error Enum (Manual Display + Error; zero external derive crates)
// ============================================================================

/// Fail-closed error carrier for the finite signed tensor crossing kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SignedTensorCrossingError {
    InvalidBlock3(u8),
    DimensionMismatch { expected: usize, actual: usize },
    IndexOutOfBounds { index: usize, bound: usize },
    IntegerOverflow(&'static str),
    RationalArithmetic(&'static str),
    InvalidLowerBoundScope(&'static str),
    InvalidTensorFactor(&'static str),
    InvalidTensorNet(&'static str),
    InvalidContractionPlan(&'static str),
    InvalidContractionTree(&'static str),
    NodeCountExceedsSubsetDpLimit { num_nodes: usize, max_nodes: usize },
    InvalidMaskTrie(&'static str),
    InvalidCertificate(&'static str),
    UnsuppliedTerms { missing_term: String },
    PseudometricViolation(&'static str),
    MalformedPolynomial(&'static str),
    InvalidCnf(&'static str),
    InvalidBitEncoding(&'static str),
    IdentityVerificationFailed(&'static str),
}

impl fmt::Display for SignedTensorCrossingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidBlock3(v) => write!(f, "invalid 3-bit block index {v} (expected 0..8)"),
            Self::DimensionMismatch { expected, actual } => {
                write!(f, "dimension mismatch: expected {expected}, got {actual}")
            }
            Self::IndexOutOfBounds { index, bound } => {
                write!(f, "index {index} out of bounds for bound {bound}")
            }
            Self::IntegerOverflow(msg) => write!(f, "checked integer overflow refused: {msg}"),
            Self::RationalArithmetic(msg) => write!(f, "exact rational arithmetic refused: {msg}"),
            Self::InvalidLowerBoundScope(msg) => write!(f, "invalid lower-bound scope: {msg}"),
            Self::InvalidTensorFactor(msg) => write!(f, "invalid tensor factor: {msg}"),
            Self::InvalidTensorNet(msg) => write!(f, "invalid tensor network: {msg}"),
            Self::InvalidContractionPlan(msg) => write!(f, "invalid contraction plan: {msg}"),
            Self::InvalidContractionTree(msg) => write!(f, "invalid contraction tree: {msg}"),
            Self::NodeCountExceedsSubsetDpLimit { num_nodes, max_nodes } => {
                write!(f, "node count {num_nodes} exceeds subset-DP limit {max_nodes}")
            }
            Self::InvalidMaskTrie(msg) => write!(f, "invalid mask trie: {msg}"),
            Self::InvalidCertificate(msg) => write!(f, "certificate check refused: {msg}"),
            Self::UnsuppliedTerms { missing_term } => {
                write!(f, "required holds_on term not supplied: {missing_term}")
            }
            Self::PseudometricViolation(msg) => write!(f, "party pseudometric check refused: {msg}"),
            Self::MalformedPolynomial(msg) => write!(f, "malformed polynomial input: {msg}"),
            Self::InvalidCnf(msg) => write!(f, "invalid CNF input: {msg}"),
            Self::InvalidBitEncoding(msg) => write!(f, "invalid CNF bit encoding: {msg}"),
            Self::IdentityVerificationFailed(msg) => write!(f, "finite check failed: {msg}"),
        }
    }
}

impl std::error::Error for SignedTensorCrossingError {}

fn map_rat_err(err: &'static str) -> SignedTensorCrossingError {
    SignedTensorCrossingError::RationalArithmetic(err)
}

fn exact_rat_from_i128(n: i128) -> Result<ExactRat, SignedTensorCrossingError> {
    ExactRat::new(n, 1).map_err(map_rat_err)
}

// ============================================================================
// 1. Part 1 (`FI-04`, `FI-06`): 3-Bit Crossing, Octonion Sign & 4,096 Census
// ============================================================================

/// MSB-first 3-bit block in `0..8` (`idx = 4 * p1 + 2 * p2 + p3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Block3(u8);

impl Block3 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    pub fn try_new(idx: u8) -> Result<Self, SignedTensorCrossingError> {
        if idx < 8 {
            Ok(Self(idx))
        } else {
            Err(SignedTensorCrossingError::InvalidBlock3(idx))
        }
    }

    pub const fn from_bits(p1: bool, p2: bool, p3: bool) -> Self {
        let v = (if p1 { 4 } else { 0 }) + (if p2 { 2 } else { 0 }) + (if p3 { 1 } else { 0 });
        Self(v)
    }

    /// Mirrors Lean `natToBlock3`: values `0..7` map directly, `>= 7` maps to `7` (`111`).
    pub const fn from_nat_clamped(n: usize) -> Self {
        if n >= 7 {
            Self(7)
        } else {
            Self(n as u8)
        }
    }

    pub const fn to_bits(self) -> (bool, bool, bool) {
        ((self.0 & 4) != 0, (self.0 & 2) != 0, (self.0 & 1) != 0)
    }

    pub const fn index(self) -> usize {
        self.0 as usize
    }

    pub const fn as_u8(self) -> u8 {
        self.0
    }

    pub const fn xor(self, rhs: Self) -> Self {
        Self((self.0 ^ rhs.0) & 7)
    }

    pub const fn all() -> [Self; 8] {
        [
            Self(0),
            Self(1),
            Self(2),
            Self(3),
            Self(4),
            Self(5),
            Self(6),
            Self(7),
        ]
    }
}

/// Asymmetric 9-monomial octonion phase `phi3(p, q)` (`Eq. 27`).
pub const fn phi3(p: Block3, q: Block3) -> bool {
    let (p1, p2, p3) = p.to_bits();
    let (q1, q2, q3) = q.to_bits();
    (p1 & q1)
        ^ (p1 & q2)
        ^ (p1 & q3)
        ^ (p2 & q2)
        ^ (p2 & q3)
        ^ (p3 & q3)
        ^ (q1 & p2 & p3)
        ^ (p1 & q2 & p3)
        ^ (p1 & p2 & q3)
}

/// Sign factor `sigma3(p, q) = (-1)^phi3(p, q)` in `{-1, +1}`.
pub const fn sigma3(p: Block3, q: Block3) -> i64 {
    if phi3(p, q) {
        -1
    } else {
        1
    }
}

/// Mediator factor `psi3(k, p, q) = [p xor q == k] * sigma3(p, q)` in `{-1, 0, +1}`.
pub const fn psi3(k: Block3, p: Block3, q: Block3) -> i64 {
    if p.xor(q).as_u8() == k.as_u8() {
        sigma3(p, q)
    } else {
        0
    }
}

/// 3-bit crossing indicator `X(x, y, u, v) = [x == v][y == u]`.
pub const fn crossing3(x: Block3, y: Block3, u: Block3, v: Block3) -> i64 {
    if x.as_u8() == v.as_u8() && y.as_u8() == u.as_u8() {
        1
    } else {
        0
    }
}

/// Unsigned parity indicator `P(x, y, u, v) = [x xor y xor u xor v == 000]`.
pub const fn parity3(x: Block3, y: Block3, u: Block3, v: Block3) -> i64 {
    if x.xor(y).xor(u).xor(v).as_u8() == 0 {
        1
    } else {
        0
    }
}

/// Row-factored signed piece `R(x, y, u, v) = [x xor y xor u xor v == 000] * sigma3(x, y) * sigma3(v, u)`.
pub const fn piece_r(x: Block3, y: Block3, u: Block3, v: Block3) -> i64 {
    if x.xor(y).xor(u).xor(v).as_u8() == 0 {
        sigma3(x, y) * sigma3(v, u)
    } else {
        0
    }
}

/// Column-factored signed piece `C(x, y, u, v) = [x xor y xor u xor v == 000] * sigma3(x, u) * sigma3(v, y)`.
pub const fn piece_c(x: Block3, y: Block3, u: Block3, v: Block3) -> i64 {
    if x.xor(y).xor(u).xor(v).as_u8() == 0 {
        sigma3(x, u) * sigma3(v, y)
    } else {
        0
    }
}

/// Summary of the exhaustive `4,096`-input census on `Block3^4`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Crossing3CensusSummary {
    pub checked_inputs: usize,
    pub abs_failure_count: usize,
    pub canonical_abs_witness: (Block3, Block3, Block3, Block3),
    pub asymmetry_witness: (Block3, Block3),
    pub piece_r_histogram: (usize, usize, usize),
    pub piece_c_histogram: (usize, usize, usize),
    pub r_insufficiency_pair: ((Block3, Block3, Block3, Block3), (Block3, Block3, Block3, Block3)),
    pub c_insufficiency_pair: ((Block3, Block3, Block3, Block3), (Block3, Block3, Block3, Block3)),
    pub subtraction_at_origin: i64,
}

fn update_sign_histogram(hist: &mut (usize, usize, usize), val: i64) -> Result<(), SignedTensorCrossingError> {
    match val {
        -1 => hist.0 += 1,
        0 => hist.1 += 1,
        1 => hist.2 += 1,
        _ => {
            return Err(SignedTensorCrossingError::IdentityVerificationFailed(
                "piece value outside {-1, 0, +1}",
            ))
        }
    }
    Ok(())
}

fn check_single_quadruple(
    x: Block3,
    y: Block3,
    u: Block3,
    v: Block3,
    r_hist: &mut (usize, usize, usize),
    c_hist: &mut (usize, usize, usize),
) -> Result<bool, SignedTensorCrossingError> {
    let x_val = crossing3(x, y, u, v);
    let r_val = piece_r(x, y, u, v);
    let c_val = piece_c(x, y, u, v);
    let p_val = parity3(x, y, u, v);
    if 2 * x_val != r_val + c_val {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("2X != R + C"));
    }
    let psi_r: i64 = Block3::all().into_iter().map(|k| psi3(k, x, y) * psi3(k, v, u)).sum();
    let psi_c: i64 = Block3::all().into_iter().map(|k| psi3(k, x, u) * psi3(k, v, y)).sum();
    if r_val != psi_r || c_val != psi_c {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("psi3 inner sum mismatch"));
    }
    if r_val.abs() != p_val || c_val.abs() != p_val {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("abs piece != parity3"));
    }
    if (2 * x_val).rem_euclid(2) != 0 || (r_val + c_val).rem_euclid(2) != 0 {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("mod-2 residue nonzero"));
    }
    update_sign_histogram(r_hist, r_val)?;
    update_sign_histogram(c_hist, c_val)?;
    Ok(r_val.abs() + c_val.abs() != 2 * x_val)
}

/// Exhaustively checks `2X = R + C`, `psi3` inner sums, sign histograms, and qualification witnesses.
pub fn verify_crossing3_census() -> Result<Crossing3CensusSummary, SignedTensorCrossingError> {
    let mut checked_inputs = 0usize;
    let mut abs_failure_count = 0usize;
    let mut r_hist = (0usize, 0usize, 0usize);
    let mut c_hist = (0usize, 0usize, 0usize);

    for idx in 0..4096usize {
        let x = Block3((idx >> 9) as u8 & 7);
        let y = Block3((idx >> 6) as u8 & 7);
        let u = Block3((idx >> 3) as u8 & 7);
        let v = Block3(idx as u8 & 7);
        checked_inputs += 1;
        if check_single_quadruple(x, y, u, v, &mut r_hist, &mut c_hist)? {
            abs_failure_count += 1;
        }
    }

    let z = Block3::ZERO;
    let o = Block3::ONE;
    let p4 = Block3(4);
    let q2 = Block3(2);
    if sigma3(p4, q2) != -1 || sigma3(q2, p4) != 1 {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("sigma3(4,2) asymmetry check failed"));
    }
    if piece_r(z, z, o, o) != -1 || piece_c(z, z, o, o) != 1 || crossing3(z, z, o, o) != 0 {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("(0,0,1,1) abs witness failed"));
    }
    let r_pair = ((z, z, z, z), (z, o, z, o));
    let c_pair = ((z, z, z, z), (z, z, o, o));
    if piece_r(z, z, z, z) != piece_r(z, o, z, o) || crossing3(z, z, z, z) == crossing3(z, o, z, o) {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("R single-piece witness failed"));
    }
    if piece_c(z, z, z, z) != piece_c(z, z, o, o) || crossing3(z, z, z, z) == crossing3(z, z, o, o) {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("C single-piece witness failed"));
    }
    let sub_origin = piece_r(z, z, z, z) - piece_c(z, z, z, z);
    if sub_origin == 2 * crossing3(z, z, z, z) {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("subtraction rule unexpectedly matched"));
    }
    if checked_inputs != 4096 || abs_failure_count != 448 || r_hist != (224, 3584, 288) || c_hist != (224, 3584, 288) {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("unexpected census totals"));
    }

    Ok(Crossing3CensusSummary {
        checked_inputs,
        abs_failure_count,
        canonical_abs_witness: (z, z, o, o),
        asymmetry_witness: (p4, q2),
        piece_r_histogram: r_hist,
        piece_c_histogram: c_hist,
        r_insufficiency_pair: r_pair,
        c_insufficiency_pair: c_pair,
        subtraction_at_origin: sub_origin,
    })
}

fn find_f2_pivot(mat: &[Vec<bool>], start_row: usize, col: usize) -> Option<usize> {
    (start_row..mat.len()).find(|&r| mat[r][col])
}

fn xor_f2_target_rows(mat: &mut [Vec<bool>], pivot_row: usize, col: usize) {
    let pivot_copy = mat[pivot_row].clone();
    for (r, row_vec) in mat.iter_mut().enumerate() {
        if r != pivot_row && row_vec[col] {
            for (dst, &src) in row_vec.iter_mut().zip(pivot_copy.iter()) {
                *dst ^= src;
            }
        }
    }
}

/// Computes exact matrix rank over `F_2` via Gaussian elimination.
pub fn f2_rank(rows: usize, cols: usize, row_major_bits: &[bool]) -> Result<usize, SignedTensorCrossingError> {
    let expected = rows
        .checked_mul(cols)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("f2_rank dimensions"))?;
    if row_major_bits.len() != expected {
        return Err(SignedTensorCrossingError::DimensionMismatch {
            expected,
            actual: row_major_bits.len(),
        });
    }
    if rows == 0 || cols == 0 {
        return Ok(0);
    }
    let mut mat: Vec<Vec<bool>> = (0..rows)
        .map(|r| row_major_bits[r * cols..(r + 1) * cols].to_vec())
        .collect();
    let mut pivot_row = 0usize;
    for col in 0..cols {
        if pivot_row >= rows {
            break;
        }
        if let Some(found) = find_f2_pivot(&mat, pivot_row, col) {
            mat.swap(pivot_row, found);
            xor_f2_target_rows(&mut mat, pivot_row, col);
            pivot_row += 1;
        }
    }
    Ok(pivot_row)
}

/// Mandatory `(task, comparison_class, cost_measure)` scope triple (`AGENTS.md`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LowerBoundScope {
    pub task: String,
    pub comparison_class: String,
    pub cost_measure: String,
}

impl LowerBoundScope {
    pub fn validate(&self) -> Result<(), SignedTensorCrossingError> {
        if self.task.trim().is_empty() {
            return Err(SignedTensorCrossingError::InvalidLowerBoundScope("empty task"));
        }
        if self.comparison_class.trim().is_empty() {
            return Err(SignedTensorCrossingError::InvalidLowerBoundScope("empty comparison_class"));
        }
        if self.cost_measure.trim().is_empty() {
            return Err(SignedTensorCrossingError::InvalidLowerBoundScope("empty cost_measure"));
        }
        Ok(())
    }
}

/// Explicit scope triple for the nonnegative crossing rank-sum lower bound (`>= 64`).
pub fn nonneg_decomp_scope() -> LowerBoundScope {
    LowerBoundScope {
        task: "Exact positive-scale decomposition R' + C' = alpha * crossing3 on Block3^4 (alpha > 0)"
            .to_string(),
        comparison_class:
            "Entrywise nonnegative Q-valued 4-tensor pairs (R', C' >= 0) with row/column factorizations"
                .to_string(),
        cost_measure: "Directional factor-rank sum rRow + rCol over Q".to_string(),
    }
}

// ============================================================================
// 2. Part 2 (`FI-05`, `FI-07`): ExactRat RREF, Split Ranks & Lemma 2 Expansion
// ============================================================================

/// Matricization split axis for 4-tensors on `Block3^4` (or `(Fin 2^lam)^4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SplitAxis {
    /// `(x, y) | (u, v)` -> exact Q-ranks `(X = 64, R = 8, C = 64)`.
    Row,
    /// `(x, u) | (y, v)` -> exact Q-ranks `(X = 64, R = 64, C = 8)`.
    Col,
    /// `(x, v) | (y, u)` -> exact Q-ranks `(X = 1, R = 29, C = 29)`.
    Diag,
}

/// 3-bit 4-tensor selector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TensorKind3 {
    CrossingX,
    PieceR,
    PieceC,
    ParityP,
}

/// Dense row-major matrix over `ExactRat` for `L0` exact linear algebra.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExactRatMatrix {
    rows: usize,
    cols: usize,
    data: Vec<ExactRat>,
}

impl ExactRatMatrix {
    pub fn from_row_major(
        rows: usize,
        cols: usize,
        data: Vec<ExactRat>,
    ) -> Result<Self, SignedTensorCrossingError> {
        let expected = rows
            .checked_mul(cols)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("matrix shape overflow"))?;
        if data.len() != expected {
            return Err(SignedTensorCrossingError::DimensionMismatch {
                expected,
                actual: data.len(),
            });
        }
        Ok(Self { rows, cols, data })
    }

    pub fn try_from_fn<F>(rows: usize, cols: usize, mut f: F) -> Result<Self, SignedTensorCrossingError>
    where
        F: FnMut(usize, usize) -> Result<ExactRat, SignedTensorCrossingError>,
    {
        let cap = rows
            .checked_mul(cols)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("matrix shape overflow"))?;
        let mut data = Vec::with_capacity(cap);
        for r in 0..rows {
            for c in 0..cols {
                data.push(f(r, c)?);
            }
        }
        Ok(Self { rows, cols, data })
    }

    pub fn identity(dim: usize) -> Result<Self, SignedTensorCrossingError> {
        Self::try_from_fn(dim, dim, |r, c| {
            Ok(if r == c { ExactRat::one() } else { ExactRat::zero() })
        })
    }

    pub const fn shape(&self) -> (usize, usize) {
        (self.rows, self.cols)
    }

    pub const fn rows(&self) -> usize {
        self.rows
    }

    pub const fn cols(&self) -> usize {
        self.cols
    }

    pub fn as_slice(&self) -> &[ExactRat] {
        &self.data
    }

    pub fn get(&self, row: usize, col: usize) -> Result<ExactRat, SignedTensorCrossingError> {
        if row >= self.rows {
            return Err(SignedTensorCrossingError::IndexOutOfBounds {
                index: row,
                bound: self.rows,
            });
        }
        if col >= self.cols {
            return Err(SignedTensorCrossingError::IndexOutOfBounds {
                index: col,
                bound: self.cols,
            });
        }
        Ok(self.data[row * self.cols + col])
    }

    pub fn try_transpose(&self) -> Result<Self, SignedTensorCrossingError> {
        Self::try_from_fn(self.cols, self.rows, |r, c| self.get(c, r))
    }

    pub fn checked_mul(&self, rhs: &Self) -> Result<Self, SignedTensorCrossingError> {
        if self.cols != rhs.rows {
            return Err(SignedTensorCrossingError::DimensionMismatch {
                expected: self.cols,
                actual: rhs.rows,
            });
        }
        Self::try_from_fn(self.rows, rhs.cols, |r, c| dot_row_col(self, rhs, r, c))
    }
}

fn dot_row_col(
    lhs: &ExactRatMatrix,
    rhs: &ExactRatMatrix,
    row: usize,
    col: usize,
) -> Result<ExactRat, SignedTensorCrossingError> {
    let mut acc = ExactRat::zero();
    let row_offset = row * lhs.cols;
    for k in 0..lhs.cols {
        let a = lhs.data[row_offset + k];
        let b = rhs.data[k * rhs.cols + col];
        if a.num() != 0 && b.num() != 0 {
            let prod = a.checked_mul(b).map_err(map_rat_err)?;
            acc = acc.checked_add(prod).map_err(map_rat_err)?;
        }
    }
    Ok(acc)
}

/// Reduced row-echelon form witness over `ExactRat`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExactRatRankRref {
    pub rank: usize,
    pub rref: ExactRatMatrix,
    pub pivot_columns: Vec<usize>,
}

fn find_rat_pivot(rows_buf: &[Vec<ExactRat>], start_row: usize, col: usize) -> Option<usize> {
    (start_row..rows_buf.len()).find(|&r| rows_buf[r][col].num() != 0)
}

fn normalize_rat_row(row: &mut [ExactRat], col: usize) -> Result<(), SignedTensorCrossingError> {
    let pivot = row[col];
    for entry in row.iter_mut().skip(col) {
        if entry.num() != 0 {
            *entry = entry.checked_div(pivot).map_err(map_rat_err)?;
        }
    }
    Ok(())
}

fn eliminate_rat_column(
    rows_buf: &mut [Vec<ExactRat>],
    pivot_row: usize,
    col: usize,
) -> Result<(), SignedTensorCrossingError> {
    let pivot_copy = rows_buf[pivot_row].clone();
    for (r, target) in rows_buf.iter_mut().enumerate() {
        let factor = target[col];
        if r != pivot_row && factor.num() != 0 {
            target[col] = ExactRat::zero();
            for c in (col + 1)..target.len() {
                let pv = pivot_copy[c];
                if pv.num() != 0 {
                    let delta = factor.checked_mul(pv).map_err(map_rat_err)?;
                    target[c] = target[c].checked_sub(delta).map_err(map_rat_err)?;
                }
            }
        }
    }
    Ok(())
}

/// Computes exact `Q`-rank, RREF, and pivot columns over `ExactRat`.
pub fn exact_rat_rank_and_rref(
    matrix: &ExactRatMatrix,
) -> Result<ExactRatRankRref, SignedTensorCrossingError> {
    let (rows, cols) = matrix.shape();
    let mut rows_buf: Vec<Vec<ExactRat>> = (0..rows)
        .map(|r| matrix.data[r * cols..(r + 1) * cols].to_vec())
        .collect();
    let mut pivot_row = 0usize;
    let mut pivot_columns = Vec::new();

    for col in 0..cols {
        if pivot_row >= rows {
            break;
        }
        if let Some(found) = find_rat_pivot(&rows_buf, pivot_row, col) {
            rows_buf.swap(pivot_row, found);
            normalize_rat_row(&mut rows_buf[pivot_row], col)?;
            eliminate_rat_column(&mut rows_buf, pivot_row, col)?;
            pivot_columns.push(col);
            pivot_row += 1;
        }
    }

    let flat: Vec<ExactRat> = rows_buf.into_iter().flatten().collect();
    let rref = ExactRatMatrix::from_row_major(rows, cols, flat)?;
    Ok(ExactRatRankRref {
        rank: pivot_row,
        rref,
        pivot_columns,
    })
}

/// Computes the canonical right-kernel basis from an `ExactRatRankRref`.
pub fn exact_rat_kernel_basis(
    reduction: &ExactRatRankRref,
) -> Result<Vec<Vec<ExactRat>>, SignedTensorCrossingError> {
    let cols = reduction.rref.cols();
    let mut is_pivot = vec![false; cols];
    for &p in &reduction.pivot_columns {
        if p >= cols {
            return Err(SignedTensorCrossingError::IndexOutOfBounds { index: p, bound: cols });
        }
        is_pivot[p] = true;
    }
    let mut basis = Vec::new();
    for free_col in 0..cols {
        if is_pivot[free_col] {
            continue;
        }
        let mut vec = vec![ExactRat::zero(); cols];
        vec[free_col] = ExactRat::one();
        for (row_idx, &piv_col) in reduction.pivot_columns.iter().enumerate() {
            let coeff = reduction.rref.get(row_idx, free_col)?;
            vec[piv_col] = ExactRat::zero().checked_sub(coeff).map_err(map_rat_err)?;
        }
        basis.push(vec);
    }
    Ok(basis)
}

/// Bijection `Block3 x Block3 -> 0..64` (`8 * p + q`).
pub const fn pair64(p: Block3, q: Block3) -> usize {
    8 * p.index() + q.index()
}

/// Inverse bijection `0..64 -> (Block3, Block3)`.
pub fn unpair64(idx: usize) -> Result<(Block3, Block3), SignedTensorCrossingError> {
    if idx >= 64 {
        return Err(SignedTensorCrossingError::IndexOutOfBounds {
            index: idx,
            bound: 64,
        });
    }
    Ok((Block3((idx / 8) as u8), Block3((idx % 8) as u8)))
}

/// Coordinate swap `8 * (a % 8) + (a / 8)` on `0..64`.
pub fn swap_fin64(idx: usize) -> Result<usize, SignedTensorCrossingError> {
    let (p, q) = unpair64(idx)?;
    Ok(pair64(q, p))
}

fn eval_tensor_kind3(kind: TensorKind3, x: Block3, y: Block3, u: Block3, v: Block3) -> i64 {
    match kind {
        TensorKind3::CrossingX => crossing3(x, y, u, v),
        TensorKind3::PieceR => piece_r(x, y, u, v),
        TensorKind3::PieceC => piece_c(x, y, u, v),
        TensorKind3::ParityP => parity3(x, y, u, v),
    }
}

fn split_coords_from_row_col(axis: SplitAxis, row: usize, col: usize) -> (Block3, Block3, Block3, Block3) {
    let a = Block3((row / 8) as u8 & 7);
    let b = Block3((row % 8) as u8 & 7);
    let c = Block3((col / 8) as u8 & 7);
    let d = Block3((col % 8) as u8 & 7);
    match axis {
        SplitAxis::Row => (a, b, c, d),
        SplitAxis::Col => (a, c, b, d),
        SplitAxis::Diag => (a, c, d, b),
    }
}

/// Returns the `64 x 64` row-major integer matricization (`len = 4096`) under `axis`.
pub fn split_matrix_i64(kind: TensorKind3, axis: SplitAxis) -> Vec<i64> {
    let mut out = Vec::with_capacity(4096);
    for row in 0..64 {
        for col in 0..64 {
            let (x, y, u, v) = split_coords_from_row_col(axis, row, col);
            out.push(eval_tensor_kind3(kind, x, y, u, v));
        }
    }
    out
}

/// Returns the `64 x 64` `ExactRatMatrix` matricization under `axis`.
pub fn split_matrix_exact_rat(kind: TensorKind3, axis: SplitAxis) -> ExactRatMatrix {
    let data: Vec<ExactRat> = split_matrix_i64(kind, axis)
        .into_iter()
        .map(|v| ExactRat::from_int(i128::from(v)))
        .collect();
    ExactRatMatrix {
        rows: 64,
        cols: 64,
        data,
    }
}

/// Complete rank summary across `Row`, `Col`, `Diag`, unsigned parity, and `F_2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AllSplitRanks {
    pub row: (usize, usize, usize),
    pub col: (usize, usize, usize),
    pub diag: (usize, usize, usize),
    pub parity_q_ranks: (usize, usize, usize),
    pub mod2_row: (usize, usize, usize),
}

fn axis_rank_triple(axis: SplitAxis) -> Result<(usize, usize, usize), SignedTensorCrossingError> {
    let rx = exact_rat_rank_and_rref(&split_matrix_exact_rat(TensorKind3::CrossingX, axis))?.rank;
    let rr = exact_rat_rank_and_rref(&split_matrix_exact_rat(TensorKind3::PieceR, axis))?.rank;
    let rc = exact_rat_rank_and_rref(&split_matrix_exact_rat(TensorKind3::PieceC, axis))?.rank;
    Ok((rx, rr, rc))
}

/// Computes all 9 exact `Q`-ranks (`Row (64,8,64)`, `Col (64,64,8)`, `Diag (1,29,29)`),
/// plus the unsigned parity ranks `(8,8,8)` and mod-2 row ranks `(0,8,8)`.
pub fn compute_all_crossing3_split_ranks() -> Result<AllSplitRanks, SignedTensorCrossingError> {
    let row = axis_rank_triple(SplitAxis::Row)?;
    let col = axis_rank_triple(SplitAxis::Col)?;
    let diag = axis_rank_triple(SplitAxis::Diag)?;
    let pr = exact_rat_rank_and_rref(&split_matrix_exact_rat(TensorKind3::ParityP, SplitAxis::Row))?.rank;
    let pc = exact_rat_rank_and_rref(&split_matrix_exact_rat(TensorKind3::ParityP, SplitAxis::Col))?.rank;
    let pd = exact_rat_rank_and_rref(&split_matrix_exact_rat(TensorKind3::ParityP, SplitAxis::Diag))?.rank;

    let two_x_mod2: Vec<bool> = split_matrix_i64(TensorKind3::CrossingX, SplitAxis::Row)
        .into_iter()
        .map(|v| (2 * v).rem_euclid(2) == 1)
        .collect();
    let r_mod2: Vec<bool> = split_matrix_i64(TensorKind3::PieceR, SplitAxis::Row)
        .into_iter()
        .map(|v| v.rem_euclid(2) == 1)
        .collect();
    let c_mod2: Vec<bool> = split_matrix_i64(TensorKind3::PieceC, SplitAxis::Row)
        .into_iter()
        .map(|v| v.rem_euclid(2) == 1)
        .collect();
    let mod2_row = (
        f2_rank(64, 64, &two_x_mod2)?,
        f2_rank(64, 64, &r_mod2)?,
        f2_rank(64, 64, &c_mod2)?,
    );

    Ok(AllSplitRanks {
        row,
        col,
        diag,
        parity_q_ranks: (pr, pc, pd),
        mod2_row,
    })
}

/// Report produced by `check_nonneg_crossing_decomposition`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NonnegDecompReport {
    pub scope: LowerBoundScope,
    pub row_rank_r_prime: usize,
    pub col_rank_c_prime: usize,
    pub rank_sum: usize,
    pub lower_bound: usize,
}

fn matricize_4096_exact_rat(
    tensor_4096: &[ExactRat],
    axis: SplitAxis,
) -> Result<ExactRatMatrix, SignedTensorCrossingError> {
    if tensor_4096.len() != 4096 {
        return Err(SignedTensorCrossingError::DimensionMismatch {
            expected: 4096,
            actual: tensor_4096.len(),
        });
    }
    ExactRatMatrix::try_from_fn(64, 64, |row, col| {
        let (x, y, u, v) = split_coords_from_row_col(axis, row, col);
        let flat_idx = (((x.index() * 8 + y.index()) * 8) + u.index()) * 8 + v.index();
        Ok(tensor_4096[flat_idx])
    })
}

/// Verifies `R', C' >= 0` with `R' + C' = alpha * crossing3` (`alpha > 0`) and certifies
/// `rk_row(R') + rk_col(C') >= 64` (contrasted with signed `8 + 8 = 16`).
pub fn check_nonneg_crossing_decomposition(
    alpha: ExactRat,
    r_prime_4096: &[ExactRat],
    c_prime_4096: &[ExactRat],
) -> Result<NonnegDecompReport, SignedTensorCrossingError> {
    let scope = nonneg_decomp_scope();
    scope.validate()?;
    if alpha <= ExactRat::zero() {
        return Err(SignedTensorCrossingError::InvalidCertificate("alpha must be strictly positive"));
    }
    if r_prime_4096.len() != 4096 || c_prime_4096.len() != 4096 {
        return Err(SignedTensorCrossingError::DimensionMismatch {
            expected: 4096,
            actual: r_prime_4096.len().min(c_prime_4096.len()),
        });
    }
    let zero = ExactRat::zero();
    for idx in 0..4096usize {
        let x = Block3((idx >> 9) as u8 & 7);
        let y = Block3((idx >> 6) as u8 & 7);
        let u = Block3((idx >> 3) as u8 & 7);
        let v = Block3(idx as u8 & 7);
        let rp = r_prime_4096[idx];
        let cp = c_prime_4096[idx];
        if rp < zero || cp < zero {
            return Err(SignedTensorCrossingError::InvalidCertificate("negative entry in R' or C'"));
        }
        let sum = rp.checked_add(cp).map_err(map_rat_err)?;
        let target = if crossing3(x, y, u, v) == 1 { alpha } else { zero };
        if sum != target {
            return Err(SignedTensorCrossingError::InvalidCertificate("R' + C' != alpha * crossing3"));
        }
        if crossing3(x, y, u, v) == 0 && (rp != zero || cp != zero) {
            return Err(SignedTensorCrossingError::IdentityVerificationFailed(
                "support confinement violated off diagonal",
            ));
        }
    }
    let row_mat = matricize_4096_exact_rat(r_prime_4096, SplitAxis::Row)?;
    let col_mat = matricize_4096_exact_rat(c_prime_4096, SplitAxis::Col)?;
    let row_rank_r_prime = exact_rat_rank_and_rref(&row_mat)?.rank;
    let col_rank_c_prime = exact_rat_rank_and_rref(&col_mat)?.rank;
    let rank_sum = row_rank_r_prime
        .checked_add(col_rank_c_prime)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("rank sum"))?;
    if rank_sum < 64 {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("nonnegative rank sum < 64"));
    }
    Ok(NonnegDecompReport {
        scope,
        row_rank_r_prime,
        col_rank_c_prime,
        rank_sum,
        lower_bound: 64,
    })
}

/// Verifies the constructive right quasi-inverse `(2I_64 - R_sym)(6I_64 - R_sym) = 12 I_64`
/// establishing `rk_Q(pieceC_row) == 64` (`SignedTensorCrossing.lean:L1804`).
pub fn verify_piece_c_row_quasi_inverse() -> Result<(), SignedTensorCrossingError> {
    let m_row_c = split_matrix_i64(TensorKind3::PieceC, SplitAxis::Row);
    for a in 0..64usize {
        for b in 0..64usize {
            let mut quad_acc = 0i64;
            let mut perm_acc = 0i64;
            for z in 0..64usize {
                let r_sym_az = piece_r(
                    Block3((a / 8) as u8),
                    Block3((a % 8) as u8),
                    Block3((z % 8) as u8),
                    Block3((z / 8) as u8),
                );
                let r_sym_zb = piece_r(
                    Block3((z / 8) as u8),
                    Block3((z % 8) as u8),
                    Block3((b % 8) as u8),
                    Block3((b / 8) as u8),
                );
                let lhs = (if a == z { 2 } else { 0 }) - r_sym_az;
                let rhs = (if z == b { 6 } else { 0 }) - r_sym_zb;
                quad_acc += lhs * rhs;
                let swapped_z = swap_fin64(z)?;
                perm_acc += m_row_c[a * 64 + swapped_z] * rhs;
            }
            let expected = if a == b { 12 } else { 0 };
            if quad_acc != expected || perm_acc != expected {
                return Err(SignedTensorCrossingError::IdentityVerificationFailed(
                    "pieceC row quasi-inverse check failed",
                ));
            }
        }
    }
    Ok(())
}

/// Returns the `idx`-th representative pair `(0..29)` for the diagonal-split rank-29 basis
/// (`SignedTensorCrossing.lean:L1899`).
pub fn diag_basis_rep29(idx: usize) -> Result<(Block3, Block3), SignedTensorCrossingError> {
    if idx >= 29 {
        return Err(SignedTensorCrossingError::IndexOutOfBounds {
            index: idx,
            bound: 29,
        });
    }
    if idx == 0 {
        return Ok((Block3::ZERO, Block3::ZERO));
    }
    let k_val = (idx - 1) / 4 + 1;
    let r_val = (idx - 1) % 4;
    let a_idx = if k_val == 1 {
        2 * r_val
    } else if k_val <= 3 {
        if r_val < 2 {
            r_val
        } else {
            r_val + 2
        }
    } else {
        r_val
    };
    let a = Block3(a_idx as u8);
    let b = Block3((a_idx ^ k_val) as u8);
    Ok((a, b))
}

fn diag_basis_entry_i64(
    idx: usize,
    pair_col: usize,
    is_left: bool,
) -> Result<i64, SignedTensorCrossingError> {
    let (rep_a, rep_v) = diag_basis_rep29(idx)?;
    let (p, q) = unpair64(pair_col)?;
    if is_left {
        if idx == 0 {
            Ok(if p == q { 1 } else { 0 })
        } else if p == rep_a && q == rep_v {
            Ok(1)
        } else if p == rep_v && q == rep_a {
            Ok(-1)
        } else {
            Ok(0)
        }
    } else if idx == 0 {
        Ok(if p == q { 1 } else { 0 })
    } else {
        Ok(piece_r(rep_a, p, q, rep_v))
    }
}

/// Constructs the `29 x 64` left factor `L` (`L^T * R = M_{diag, R}`).
pub fn diag_basis_left29_matrix() -> Result<ExactRatMatrix, SignedTensorCrossingError> {
    ExactRatMatrix::try_from_fn(29, 64, |r, c| {
        Ok(ExactRat::from_int(i128::from(diag_basis_entry_i64(r, c, true)?)))
    })
}

/// Constructs the `29 x 64` right factor `R` (`L^T * R = M_{diag, R}`, `R * R^T = 8 * I_29`).
pub fn diag_basis_right29_matrix() -> Result<ExactRatMatrix, SignedTensorCrossingError> {
    ExactRatMatrix::try_from_fn(29, 64, |r, c| {
        Ok(ExactRat::from_int(i128::from(diag_basis_entry_i64(r, c, false)?)))
    })
}

/// Verifies both `L^T * R == M_{diag, R}` (`<= 29`) and `R * R^T == 8 * I_29` (`>= 29`).
pub fn verify_piece_r_diag_basis29() -> Result<(), SignedTensorCrossingError> {
    let left29 = diag_basis_left29_matrix()?;
    let right29 = diag_basis_right29_matrix()?;
    let left_t = left29.try_transpose()?;
    let recon = left_t.checked_mul(&right29)?;
    let target = split_matrix_exact_rat(TensorKind3::PieceR, SplitAxis::Diag);
    if recon != target {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed(
            "29-vector factorization L^T * R != M_{diag, R}",
        ));
    }
    let right_t = right29.try_transpose()?;
    let gram = right29.checked_mul(&right_t)?;
    for r in 0..29 {
        for c in 0..29 {
            let expected = if r == c {
                ExactRat::from_int(8)
            } else {
                ExactRat::zero()
            };
            if gram.get(r, c)? != expected {
                return Err(SignedTensorCrossingError::IdentityVerificationFailed(
                    "29-vector Gram matrix != 8 * I_29",
                ));
            }
        }
    }
    Ok(())
}

/// Number of 3-bit blocks `ceil(lam / 3) = (lam + 2) / 3` (`SignedTensorCrossing.numBlocks3`).
pub fn num_blocks3(lam: usize) -> Result<usize, SignedTensorCrossingError> {
    Ok(lam
        .checked_add(2)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("num_blocks3"))?
        / 3)
}

/// Right-zero-pads `bits` (of length `lam`) to `3 * num_blocks3(lam)` and slices into `Block3`s.
pub fn pad_cut_blocks3(lam: usize, bits: &[bool]) -> Result<Vec<Block3>, SignedTensorCrossingError> {
    if bits.len() != lam {
        return Err(SignedTensorCrossingError::DimensionMismatch {
            expected: lam,
            actual: bits.len(),
        });
    }
    let t = num_blocks3(lam)?;
    let mut out = Vec::with_capacity(t);
    for s in 0..t {
        let b0 = bits.get(3 * s).copied().unwrap_or(false);
        let b1 = bits.get(3 * s + 1).copied().unwrap_or(false);
        let b2 = bits.get(3 * s + 2).copied().unwrap_or(false);
        out.push(Block3::from_bits(b0, b1, b2));
    }
    Ok(out)
}

/// Exact binomial coefficient `binom(n, k)` via checked `u128` arithmetic.
pub fn binom_exact(n: usize, k: usize) -> Result<u128, SignedTensorCrossingError> {
    if k > n {
        return Ok(0);
    }
    let k_eff = k.min(n - k);
    let mut acc = 1u128;
    for step in 0..k_eff {
        let mul_term = (n - step) as u128;
        let div_term = (step + 1) as u128;
        acc = acc
            .checked_mul(mul_term)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("binom_exact"))?
            / div_term;
    }
    Ok(acc)
}

/// Expands `prod_{s=0..t-1} (r_vals[s] + T * c_vals[s])` into `[coeff_0, ..., coeff_t]`.
pub fn poly_expand_rc(r_vals: &[i64], c_vals: &[i64]) -> Result<Vec<i128>, SignedTensorCrossingError> {
    if r_vals.len() != c_vals.len() {
        return Err(SignedTensorCrossingError::DimensionMismatch {
            expected: r_vals.len(),
            actual: c_vals.len(),
        });
    }
    let t = r_vals.len();
    let mut coeffs = vec![0i128; t + 1];
    coeffs[0] = 1;
    for s in 0..t {
        let r = i128::from(r_vals[s]);
        let c = i128::from(c_vals[s]);
        for deg in (1..=s + 1).rev() {
            let term1 = r
                .checked_mul(coeffs[deg])
                .ok_or(SignedTensorCrossingError::IntegerOverflow("poly_expand_rc r*coeff"))?;
            let term2 = c
                .checked_mul(coeffs[deg - 1])
                .ok_or(SignedTensorCrossingError::IntegerOverflow("poly_expand_rc c*coeff"))?;
            coeffs[deg] = term1
                .checked_add(term2)
                .ok_or(SignedTensorCrossingError::IntegerOverflow("poly_expand_rc sum"))?;
        }
        coeffs[0] = coeffs[0]
            .checked_mul(r)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("poly_expand_rc deg0"))?;
    }
    Ok(coeffs)
}

/// Evaluates grouped piece `A_i` on `t` 3-bit blocks (`0 <= i <= t`).
pub fn piece_a_blocks(
    t: usize,
    i: usize,
    x: &[Block3],
    y: &[Block3],
    u: &[Block3],
    v: &[Block3],
) -> Result<i128, SignedTensorCrossingError> {
    if x.len() != t || y.len() != t || u.len() != t || v.len() != t {
        return Err(SignedTensorCrossingError::DimensionMismatch {
            expected: t,
            actual: x.len().min(y.len()).min(u.len()).min(v.len()),
        });
    }
    if i > t {
        return Ok(0);
    }
    let mut r_vals = Vec::with_capacity(t);
    let mut c_vals = Vec::with_capacity(t);
    for s in 0..t {
        r_vals.push(piece_r(x[s], y[s], u[s], v[s]));
        c_vals.push(piece_c(x[s], y[s], u[s], v[s]));
    }
    let coeffs = poly_expand_rc(&r_vals, &c_vals)?;
    Ok(coeffs[i])
}

/// Evaluates grouped piece `A_i` on `lam`-bit strings (`SignedTensorCrossing.pieceALambda`).
pub fn piece_a_lambda(
    lam: usize,
    i: usize,
    x: &[bool],
    y: &[bool],
    u: &[bool],
    v: &[bool],
) -> Result<i128, SignedTensorCrossingError> {
    let t = num_blocks3(lam)?;
    let xb = pad_cut_blocks3(lam, x)?;
    let yb = pad_cut_blocks3(lam, y)?;
    let ub = pad_cut_blocks3(lam, u)?;
    let vb = pad_cut_blocks3(lam, v)?;
    piece_a_blocks(t, i, &xb, &yb, &ub, &vb)
}

/// Row bit-factorization bound `min(2*lam, 4*t + 3*i)` (`Lemma 2`).
pub fn c_row_bits(lam: usize, i: usize) -> Result<usize, SignedTensorCrossingError> {
    let t = num_blocks3(lam)?;
    let two_lam = lam
        .checked_mul(2)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("c_row_bits 2*lam"))?;
    let rhs = t
        .checked_mul(4)
        .and_then(|a| i.checked_mul(3).and_then(|b| a.checked_add(b)))
        .ok_or(SignedTensorCrossingError::IntegerOverflow("c_row_bits 4t+3i"))?;
    Ok(two_lam.min(rhs))
}

/// Column bit-factorization bound `min(2*lam, 7*t - 3*i)` (`Lemma 2`).
pub fn c_col_bits(lam: usize, i: usize) -> Result<usize, SignedTensorCrossingError> {
    let t = num_blocks3(lam)?;
    let two_lam = lam
        .checked_mul(2)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("c_col_bits 2*lam"))?;
    let rhs = t
        .checked_mul(7)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("c_col_bits 7t"))?
        .saturating_sub(i.saturating_mul(3));
    Ok(two_lam.min(rhs))
}

/// Verifies `c_row_bits + c_col_bits <= 11 * t` and `<= (11 * lam) / 3 + 8` for all `i <= t`.
pub fn verify_c_row_col_bounds(lam: usize) -> Result<(), SignedTensorCrossingError> {
    let t = num_blocks3(lam)?;
    let cap_blocks = t
        .checked_mul(11)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("11*t"))?;
    let cap_lam = lam
        .checked_mul(11)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("11*lam"))?
        / 3
        + 8;
    for i in 0..=t {
        let cr = c_row_bits(lam, i)?;
        let cc = c_col_bits(lam, i)?;
        let sum = cr + cc;
        if sum > cap_blocks || sum > cap_lam {
            return Err(SignedTensorCrossingError::IdentityVerificationFailed(
                "Lemma 2 bit-exponent bound violated",
            ));
        }
    }
    Ok(())
}

fn mask_to_blocks3(lam: usize, mask: usize) -> Result<Vec<Block3>, SignedTensorCrossingError> {
    let t = num_blocks3(lam)?;
    let mut out = Vec::with_capacity(t);
    for s in 0..t {
        let b0 = (3 * s < lam) && (((mask >> (3 * s)) & 1) != 0);
        let b1 = (3 * s + 1 < lam) && (((mask >> (3 * s + 1)) & 1) != 0);
        let b2 = (3 * s + 2 < lam) && (((mask >> (3 * s + 2)) & 1) != 0);
        out.push(Block3::from_bits(b0, b1, b2));
    }
    Ok(out)
}

/// Constructs the `2^lam x 2^lam` XOR-coset block for `piece_a_lambda` (`axis` in `{Row, Col}`).
pub fn coset_block_lambda(
    lam: usize,
    i: usize,
    axis: SplitAxis,
    coset_mask: usize,
) -> Result<ExactRatMatrix, SignedTensorCrossingError> {
    if lam == 0 || lam > 6 {
        return Err(SignedTensorCrossingError::IndexOutOfBounds {
            index: lam,
            bound: 7,
        });
    }
    let dim = 1usize << lam;
    if coset_mask >= dim {
        return Err(SignedTensorCrossingError::IndexOutOfBounds {
            index: coset_mask,
            bound: dim,
        });
    }
    let t = num_blocks3(lam)?;
    let blocks_table: Vec<Vec<Block3>> = (0..dim)
        .map(|m| mask_to_blocks3(lam, m))
        .collect::<Result<Vec<_>, _>>()?;

    ExactRatMatrix::try_from_fn(dim, dim, |r_idx, c_idx| {
        let val = match axis {
            SplitAxis::Row => piece_a_blocks(
                t,
                i,
                &blocks_table[r_idx],
                &blocks_table[r_idx ^ coset_mask],
                &blocks_table[c_idx],
                &blocks_table[c_idx ^ coset_mask],
            )?,
            SplitAxis::Col => piece_a_blocks(
                t,
                i,
                &blocks_table[r_idx],
                &blocks_table[c_idx],
                &blocks_table[r_idx ^ coset_mask],
                &blocks_table[c_idx ^ coset_mask],
            )?,
            SplitAxis::Diag => {
                return Err(SignedTensorCrossingError::InvalidTensorFactor(
                    "coset_block_lambda supports Row and Col splits",
                ))
            }
        };
        exact_rat_from_i128(val)
    })
}

/// Constructs the `64 x 64` `(k1, k2)` parity-sector block at `lam = 6` (`t = 2`).
pub fn parity_sector_block_t2(
    i: usize,
    axis: SplitAxis,
    k1: Block3,
    k2: Block3,
) -> Result<ExactRatMatrix, SignedTensorCrossingError> {
    let (k10, k11, k12) = k1.to_bits();
    let (k20, k21, k22) = k2.to_bits();
    let coset_mask = (usize::from(k10))
        | (usize::from(k11) << 1)
        | (usize::from(k12) << 2)
        | (usize::from(k20) << 3)
        | (usize::from(k21) << 4)
        | (usize::from(k22) << 5);
    coset_block_lambda(6, i, axis, coset_mask)
}

fn check_off_coset_zero_exhaustive(lam: usize) -> Result<(), SignedTensorCrossingError> {
    let dim = 1usize << lam;
    let t = num_blocks3(lam)?;
    let blocks_table: Vec<Vec<Block3>> = (0..dim)
        .map(|m| mask_to_blocks3(lam, m))
        .collect::<Result<Vec<_>, _>>()?;
    for x in 0..dim {
        for y in 0..dim {
            for u in 0..dim {
                for v in 0..dim {
                    if (x ^ y) != (u ^ v) {
                        for i in 0..=t {
                            let val = piece_a_blocks(
                                t,
                                i,
                                &blocks_table[x],
                                &blocks_table[y],
                                &blocks_table[u],
                                &blocks_table[v],
                            )?;
                            if val != 0 {
                                return Err(SignedTensorCrossingError::IdentityVerificationFailed(
                                    "nonzero off-coset entry in piece_a_lambda",
                                ));
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// Computes exact `(row_ranks, col_ranks)` for `A_0..A_t` at `lam in 1..=6` via XOR-coset blocks,
/// verifying off-coset vanishing (`exhaustively` for `lam <= 3` and block-factor-wise for `lam <= 6`).
pub fn compute_lemma2_coset_ranks(
    lam: usize,
) -> Result<(Vec<usize>, Vec<usize>), SignedTensorCrossingError> {
    if lam == 0 || lam > 6 {
        return Err(SignedTensorCrossingError::IndexOutOfBounds {
            index: lam,
            bound: 7,
        });
    }
    if lam <= 3 {
        check_off_coset_zero_exhaustive(lam)?;
    } else {
        // Every factor piece_r / piece_c vanishes when x_s ^ y_s != u_s ^ v_s on block s;
        // verify this directly on all 4,096 3-bit quadruples so off-coset entries are identically 0.
        for idx in 0..4096usize {
            let x = Block3((idx >> 9) as u8 & 7);
            let y = Block3((idx >> 6) as u8 & 7);
            let u = Block3((idx >> 3) as u8 & 7);
            let v = Block3(idx as u8 & 7);
            if x.xor(y) != u.xor(v) && (piece_r(x, y, u, v) != 0 || piece_c(x, y, u, v) != 0) {
                return Err(SignedTensorCrossingError::IdentityVerificationFailed(
                    "block off-parity nonzero",
                ));
            }
        }
    }
    let t = num_blocks3(lam)?;
    let dim = 1usize << lam;
    let mut row_ranks = vec![0usize; t + 1];
    let mut col_ranks = vec![0usize; t + 1];
    for i in 0..=t {
        for coset in 0..dim {
            let rb = coset_block_lambda(lam, i, SplitAxis::Row, coset)?;
            let cb = coset_block_lambda(lam, i, SplitAxis::Col, coset)?;
            row_ranks[i] += exact_rat_rank_and_rref(&rb)?.rank;
            col_ranks[i] += exact_rat_rank_and_rref(&cb)?.rank;
        }
    }
    Ok((row_ranks, col_ranks))
}

/// Summary of the `lam = 6` (`t = 2`) Lemma 2 rank and bound profile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lemma2Lambda6Summary {
    pub lam: usize,
    pub num_blocks: usize,
    pub row_ranks: [usize; 3],
    pub col_ranks: [usize; 3],
    pub max_coeff_abs: [u64; 3],
    pub c_row: [usize; 3],
    pub c_col: [usize; 3],
}

/// Verifies `lam = 6` (`t = 2`) exact `Q`-ranks `[64, 960, 4096]` / `[4096, 960, 64]`,
/// coefficient bounds `|A_i| <= binom(2, i) <= 4`, `sum A_i == 4 * X_6`, and `c_row + c_col <= 22`.
pub fn verify_lemma2_lambda6_profile() -> Result<Lemma2Lambda6Summary, SignedTensorCrossingError> {
    verify_c_row_col_bounds(6)?;
    let (rr, cr) = compute_lemma2_coset_ranks(6)?;
    let mut max_abs = [0u64; 3];

    for coset in 0..64usize {
        let b0 = coset_block_lambda(6, 0, SplitAxis::Row, coset)?;
        let b1 = coset_block_lambda(6, 1, SplitAxis::Row, coset)?;
        let b2 = coset_block_lambda(6, 2, SplitAxis::Row, coset)?;
        for x in 0..64usize {
            for u in 0..64usize {
                let v0 = b0.get(x, u)?.num();
                let v1 = b1.get(x, u)?.num();
                let v2 = b2.get(x, u)?.num();
                max_abs[0] = max_abs[0].max(v0.unsigned_abs() as u64);
                max_abs[1] = max_abs[1].max(v1.unsigned_abs() as u64);
                max_abs[2] = max_abs[2].max(v2.unsigned_abs() as u64);
                let y = x ^ coset;
                let v = u ^ coset;
                let expected = if x == v && y == u { 4i128 } else { 0i128 };
                if v0 + v1 + v2 != expected {
                    return Err(SignedTensorCrossingError::IdentityVerificationFailed(
                        "sum A_i != 4 * X_6",
                    ));
                }
            }
        }
    }

    for (i, &m) in max_abs.iter().enumerate() {
        let bin = binom_exact(2, i)?;
        if u128::from(m) > bin || bin > 4 {
            return Err(SignedTensorCrossingError::IdentityVerificationFailed(
                "|A_i| exceeded binom(2, i)",
            ));
        }
    }

    let c_row = [c_row_bits(6, 0)?, c_row_bits(6, 1)?, c_row_bits(6, 2)?];
    let c_col = [c_col_bits(6, 0)?, c_col_bits(6, 1)?, c_col_bits(6, 2)?];
    Ok(Lemma2Lambda6Summary {
        lam: 6,
        num_blocks: 2,
        row_ranks: [rr[0], rr[1], rr[2]],
        col_ranks: [cr[0], cr[1], cr[2]],
        max_coeff_abs: max_abs,
        c_row,
        c_col,
    })
}

// ============================================================================
// 3. Part 3 (`FI-08`, `FI-09`, `FI-10`): Finite TensorNet, Ledger & Subset-DP
// ============================================================================

/// Dense integer tensor factor on a declared wire `scope` and per-wire `dims`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TensorFactor {
    pub scope: Vec<usize>,
    pub dims: Vec<usize>,
    pub values: Vec<i128>,
}

fn checked_product_usize(dims: &[usize]) -> Result<usize, SignedTensorCrossingError> {
    let mut prod = 1usize;
    for &d in dims {
        prod = prod
            .checked_mul(d)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("tensor factor size"))?;
    }
    Ok(prod)
}

impl TensorFactor {
    pub fn try_new(
        scope: Vec<usize>,
        dims: Vec<usize>,
        values: Vec<i128>,
    ) -> Result<Self, SignedTensorCrossingError> {
        if scope.len() != dims.len() {
            return Err(SignedTensorCrossingError::DimensionMismatch {
                expected: scope.len(),
                actual: dims.len(),
            });
        }
        let expected = checked_product_usize(&dims)?;
        if values.len() != expected {
            return Err(SignedTensorCrossingError::DimensionMismatch {
                expected,
                actual: values.len(),
            });
        }
        Ok(Self {
            scope,
            dims,
            values,
        })
    }

    pub fn eval(&self, assign: &[usize]) -> Result<i128, SignedTensorCrossingError> {
        if self.dims.contains(&0) {
            return Ok(0);
        }
        let mut flat = 0usize;
        for (&w, &d) in self.scope.iter().zip(self.dims.iter()) {
            let v = *assign.get(w).ok_or(SignedTensorCrossingError::IndexOutOfBounds {
                index: w,
                bound: assign.len(),
            })?;
            if v >= d {
                return Err(SignedTensorCrossingError::IndexOutOfBounds { index: v, bound: d });
            }
            flat = flat
                .checked_mul(d)
                .and_then(|p| p.checked_add(v))
                .ok_or(SignedTensorCrossingError::IntegerOverflow("factor index"))?;
        }
        Ok(self.values[flat])
    }
}

/// Finite tensor network over discrete wires `0..wire_dims.len()`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TensorNet {
    pub wire_dims: Vec<usize>,
    pub factors: Vec<TensorFactor>,
}

impl TensorNet {
    pub fn try_new(
        wire_dims: Vec<usize>,
        factors: Vec<TensorFactor>,
    ) -> Result<Self, SignedTensorCrossingError> {
        for f in &factors {
            if f.scope.len() != f.dims.len() {
                return Err(SignedTensorCrossingError::InvalidTensorFactor("scope/dims mismatch"));
            }
            for (&w, &d) in f.scope.iter().zip(f.dims.iter()) {
                let wd = *wire_dims
                    .get(w)
                    .ok_or(SignedTensorCrossingError::InvalidTensorNet("factor wire out of range"))?;
                if wd != d {
                    return Err(SignedTensorCrossingError::InvalidTensorNet("factor wire dim mismatch"));
                }
            }
            let expected = checked_product_usize(&f.dims)?;
            if f.values.len() != expected {
                return Err(SignedTensorCrossingError::InvalidTensorFactor("factor table size mismatch"));
            }
        }
        Ok(Self { wire_dims, factors })
    }
}

/// Read-once contraction plan expression (`SignedTensorCrossing.PlanExpr`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PlanExpr {
    Unit,
    Leaf(usize),
    Mul(Box<PlanExpr>, Box<PlanExpr>),
    SumWire(Box<PlanExpr>, usize),
}

fn lists_disjoint(a: &[usize], b: &[usize]) -> bool {
    a.iter().all(|x| !b.contains(x))
}

fn factors_avoid_wires(factors: &[TensorFactor], indices: &[usize], wires: &[usize]) -> bool {
    indices.iter().all(|&fi| {
        factors
            .get(fi)
            .is_some_and(|f| f.scope.iter().all(|w| !wires.contains(w)))
    })
}

fn plan_track(net: &TensorNet, plan: &PlanExpr) -> Option<(Vec<usize>, Vec<usize>)> {
    match plan {
        PlanExpr::Unit => Some((Vec::new(), Vec::new())),
        PlanExpr::Leaf(idx) => (*idx < net.factors.len()).then(|| (vec![*idx], Vec::new())),
        PlanExpr::Mul(e1, e2) => {
            let (mut c1, mut s1) = plan_track(net, e1)?;
            let (c2, s2) = plan_track(net, e2)?;
            if !lists_disjoint(&c1, &c2) || !lists_disjoint(&s1, &s2) {
                return None;
            }
            if !factors_avoid_wires(&net.factors, &c1, &s2)
                || !factors_avoid_wires(&net.factors, &c2, &s1)
            {
                return None;
            }
            c1.extend(c2);
            s1.extend(s2);
            Some((c1, s1))
        }
        PlanExpr::SumWire(sub, w) => {
            let (c, s) = plan_track(net, sub)?;
            if *w >= net.wire_dims.len() || s.contains(w) {
                return None;
            }
            let mut s_out = vec![*w];
            s_out.extend(s);
            Some((c, s_out))
        }
    }
}

/// Checks read-once factor coverage and complete wire marginalization (`checkCompleteContractionPlan`).
pub fn check_complete_contraction_plan(net: &TensorNet, plan: &PlanExpr) -> bool {
    let Some((covered, summed)) = plan_track(net, plan) else {
        return false;
    };
    (0..net.factors.len()).all(|i| covered.contains(&i))
        && (0..net.wire_dims.len()).all(|w| summed.contains(&w))
}

fn eval_net_rec(
    net: &TensorNet,
    wire_idx: usize,
    assign: &mut Vec<usize>,
) -> Result<i128, SignedTensorCrossingError> {
    if wire_idx == net.wire_dims.len() {
        let mut prod = 1i128;
        for f in &net.factors {
            let fv = f.eval(assign)?;
            prod = prod
                .checked_mul(fv)
                .ok_or(SignedTensorCrossingError::IntegerOverflow("eval_tensor_net product"))?;
        }
        return Ok(prod);
    }
    let dim = net.wire_dims[wire_idx];
    let mut acc = 0i128;
    for v in 0..dim {
        assign.push(v);
        let term = eval_net_rec(net, wire_idx + 1, assign)?;
        assign.pop();
        acc = acc
            .checked_add(term)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("eval_tensor_net sum"))?;
    }
    Ok(acc)
}

/// Evaluates the full contraction `sum_{assign} prod_f f(assign)` of `net`.
pub fn eval_tensor_net(net: &TensorNet) -> Result<i128, SignedTensorCrossingError> {
    let _validated = TensorNet::try_new(net.wire_dims.clone(), net.factors.clone())?;
    if net.wire_dims.contains(&0) {
        return Ok(0);
    }
    let mut assign = Vec::with_capacity(net.wire_dims.len());
    eval_net_rec(net, 0, &mut assign)
}

fn eval_plan_rec(
    net: &TensorNet,
    plan: &PlanExpr,
    assign: &mut [usize],
) -> Result<i128, SignedTensorCrossingError> {
    match plan {
        PlanExpr::Unit => Ok(1),
        PlanExpr::Leaf(idx) => {
            let factor = net
                .factors
                .get(*idx)
                .ok_or(SignedTensorCrossingError::InvalidContractionPlan("leaf out of bounds"))?;
            factor.eval(assign)
        }
        PlanExpr::Mul(lhs, rhs) => {
            let lv = eval_plan_rec(net, lhs, assign)?;
            if lv == 0 {
                return Ok(0);
            }
            let rv = eval_plan_rec(net, rhs, assign)?;
            lv.checked_mul(rv)
                .ok_or(SignedTensorCrossingError::IntegerOverflow("eval_plan mul"))
        }
        PlanExpr::SumWire(sub, w) => {
            let dim = *net
                .wire_dims
                .get(*w)
                .ok_or(SignedTensorCrossingError::InvalidContractionPlan("wire out of bounds"))?;
            let saved = assign[*w];
            let mut acc = 0i128;
            for v in 0..dim {
                assign[*w] = v;
                let term = eval_plan_rec(net, sub, assign)?;
                acc = acc
                    .checked_add(term)
                    .ok_or(SignedTensorCrossingError::IntegerOverflow("eval_plan sum"))?;
            }
            assign[*w] = saved;
            Ok(acc)
        }
    }
}

/// Evaluates `net` along a verified complete contraction `plan`.
pub fn eval_plan(net: &TensorNet, plan: &PlanExpr) -> Result<i128, SignedTensorCrossingError> {
    let _validated = TensorNet::try_new(net.wire_dims.clone(), net.factors.clone())?;
    if !check_complete_contraction_plan(net, plan) {
        return Err(SignedTensorCrossingError::InvalidContractionPlan(
            "plan is not a complete read-once contraction plan",
        ));
    }
    if net.wire_dims.contains(&0) {
        return Ok(0);
    }
    let mut assign = vec![0usize; net.wire_dims.len()];
    eval_plan_rec(net, plan, &mut assign)
}

fn make_4leg_factor<F>(
    wire_dims: &[usize],
    wx: usize,
    wy: usize,
    wu: usize,
    wv: usize,
    f: F,
) -> Result<TensorFactor, SignedTensorCrossingError>
where
    F: Fn(Block3, Block3, Block3, Block3) -> i64,
{
    let dims = vec![
        *wire_dims.get(wx).ok_or(SignedTensorCrossingError::InvalidTensorNet("wx out of bounds"))?,
        *wire_dims.get(wy).ok_or(SignedTensorCrossingError::InvalidTensorNet("wy out of bounds"))?,
        *wire_dims.get(wu).ok_or(SignedTensorCrossingError::InvalidTensorNet("wu out of bounds"))?,
        *wire_dims.get(wv).ok_or(SignedTensorCrossingError::InvalidTensorNet("wv out of bounds"))?,
    ];
    let mut values = Vec::with_capacity(checked_product_usize(&dims)?);
    for x in 0..dims[0] {
        for y in 0..dims[1] {
            for u in 0..dims[2] {
                for v in 0..dims[3] {
                    values.push(i128::from(f(
                        Block3::from_nat_clamped(x),
                        Block3::from_nat_clamped(y),
                        Block3::from_nat_clamped(u),
                        Block3::from_nat_clamped(v),
                    )));
                }
            }
        }
    }
    TensorFactor::try_new(vec![wx, wy, wu, wv], dims, values)
}

fn make_psi_factor(
    wire_dims: &[usize],
    wa: usize,
    wb: usize,
    wk: usize,
) -> Result<TensorFactor, SignedTensorCrossingError> {
    let dims = vec![
        *wire_dims.get(wa).ok_or(SignedTensorCrossingError::InvalidTensorNet("wa out of bounds"))?,
        *wire_dims.get(wb).ok_or(SignedTensorCrossingError::InvalidTensorNet("wb out of bounds"))?,
        *wire_dims.get(wk).ok_or(SignedTensorCrossingError::InvalidTensorNet("wk out of bounds"))?,
    ];
    let mut values = Vec::with_capacity(checked_product_usize(&dims)?);
    for a in 0..dims[0] {
        for b in 0..dims[1] {
            for k in 0..dims[2] {
                values.push(i128::from(psi3(
                    Block3::from_nat_clamped(k),
                    Block3::from_nat_clamped(a),
                    Block3::from_nat_clamped(b),
                )));
            }
        }
    }
    TensorFactor::try_new(vec![wa, wb, wk], dims, values)
}

/// Builds the unsplit surrounding tensor network (`unsplitCrossingNet`).
pub fn unsplit_crossing_net(
    wire_dims: &[usize],
    rest_factors: &[TensorFactor],
    crossings: &[(usize, usize, usize, usize)],
) -> Result<TensorNet, SignedTensorCrossingError> {
    let mut factors = Vec::with_capacity(crossings.len() + rest_factors.len());
    for &(wx, wy, wu, wv) in crossings {
        factors.push(make_4leg_factor(wire_dims, wx, wy, wu, wv, crossing3)?);
    }
    factors.extend_from_slice(rest_factors);
    TensorNet::try_new(wire_dims.to_vec(), factors)
}

/// Builds the 4-leg branch network for branch selector `sigma` (`false -> R`, `true -> C`).
pub fn branch_4leg_net(
    wire_dims: &[usize],
    rest_factors: &[TensorFactor],
    crossings: &[(usize, usize, usize, usize)],
    sigma: &[bool],
) -> Result<TensorNet, SignedTensorCrossingError> {
    let mut factors = Vec::with_capacity(crossings.len() + rest_factors.len());
    for (idx, &(wx, wy, wu, wv)) in crossings.iter().enumerate() {
        let use_c = sigma.get(idx).copied().unwrap_or(false);
        if use_c {
            factors.push(make_4leg_factor(wire_dims, wx, wy, wu, wv, piece_c)?);
        } else {
            factors.push(make_4leg_factor(wire_dims, wx, wy, wu, wv, piece_r)?);
        }
    }
    factors.extend_from_slice(rest_factors);
    TensorNet::try_new(wire_dims.to_vec(), factors)
}

/// Builds the mediator-factored branch network (`branchFactoredNet`, adding `k` 8-valued mediator wires).
pub fn branch_factored_net(
    wire_dims: &[usize],
    rest_factors: &[TensorFactor],
    crossings: &[(usize, usize, usize, usize)],
    sigma: &[bool],
) -> Result<TensorNet, SignedTensorCrossingError> {
    let base = wire_dims.len();
    let mut ext_dims = wire_dims.to_vec();
    ext_dims.extend(std::iter::repeat(8usize).take(crossings.len()));
    let mut factors = Vec::with_capacity(2 * crossings.len() + rest_factors.len());
    for (idx, &(wx, wy, wu, wv)) in crossings.iter().enumerate() {
        let wk = base + idx;
        let use_c = sigma.get(idx).copied().unwrap_or(false);
        if use_c {
            factors.push(make_psi_factor(&ext_dims, wx, wu, wk)?);
            factors.push(make_psi_factor(&ext_dims, wv, wy, wk)?);
        } else {
            factors.push(make_psi_factor(&ext_dims, wx, wy, wk)?);
            factors.push(make_psi_factor(&ext_dims, wv, wu, wk)?);
        }
    }
    factors.extend_from_slice(rest_factors);
    TensorNet::try_new(ext_dims, factors)
}

fn merge_unique_wires(dst: &mut Vec<usize>, src: &[usize], skip_wire: usize) {
    for &u in src {
        if u != skip_wire && !dst.contains(&u) {
            dst.push(u);
        }
    }
}

fn degree_of_wire(active: &[(PlanExpr, Vec<usize>)], wire: usize) -> usize {
    let mut scope = Vec::new();
    for (_, sc) in active {
        if sc.contains(&wire) {
            merge_unique_wires(&mut scope, sc, wire);
        }
    }
    scope.len()
}

fn eliminate_single_wire(
    active: Vec<(PlanExpr, Vec<usize>)>,
    wire: usize,
) -> Vec<(PlanExpr, Vec<usize>)> {
    let mut touching = Vec::new();
    let mut untouched = Vec::new();
    for item in active {
        if item.1.contains(&wire) {
            touching.push(item);
        } else {
            untouched.push(item);
        }
    }
    if touching.is_empty() {
        let (expr, sc) = untouched.pop().unwrap_or((PlanExpr::Unit, Vec::new()));
        untouched.push((PlanExpr::SumWire(Box::new(expr), wire), sc));
        return untouched;
    }
    let mut merged_scope = Vec::new();
    let mut iter = touching.into_iter();
    let (mut prod_expr, s0) = iter.next().unwrap_or((PlanExpr::Unit, Vec::new()));
    merge_unique_wires(&mut merged_scope, &s0, wire);
    for (expr, sc) in iter {
        prod_expr = PlanExpr::Mul(Box::new(prod_expr), Box::new(expr));
        merge_unique_wires(&mut merged_scope, &sc, wire);
    }
    untouched.push((PlanExpr::SumWire(Box::new(prod_expr), wire), merged_scope));
    untouched
}

/// Constructs a valid complete read-once contraction plan via min-degree bucket elimination.
pub fn greedy_factored_plan(net: &TensorNet) -> PlanExpr {
    let mut active: Vec<(PlanExpr, Vec<usize>)> = net
        .factors
        .iter()
        .enumerate()
        .map(|(fi, f)| (PlanExpr::Leaf(fi), f.scope.clone()))
        .collect();
    let mut remaining: Vec<usize> = (0..net.wire_dims.len()).collect();

    while !remaining.is_empty() {
        let mut best_pos = 0usize;
        let mut best_deg = degree_of_wire(&active, remaining[0]);
        for (pos, &cand) in remaining.iter().enumerate().skip(1) {
            let deg = degree_of_wire(&active, cand);
            if deg < best_deg {
                best_deg = deg;
                best_pos = pos;
            }
        }
        let wire = remaining.swap_remove(best_pos);
        active = eliminate_single_wire(active, wire);
    }

    let mut iter = active.into_iter();
    let Some((mut root, _)) = iter.next() else {
        return PlanExpr::Unit;
    };
    for (expr, _) in iter {
        root = PlanExpr::Mul(Box::new(root), Box::new(expr));
    }
    root
}

/// Verifies `2^k * eval_tensor_net(unsplit) == sum_{sigma in {R,C}^k} eval_plan(branch_sigma, plan_sigma)`.
pub fn verify_multi_crossing_preservation<F>(
    wire_dims: &[usize],
    rest_factors: &[TensorFactor],
    crossings: &[(usize, usize, usize, usize)],
    mut plan_fn: F,
) -> Result<(i128, i128), SignedTensorCrossingError>
where
    F: FnMut(&[bool], &TensorNet) -> PlanExpr,
{
    let k = crossings.len();
    if k > 20 {
        return Err(SignedTensorCrossingError::IntegerOverflow("too many crossings"));
    }
    let unsplit = unsplit_crossing_net(wire_dims, rest_factors, crossings)?;
    let z_unsplit = eval_tensor_net(&unsplit)?;
    let scale = 1i128
        .checked_shl(k as u32)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("2^k"))?;
    let lhs = scale
        .checked_mul(z_unsplit)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("2^k * Z"))?;

    let mut rhs = 0i128;
    for mask in 0..(1usize << k) {
        let sigma: Vec<bool> = (0..k).map(|b| ((mask >> b) & 1) != 0).collect();
        let b_net = branch_factored_net(wire_dims, rest_factors, crossings, &sigma)?;
        let b_plan = plan_fn(&sigma, &b_net);
        let val = eval_plan(&b_net, &b_plan)?;
        rhs = rhs
            .checked_add(val)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("branch sum"))?;
    }
    if lhs != rhs {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed(
            "2^k * Z != sum_sigma Z_sigma",
        ));
    }
    Ok((z_unsplit, rhs))
}

/// Concrete crossed-wire fixture (`2 * (-64,752) = -74,424 + (-55,080) = -129,504`).
pub fn concrete_crossed_network_fixture(
) -> Result<(TensorNet, TensorNet, TensorNet, PlanExpr, PlanExpr), SignedTensorCrossingError> {
    let w0 = TensorFactor::try_new(vec![0], vec![8], (0..8).map(|x| x + 1).collect())?;
    let w1 = TensorFactor::try_new(vec![1], vec![8], (0..8).map(|y| 2 * y - 5).collect())?;
    let w2 = TensorFactor::try_new(vec![2], vec![8], (0..8).map(|u| 4 - u).collect())?;
    let w3 = TensorFactor::try_new(vec![3], vec![8], (0..8).map(|v| v * v - 2).collect())?;
    let corners = vec![w0, w1, w2, w3];
    let dims = [8usize, 8, 8, 8];
    let crossings = [(0usize, 1, 2, 3)];

    let unsplit = unsplit_crossing_net(&dims, &corners, &crossings)?;
    let branch_r = branch_factored_net(&dims, &corners, &crossings, &[false])?;
    let branch_c = branch_factored_net(&dims, &corners, &crossings, &[true])?;

    let mul3 = |a: usize, b: usize, c: usize| {
        PlanExpr::Mul(
            Box::new(PlanExpr::Leaf(a)),
            Box::new(PlanExpr::Mul(
                Box::new(PlanExpr::Leaf(b)),
                Box::new(PlanExpr::Leaf(c)),
            )),
        )
    };
    let sum2 = |e: PlanExpr, w_a: usize, w_b: usize| {
        PlanExpr::SumWire(Box::new(PlanExpr::SumWire(Box::new(e), w_a)), w_b)
    };

    let plan_row = PlanExpr::SumWire(
        Box::new(PlanExpr::Mul(
            Box::new(sum2(mul3(0, 2, 3), 0, 1)),
            Box::new(sum2(mul3(1, 4, 5), 2, 3)),
        )),
        4,
    );
    let plan_col = PlanExpr::SumWire(
        Box::new(PlanExpr::Mul(
            Box::new(sum2(mul3(0, 2, 4), 0, 2)),
            Box::new(sum2(mul3(1, 3, 5), 1, 3)),
        )),
        4,
    );
    Ok((unsplit, branch_r, branch_c, plan_row, plan_col))
}

/// Weighted contraction graph edge (`SignedTensorCrossing.WEdge`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WEdge {
    pub u: usize,
    pub v: usize,
    pub dim: u128,
}

fn validate_contraction_edges(num_nodes: usize, edges: &[WEdge]) -> Result<(), SignedTensorCrossingError> {
    for e in edges {
        if e.u >= num_nodes || e.v >= num_nodes {
            return Err(SignedTensorCrossingError::IndexOutOfBounds {
                index: e.u.max(e.v),
                bound: num_nodes,
            });
        }
        if e.dim == 0 {
            return Err(SignedTensorCrossingError::InvalidContractionTree(
                "zero edge dimension",
            ));
        }
    }
    Ok(())
}

/// Pairwise binary contraction tree (`SignedTensorCrossing.ContractionTree`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContractionTree {
    Leaf(usize),
    Merge(Box<ContractionTree>, Box<ContractionTree>),
}

fn collect_tree_mask_vec(num_nodes: usize, tree: &ContractionTree) -> Option<Vec<bool>> {
    match tree {
        ContractionTree::Leaf(i) => {
            if *i >= num_nodes {
                return None;
            }
            let mut m = vec![false; num_nodes];
            m[*i] = true;
            Some(m)
        }
        ContractionTree::Merge(l, r) => {
            let ml = collect_tree_mask_vec(num_nodes, l)?;
            let mr = collect_tree_mask_vec(num_nodes, r)?;
            if (0..num_nodes).any(|i| ml[i] && mr[i]) {
                return None;
            }
            Some((0..num_nodes).map(|i| ml[i] || mr[i]).collect())
        }
    }
}

/// Checks whether `tree` is a disjoint complete binary partition of `0..num_nodes`.
pub fn valid_contraction_tree(num_nodes: usize, tree: &ContractionTree) -> bool {
    if num_nodes == 0 {
        return false;
    }
    collect_tree_mask_vec(num_nodes, tree).is_some_and(|m| m.into_iter().all(|b| b))
}

fn ext_dim_edges_vec(edges: &[WEdge], mask: &[bool]) -> Result<u128, SignedTensorCrossingError> {
    let mut prod = 1u128;
    for e in edges {
        let iu = mask.get(e.u).copied().unwrap_or(false);
        let iv = mask.get(e.v).copied().unwrap_or(false);
        if iu ^ iv {
            prod = prod
                .checked_mul(e.dim)
                .ok_or(SignedTensorCrossingError::IntegerOverflow("ext_dim overflow"))?;
        }
    }
    Ok(prod)
}

fn cross_dim_edges_vec(
    edges: &[WEdge],
    m1: &[bool],
    m2: &[bool],
) -> Result<u128, SignedTensorCrossingError> {
    let mut prod = 1u128;
    for e in edges {
        let u1 = m1.get(e.u).copied().unwrap_or(false);
        let v2 = m2.get(e.v).copied().unwrap_or(false);
        let v1 = m1.get(e.v).copied().unwrap_or(false);
        let u2 = m2.get(e.u).copied().unwrap_or(false);
        if (u1 && v2) || (v1 && u2) {
            prod = prod
                .checked_mul(e.dim)
                .ok_or(SignedTensorCrossingError::IntegerOverflow("cross_dim overflow"))?;
        }
    }
    Ok(prod)
}

fn tree_metrics_rec(
    num_nodes: usize,
    edges: &[WEdge],
    tree: &ContractionTree,
) -> Result<(Vec<bool>, u128, u128), SignedTensorCrossingError> {
    match tree {
        ContractionTree::Leaf(i) => {
            if *i >= num_nodes {
                return Err(SignedTensorCrossingError::InvalidContractionTree("leaf out of range"));
            }
            let mut m = vec![false; num_nodes];
            m[*i] = true;
            Ok((m, 0, 0))
        }
        ContractionTree::Merge(l, r) => {
            let (ml, ops_l, pk_l) = tree_metrics_rec(num_nodes, edges, l)?;
            let (mr, ops_r, pk_r) = tree_metrics_rec(num_nodes, edges, r)?;
            if (0..num_nodes).any(|i| ml[i] && mr[i]) {
                return Err(SignedTensorCrossingError::InvalidContractionTree(
                    "overlapping merge subtrees",
                ));
            }
            let mu: Vec<bool> = (0..num_nodes).map(|i| ml[i] || mr[i]).collect();
            let ext = ext_dim_edges_vec(edges, &mu)?;
            let cross = cross_dim_edges_vec(edges, &ml, &mr)?;
            let step_ops = ext
                .checked_mul(cross)
                .ok_or(SignedTensorCrossingError::IntegerOverflow("tree step ops"))?;
            let ops = ops_l
                .checked_add(ops_r)
                .and_then(|s| s.checked_add(step_ops))
                .ok_or(SignedTensorCrossingError::IntegerOverflow("tree total ops"))?;
            let pk = pk_l.max(pk_r).max(ext);
            Ok((mu, ops, pk))
        }
    }
}

/// Evaluates exact pairwise contraction arithmetic operations (`SignedTensorCrossing.treeOps`).
pub fn tree_ops(
    num_nodes: usize,
    edges: &[WEdge],
    tree: &ContractionTree,
) -> Result<u128, SignedTensorCrossingError> {
    validate_contraction_edges(num_nodes, edges)?;
    if !valid_contraction_tree(num_nodes, tree) {
        return Err(SignedTensorCrossingError::InvalidContractionTree("incomplete tree"));
    }
    Ok(tree_metrics_rec(num_nodes, edges, tree)?.1)
}

/// Evaluates exact peak intermediate tensor size (`SignedTensorCrossing.treePeak`).
pub fn tree_peak(
    num_nodes: usize,
    edges: &[WEdge],
    tree: &ContractionTree,
) -> Result<u128, SignedTensorCrossingError> {
    validate_contraction_edges(num_nodes, edges)?;
    if !valid_contraction_tree(num_nodes, tree) {
        return Err(SignedTensorCrossingError::InvalidContractionTree("incomplete tree"));
    }
    Ok(tree_metrics_rec(num_nodes, edges, tree)?.2)
}

/// 5-parameter resource ledger (`FI-09`, `SignedTensorCrossing.DecompCostLedger`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecompCostLedger {
    pub branch_count: u64,
    pub max_coeff_abs: u64,
    pub coeff_bits: u32,
    pub branch_arith_ops: u128,
    pub peak_memory_entries: u128,
    pub reconstruction_ops: u128,
}

impl DecompCostLedger {
    pub const fn new(
        branch_count: u64,
        max_coeff_abs: u64,
        branch_arith_ops: u128,
        peak_memory_entries: u128,
        reconstruction_ops: u128,
    ) -> Self {
        let coeff_bits = u64::BITS - max_coeff_abs.leading_zeros();
        Self {
            branch_count,
            max_coeff_abs,
            coeff_bits,
            branch_arith_ops,
            peak_memory_entries,
            reconstruction_ops,
        }
    }

    fn validate_signed_branch_costs(&self) -> Result<(), SignedTensorCrossingError> {
        if self.branch_count == 0 || self.max_coeff_abs == 0
            || self.coeff_bits != u64::BITS - self.max_coeff_abs.leading_zeros()
        {
            return Err(SignedTensorCrossingError::InvalidCertificate("invalid signed branch count or coefficient width"));
        }
        // The declared signed reconstruction charges one operation per branch.
        if self.reconstruction_ops != u128::from(self.branch_count) {
            return Err(SignedTensorCrossingError::InvalidCertificate("invalid signed reconstruction charge"));
        }
        Ok(())
    }

    pub fn total_arith_ops(&self) -> Result<u128, SignedTensorCrossingError> {
        self.branch_arith_ops
            .checked_add(self.reconstruction_ops)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("ledger total_arith_ops"))
    }
}

/// MSB-first compressed binary trie over `2^n` node-subset masks (`SignedTensorCrossing.MaskTrie`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MaskTrie {
    Const(u128),
    Branch {
        lo: u128,
        hi: u128,
        left: Box<MaskTrie>,
        right: Box<MaskTrie>,
    },
}

impl MaskTrie {
    pub const fn lo(&self) -> u128 {
        match self {
            Self::Const(v) => *v,
            Self::Branch { lo, .. } => *lo,
        }
    }

    pub const fn hi(&self) -> u128 {
        match self {
            Self::Const(v) => *v,
            Self::Branch { hi, .. } => *hi,
        }
    }

    pub fn left_child(&self) -> &Self {
        match self {
            Self::Const(_) => self,
            Self::Branch { left, .. } => left,
        }
    }

    pub fn right_child(&self) -> &Self {
        match self {
            Self::Const(_) => self,
            Self::Branch { right, .. } => right,
        }
    }
}

fn build_trie_rec(depth: usize, prefix_mask: usize, table: &[u128]) -> MaskTrie {
    if depth == 0 {
        return MaskTrie::Const(table[prefix_mask]);
    }
    let bit = depth - 1;
    let left = build_trie_rec(bit, prefix_mask, table);
    let right = build_trie_rec(bit, prefix_mask | (1usize << bit), table);
    if let (MaskTrie::Const(lv), MaskTrie::Const(rv)) = (&left, &right) {
        if lv == rv {
            return MaskTrie::Const(*lv);
        }
    }
    let lo = left.lo().min(right.lo());
    let hi = left.hi().max(right.hi());
    MaskTrie::Branch {
        lo,
        hi,
        left: Box::new(left),
        right: Box::new(right),
    }
}

/// Builds an MSB-first compressed `MaskTrie` from a `2^num_nodes` subset table.
pub fn build_mask_trie(num_nodes: usize, table: &[u128]) -> Result<MaskTrie, SignedTensorCrossingError> {
    if num_nodes > 20 {
        return Err(SignedTensorCrossingError::NodeCountExceedsSubsetDpLimit {
            num_nodes,
            max_nodes: 20,
        });
    }
    let expected = 1usize << num_nodes;
    if table.len() != expected {
        return Err(SignedTensorCrossingError::DimensionMismatch {
            expected,
            actual: table.len(),
        });
    }
    Ok(build_trie_rec(num_nodes, 0, table))
}

/// Evaluates `trieLookup` (`m.reverse()` from node `n - 1` down to node `0`).
pub fn trie_lookup(trie: &MaskTrie, mask_bits: &[bool]) -> u128 {
    let mut cur = trie;
    for &b in mask_bits.iter().rev() {
        cur = if b { cur.right_child() } else { cur.left_child() };
    }
    cur.lo()
}

/// Checks `validTrieBounds` (`SignedTensorCrossing.lean:L4440`).
pub fn valid_trie_bounds(trie: &MaskTrie, depth: usize) -> bool {
    match trie {
        MaskTrie::Const(_) => true,
        MaskTrie::Branch {
            lo,
            hi,
            left,
            right,
        } => {
            if depth == 0 {
                return false;
            }
            valid_trie_bounds(left, depth - 1)
                && valid_trie_bounds(right, depth - 1)
                && *lo <= left.lo()
                && *lo <= right.lo()
                && left.hi() <= *hi
                && right.hi() <= *hi
        }
    }
}

fn check_singletons_zero(num_nodes: usize, trie: &MaskTrie) -> bool {
    (0..num_nodes).all(|i| {
        let mut mask = vec![false; num_nodes];
        mask[i] = true;
        trie_lookup(trie, &mask) == 0
    })
}

#[allow(clippy::too_many_arguments)]
fn check_ops_rec(
    edges: &[WEdge],
    depth: usize,
    m1: &mut Vec<bool>,
    m2: &mut Vec<bool>,
    mu: &mut Vec<bool>,
    nz1: bool,
    nz2: bool,
    t1: &MaskTrie,
    t2: &MaskTrie,
    tu: &MaskTrie,
) -> Result<bool, SignedTensorCrossingError> {
    if depth == 0 {
        if !(nz1 && nz2) {
            return Ok(true);
        }
        // Notice Lean prepends `(b :: m1)`, so at depth 0 `m1` is in natural `0..n` order!
        m1.reverse();
        m2.reverse();
        mu.reverse();
        let ext = ext_dim_edges_vec(edges, mu);
        let cross = cross_dim_edges_vec(edges, m1, m2);
        m1.reverse();
        m2.reverse();
        mu.reverse();
        let step = ext?.checked_mul(cross?).ok_or(SignedTensorCrossingError::IntegerOverflow("ops_rec step"))?;
        let rhs = t1
            .lo()
            .checked_add(t2.lo())
            .and_then(|s| s.checked_add(step))
            .ok_or(SignedTensorCrossingError::IntegerOverflow("ops_rec rhs"))?;
        return Ok(tu.hi() <= rhs);
    }
    if nz1 && nz2 {
        let sum_lo = t1
            .lo()
            .checked_add(t2.lo())
            .ok_or(SignedTensorCrossingError::IntegerOverflow("ops_rec prune"))?;
        if tu.hi() <= sum_lo {
            return Ok(true);
        }
    }
    let next_d = depth - 1;

    m1.push(false);
    m2.push(false);
    mu.push(false);
    let ok00 = check_ops_rec(
        edges,
        next_d,
        m1,
        m2,
        mu,
        nz1,
        nz2,
        t1.left_child(),
        t2.left_child(),
        tu.left_child(),
    )?;
    m1.pop();
    m2.pop();
    mu.pop();
    if !ok00 {
        return Ok(false);
    }

    m1.push(true);
    m2.push(false);
    mu.push(true);
    let ok10 = check_ops_rec(
        edges,
        next_d,
        m1,
        m2,
        mu,
        true,
        nz2,
        t1.right_child(),
        t2.left_child(),
        tu.right_child(),
    )?;
    m1.pop();
    m2.pop();
    mu.pop();
    if !ok10 || (!nz1 && !nz2) {
        return Ok(ok10);
    }

    m1.push(false);
    m2.push(true);
    mu.push(true);
    let ok01 = check_ops_rec(
        edges,
        next_d,
        m1,
        m2,
        mu,
        nz1,
        true,
        t1.left_child(),
        t2.right_child(),
        tu.right_child(),
    )?;
    m1.pop();
    m2.pop();
    mu.pop();
    Ok(ok01)
}

/// Exact port of Lean `checkOpsTrie` (`SignedTensorCrossing.lean:L4509`).
pub fn check_ops_trie(
    num_nodes: usize,
    edges: &[WEdge],
    trie: &MaskTrie,
) -> Result<bool, SignedTensorCrossingError> {
    validate_contraction_edges(num_nodes, edges)?;
    if !valid_trie_bounds(trie, num_nodes) || !check_singletons_zero(num_nodes, trie) {
        return Ok(false);
    }
    let mut m1 = Vec::with_capacity(num_nodes);
    let mut m2 = Vec::with_capacity(num_nodes);
    let mut mu = Vec::with_capacity(num_nodes);
    check_ops_rec(edges, num_nodes, &mut m1, &mut m2, &mut mu, false, false, trie, trie, trie)
}

fn check_peak_rec(
    edges: &[WEdge],
    depth: usize,
    mu: &mut Vec<bool>,
    nz1: bool,
    nz2: bool,
    t1: &MaskTrie,
    t2: &MaskTrie,
    tu: &MaskTrie,
) -> Result<bool, SignedTensorCrossingError> {
    if depth == 0 {
        if !(nz1 && nz2) {
            return Ok(true);
        }
        mu.reverse();
        let ext = ext_dim_edges_vec(edges, mu);
        mu.reverse();
        let rhs = t1.lo().max(t2.lo()).max(ext?);
        return Ok(tu.hi() <= rhs);
    }
    if nz1 && nz2 && tu.hi() <= t1.lo().max(t2.lo()) {
        return Ok(true);
    }
    let next_d = depth - 1;

    mu.push(false);
    let ok00 = check_peak_rec(
        edges,
        next_d,
        mu,
        nz1,
        nz2,
        t1.left_child(),
        t2.left_child(),
        tu.left_child(),
    )?;
    mu.pop();
    if !ok00 {
        return Ok(false);
    }

    mu.push(true);
    let ok10 = check_peak_rec(
        edges,
        next_d,
        mu,
        true,
        nz2,
        t1.right_child(),
        t2.left_child(),
        tu.right_child(),
    )?;
    if !ok10 || (!nz1 && !nz2) {
        mu.pop();
        return Ok(ok10);
    }
    let ok01 = check_peak_rec(
        edges,
        next_d,
        mu,
        nz1,
        true,
        t1.left_child(),
        t2.right_child(),
        tu.right_child(),
    )?;
    mu.pop();
    Ok(ok01)
}

/// Exact port of Lean `checkPeakTrie` (`SignedTensorCrossing.lean:L4531`).
pub fn check_peak_trie(
    num_nodes: usize,
    edges: &[WEdge],
    trie: &MaskTrie,
) -> Result<bool, SignedTensorCrossingError> {
    validate_contraction_edges(num_nodes, edges)?;
    if !valid_trie_bounds(trie, num_nodes) || !check_singletons_zero(num_nodes, trie) {
        return Ok(false);
    }
    let mut mu = Vec::with_capacity(num_nodes);
    check_peak_rec(edges, num_nodes, &mut mu, false, false, trie, trie, trie)
}

/// Global subset-DP optimum and certified `MaskTrie` witnesses on `num_nodes`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubsetDpOptimum {
    pub num_nodes: usize,
    pub min_ops: u128,
    pub min_ops_tree: ContractionTree,
    pub min_peak: u128,
    pub min_peak_tree: ContractionTree,
    pub ops_trie: MaskTrie,
    pub peak_trie: MaskTrie,
}

fn precompute_subset_ext_and_internal(
    num_nodes: usize,
    edges: &[WEdge],
) -> Result<(Vec<u128>, Vec<u128>), SignedTensorCrossingError> {
    validate_contraction_edges(num_nodes, edges)?;
    let total_masks = 1usize << num_nodes;
    let mut ext = vec![1u128; total_masks];
    let mut internal = vec![1u128; total_masks];
    for mask in 1..total_masks {
        for e in edges {
            if e.u == e.v {
                continue;
            }
            let iu = ((mask >> e.u) & 1) != 0;
            let iv = ((mask >> e.v) & 1) != 0;
            if iu ^ iv {
                ext[mask] = ext[mask]
                    .checked_mul(e.dim)
                    .ok_or(SignedTensorCrossingError::IntegerOverflow("subset ext_dim"))?;
            } else if iu && iv {
                internal[mask] = internal[mask]
                    .checked_mul(e.dim)
                    .ok_or(SignedTensorCrossingError::IntegerOverflow("subset internal_dim"))?;
            }
        }
    }
    Ok((ext, internal))
}

fn reconstruct_dp_tree(mask: usize, split_choice: &[usize]) -> ContractionTree {
    if mask.count_ones() == 1 {
        return ContractionTree::Leaf(mask.trailing_zeros() as usize);
    }
    let left_mask = split_choice[mask];
    let right_mask = mask ^ left_mask;
    ContractionTree::Merge(
        Box::new(reconstruct_dp_tree(left_mask, split_choice)),
        Box::new(reconstruct_dp_tree(right_mask, split_choice)),
    )
}

/// Computes exact minimum contraction `ops` and `peak` over all `(2n - 3)!!` binary trees via `O(3^n / 2)` subset-DP.
pub fn subset_dp_min_contraction_cost(
    num_nodes: usize,
    edges: &[WEdge],
) -> Result<SubsetDpOptimum, SignedTensorCrossingError> {
    if num_nodes == 0 {
        return Err(SignedTensorCrossingError::InvalidContractionTree("num_nodes must be >= 1"));
    }
    if num_nodes > 16 {
        return Err(SignedTensorCrossingError::NodeCountExceedsSubsetDpLimit {
            num_nodes,
            max_nodes: 16,
        });
    }
    let (ext, internal) = precompute_subset_ext_and_internal(num_nodes, edges)?;
    let total_masks = 1usize << num_nodes;
    let mut dp_ops = vec![0u128; total_masks];
    let mut dp_peak = vec![0u128; total_masks];
    let mut ops_choice = vec![0usize; total_masks];
    let mut peak_choice = vec![0usize; total_masks];

    for mask in 1..total_masks {
        if mask.count_ones() <= 1 {
            continue;
        }
        let mut best_ops = u128::MAX;
        let mut best_ops_sub = 0usize;
        let mut best_peak = u128::MAX;
        let mut best_peak_sub = 0usize;
        let mut m1 = (mask - 1) & mask;
        while m1 > 0 {
            let m2 = mask ^ m1;
            if m1 < m2 {
                let denom = internal[m1]
                    .checked_mul(internal[m2])
                    .ok_or(SignedTensorCrossingError::IntegerOverflow("subset cross denom"))?;
                let cross = internal[mask] / denom;
                let step = ext[mask]
                    .checked_mul(cross)
                    .ok_or(SignedTensorCrossingError::IntegerOverflow("subset step ops"))?;
                let cand_ops = dp_ops[m1]
                    .checked_add(dp_ops[m2])
                    .and_then(|s| s.checked_add(step))
                    .ok_or(SignedTensorCrossingError::IntegerOverflow("subset cand ops"))?;
                if best_ops_sub == 0 || cand_ops < best_ops {
                    best_ops = cand_ops;
                    best_ops_sub = m1;
                }
                let cand_peak = dp_peak[m1].max(dp_peak[m2]).max(ext[mask]);
                if best_peak_sub == 0 || cand_peak < best_peak {
                    best_peak = cand_peak;
                    best_peak_sub = m1;
                }
            }
            m1 = (m1 - 1) & mask;
        }
        dp_ops[mask] = best_ops;
        ops_choice[mask] = best_ops_sub;
        dp_peak[mask] = best_peak;
        peak_choice[mask] = best_peak_sub;
    }

    let full = total_masks - 1;
    let min_ops_tree = reconstruct_dp_tree(full, &ops_choice);
    let min_peak_tree = reconstruct_dp_tree(full, &peak_choice);
    let ops_trie = build_mask_trie(num_nodes, &dp_ops)?;
    let peak_trie = build_mask_trie(num_nodes, &dp_peak)?;
    Ok(SubsetDpOptimum {
        num_nodes,
        min_ops: dp_ops[full],
        min_ops_tree,
        min_peak: dp_peak[full],
        min_peak_tree,
        ops_trie,
        peak_trie,
    })
}

fn enumerate_trees_for_mask(mask: usize) -> Vec<ContractionTree> {
    if mask.count_ones() == 1 {
        return vec![ContractionTree::Leaf(mask.trailing_zeros() as usize)];
    }
    let min_elem_bit = mask & mask.wrapping_neg();
    let rest = mask ^ min_elem_bit;
    let mut out = Vec::new();
    let mut sub = rest;
    loop {
        let left_mask = min_elem_bit | sub;
        let right_mask = mask ^ left_mask;
        if right_mask != 0 {
            let left_trees = enumerate_trees_for_mask(left_mask);
            let right_trees = enumerate_trees_for_mask(right_mask);
            for lt in &left_trees {
                for rt in &right_trees {
                    out.push(ContractionTree::Merge(
                        Box::new(lt.clone()),
                        Box::new(rt.clone()),
                    ));
                }
            }
        }
        if sub == 0 {
            break;
        }
        sub = (sub - 1) & rest;
    }
    out
}

/// Enumerates all `(2n - 3)!!` unordered binary contraction trees (`135,135` at `n = 8`, `945` at `n = 6`, `15` at `n = 4`).
pub fn enumerate_unordered_contraction_trees(
    num_nodes: usize,
) -> Result<Vec<ContractionTree>, SignedTensorCrossingError> {
    if num_nodes == 0 {
        return Err(SignedTensorCrossingError::InvalidContractionTree("num_nodes must be >= 1"));
    }
    if num_nodes > 8 {
        return Err(SignedTensorCrossingError::NodeCountExceedsSubsetDpLimit {
            num_nodes,
            max_nodes: 8,
        });
    }
    Ok(enumerate_trees_for_mask((1usize << num_nodes) - 1))
}

/// Unsplit 8-node `FramedCrossing8(d, dc, dd)` weighted edges (`SignedTensorCrossing.lean:L5046`).
pub fn framed_unsplit_edges(d: u64, dc: u64, dd: u64) -> Vec<WEdge> {
    let (d, dc, dd) = (u128::from(d), u128::from(dc), u128::from(dd));
    vec![
        WEdge { u: 0, v: 3, dim: 8 },
        WEdge { u: 1, v: 2, dim: 8 },
        WEdge { u: 0, v: 4, dim: d },
        WEdge { u: 1, v: 4, dim: d },
        WEdge { u: 2, v: 5, dim: d },
        WEdge { u: 3, v: 5, dim: d },
        WEdge { u: 0, v: 6, dim: d },
        WEdge { u: 2, v: 6, dim: d },
        WEdge { u: 1, v: 7, dim: d },
        WEdge { u: 3, v: 7, dim: d },
        WEdge { u: 4, v: 6, dim: dc },
        WEdge { u: 6, v: 5, dim: dc },
        WEdge { u: 5, v: 7, dim: dc },
        WEdge { u: 7, v: 4, dim: dc },
        WEdge { u: 4, v: 5, dim: dd },
        WEdge { u: 6, v: 7, dim: dd },
    ]
}

/// 10-node `R`-branch weighted edges (`SignedTensorCrossing.lean:L5053`).
pub fn framed_r_edges(d: u64, dc: u64, dd: u64) -> Vec<WEdge> {
    let (d, dc, dd) = (u128::from(d), u128::from(dc), u128::from(dd));
    vec![
        WEdge { u: 0, v: 8, dim: 8 },
        WEdge { u: 1, v: 8, dim: 8 },
        WEdge { u: 2, v: 9, dim: 8 },
        WEdge { u: 3, v: 9, dim: 8 },
        WEdge { u: 8, v: 9, dim: 8 },
        WEdge { u: 0, v: 4, dim: d },
        WEdge { u: 1, v: 4, dim: d },
        WEdge { u: 2, v: 5, dim: d },
        WEdge { u: 3, v: 5, dim: d },
        WEdge { u: 0, v: 6, dim: d },
        WEdge { u: 2, v: 6, dim: d },
        WEdge { u: 1, v: 7, dim: d },
        WEdge { u: 3, v: 7, dim: d },
        WEdge { u: 4, v: 6, dim: dc },
        WEdge { u: 6, v: 5, dim: dc },
        WEdge { u: 5, v: 7, dim: dc },
        WEdge { u: 7, v: 4, dim: dc },
        WEdge { u: 4, v: 5, dim: dd },
        WEdge { u: 6, v: 7, dim: dd },
    ]
}

/// 10-node `C`-branch weighted edges (`SignedTensorCrossing.lean:L5060`).
pub fn framed_c_edges(d: u64, dc: u64, dd: u64) -> Vec<WEdge> {
    let (d, dc, dd) = (u128::from(d), u128::from(dc), u128::from(dd));
    vec![
        WEdge { u: 0, v: 8, dim: 8 },
        WEdge { u: 2, v: 8, dim: 8 },
        WEdge { u: 1, v: 9, dim: 8 },
        WEdge { u: 3, v: 9, dim: 8 },
        WEdge { u: 8, v: 9, dim: 8 },
        WEdge { u: 0, v: 4, dim: d },
        WEdge { u: 1, v: 4, dim: d },
        WEdge { u: 2, v: 5, dim: d },
        WEdge { u: 3, v: 5, dim: d },
        WEdge { u: 0, v: 6, dim: d },
        WEdge { u: 2, v: 6, dim: d },
        WEdge { u: 1, v: 7, dim: d },
        WEdge { u: 3, v: 7, dim: d },
        WEdge { u: 4, v: 6, dim: dc },
        WEdge { u: 6, v: 5, dim: dc },
        WEdge { u: 5, v: 7, dim: dc },
        WEdge { u: 7, v: 4, dim: dc },
        WEdge { u: 4, v: 5, dim: dd },
        WEdge { u: 6, v: 7, dim: dd },
    ]
}

fn ct_leaf(i: usize) -> Box<ContractionTree> {
    Box::new(ContractionTree::Leaf(i))
}

fn ct_merge(l: Box<ContractionTree>, r: Box<ContractionTree>) -> Box<ContractionTree> {
    Box::new(ContractionTree::Merge(l, r))
}

/// Explicit 10-node `R`-branch schedule (`SignedTensorCrossing.framedTreeR`).
pub fn framed_tree_r() -> ContractionTree {
    *ct_merge(
        ct_merge(
            ct_leaf(3),
            ct_merge(
                ct_merge(ct_leaf(2), ct_leaf(5)),
                ct_merge(
                    ct_leaf(7),
                    ct_merge(
                        ct_leaf(6),
                        ct_merge(ct_merge(ct_leaf(1), ct_leaf(4)), ct_merge(ct_leaf(0), ct_leaf(8))),
                    ),
                ),
            ),
        ),
        ct_leaf(9),
    )
}

/// Explicit 10-node `C`-branch schedule (`SignedTensorCrossing.framedTreeC`).
pub fn framed_tree_c() -> ContractionTree {
    *ct_merge(
        ct_merge(
            ct_leaf(3),
            ct_merge(
                ct_merge(ct_leaf(1), ct_leaf(7)),
                ct_merge(
                    ct_leaf(5),
                    ct_merge(
                        ct_leaf(4),
                        ct_merge(ct_merge(ct_leaf(2), ct_leaf(6)), ct_merge(ct_leaf(0), ct_leaf(8))),
                    ),
                ),
            ),
        ),
        ct_leaf(9),
    )
}

/// Optimal 8-node unsplit arithmetic tree for `FramedCrossing8(64, 2, 4)` (`2,751,496,192` ops).
pub fn framed64_unsplit_opt_tree() -> ContractionTree {
    *ct_merge(
        ct_leaf(3),
        ct_merge(
            ct_merge(
                ct_leaf(5),
                ct_merge(
                    ct_leaf(2),
                    ct_merge(
                        ct_leaf(1),
                        ct_merge(ct_merge(ct_leaf(0), ct_leaf(4)), ct_leaf(6)),
                    ),
                ),
            ),
            ct_leaf(7),
        ),
    )
}

/// Optimal 8-node unsplit peak-memory tree for `FramedCrossing8(64, 2, 4)` (`4,194,304` peak).
pub fn framed64_unsplit_peak_tree() -> ContractionTree {
    *ct_merge(
        ct_merge(
            ct_merge(ct_leaf(3), ct_leaf(5)),
            ct_merge(
                ct_merge(ct_leaf(1), ct_merge(ct_leaf(0), ct_leaf(4))),
                ct_merge(ct_leaf(2), ct_leaf(6)),
            ),
        ),
        ct_leaf(7),
    )
}

/// Computes `framedSignedLedger(d, dc, dd)` (`branch_count = 2, reconstruction_ops = 2`).
pub fn framed_signed_ledger(
    d: u64,
    dc: u64,
    dd: u64,
) -> Result<DecompCostLedger, SignedTensorCrossingError> {
    let re = framed_r_edges(d, dc, dd);
    let ce = framed_c_edges(d, dc, dd);
    let tr = framed_tree_r();
    let tc = framed_tree_c();
    let ops_r = tree_ops(10, &re, &tr)?;
    let ops_c = tree_ops(10, &ce, &tc)?;
    let pk_r = tree_peak(10, &re, &tr)?;
    let pk_c = tree_peak(10, &ce, &tc)?;
    let branch_ops = ops_r
        .checked_add(ops_c)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("framed branch ops"))?;
    Ok(DecompCostLedger::new(2, 1, branch_ops, pk_r.max(pk_c), 2))
}

/// Unsplit `2 * (k + 1)`-node `Ladder2x(k+1)` edges (`D = 2, Q = 8`, `SignedTensorCrossing.lean:L5189`).
pub fn ladder_unsplit_edges(k: usize) -> Vec<WEdge> {
    let mut edges = vec![WEdge { u: 0, v: 1, dim: 2 }];
    for j in 0..k {
        edges.push(WEdge {
            u: 2 * (j + 1),
            v: 2 * (j + 1) + 1,
            dim: 2,
        });
        edges.push(WEdge {
            u: 2 * j,
            v: 2 * (j + 1),
            dim: 2,
        });
        edges.push(WEdge {
            u: 2 * j + 1,
            v: 2 * (j + 1) + 1,
            dim: 2,
        });
        edges.push(WEdge {
            u: 2 * j,
            v: 2 * (j + 1) + 1,
            dim: 8,
        });
        edges.push(WEdge {
            u: 2 * (j + 1),
            v: 2 * j + 1,
            dim: 8,
        });
    }
    edges
}

/// Mirrors `ladderBranchEdges`: emit the rungs for `k` and one cell for each supplied bit.
/// A branch of `Ladder2x(k+1)` has `sigma.len() == k` and `4 * k + 2` nodes.
pub fn ladder_branch_edges(k: usize, sigma: &[bool]) -> Vec<WEdge> {
    let med_base = 2 * (k + 1);
    let mut edges: Vec<WEdge> = (0..=k)
        .map(|j| WEdge {
            u: 2 * j,
            v: 2 * j + 1,
            dim: 2,
        })
        .collect();
    for (j, &use_c) in sigma.iter().enumerate() {
        let m1 = med_base + 2 * j;
        let m2 = med_base + 2 * j + 1;
        edges.push(WEdge {
            u: 2 * j,
            v: 2 * (j + 1),
            dim: 2,
        });
        edges.push(WEdge {
            u: 2 * j + 1,
            v: 2 * (j + 1) + 1,
            dim: 2,
        });
        if !use_c {
            edges.push(WEdge { u: 2 * j, v: m1, dim: 8 });
            edges.push(WEdge { u: 2 * (j + 1), v: m1, dim: 8 });
            edges.push(WEdge { u: 2 * j + 1, v: m2, dim: 8 });
            edges.push(WEdge { u: 2 * (j + 1) + 1, v: m2, dim: 8 });
        } else {
            edges.push(WEdge { u: 2 * j, v: m1, dim: 8 });
            edges.push(WEdge { u: 2 * j + 1, v: m1, dim: 8 });
            edges.push(WEdge { u: 2 * (j + 1), v: m2, dim: 8 });
            edges.push(WEdge { u: 2 * (j + 1) + 1, v: m2, dim: 8 });
        }
        edges.push(WEdge { u: m1, v: m2, dim: 8 });
    }
    edges
}

/// Optimal 4-node unsplit tree for `Ladder2x2` (`272` ops, `16` peak).
pub fn ladder1_unsplit_tree() -> ContractionTree {
    *ct_merge(ct_merge(ct_leaf(1), ct_leaf(2)), ct_merge(ct_leaf(0), ct_leaf(3)))
}

/// Optimal 6-node `R`-branch tree for `Ladder2x2` (`5,152` ops, `256` peak).
pub fn ladder1_tree_r() -> ContractionTree {
    *ct_merge(
        ct_merge(ct_merge(ct_leaf(0), ct_leaf(2)), ct_leaf(4)),
        ct_merge(ct_merge(ct_leaf(1), ct_leaf(3)), ct_leaf(5)),
    )
}

/// Optimal 6-node `C`-branch tree for `Ladder2x2` (`5,152` ops, `256` peak).
pub fn ladder1_tree_c() -> ContractionTree {
    *ct_merge(
        ct_merge(ct_merge(ct_leaf(0), ct_leaf(1)), ct_leaf(4)),
        ct_merge(ct_merge(ct_leaf(2), ct_leaf(3)), ct_leaf(5)),
    )
}

/// Optimal 6-node unsplit tree for `Ladder2x3` (`6,176` ops, `256` peak).
pub fn ladder2_unsplit_tree() -> ContractionTree {
    *ct_merge(
        ct_merge(
            ct_merge(ct_leaf(1), ct_leaf(2)),
            ct_merge(ct_merge(ct_leaf(0), ct_leaf(3)), ct_leaf(4)),
        ),
        ct_leaf(5),
    )
}

/// Optimal 8-node unsplit tree for `Ladder2x4` (`16,416` ops, `256` peak).
pub fn ladder3_unsplit_tree() -> ContractionTree {
    *ct_merge(
        ct_merge(
            ct_leaf(4),
            ct_merge(
                ct_merge(ct_merge(ct_leaf(1), ct_leaf(2)), ct_merge(ct_leaf(0), ct_leaf(3))),
                ct_merge(ct_leaf(5), ct_leaf(6)),
            ),
        ),
        ct_leaf(7),
    )
}

/// Computes the exact subset-DP optimal signed ledger across all `2^k` branches of `Ladder2x(k+1)` (`k = 1..=3`).
pub fn ladder_signed_min_ledger(k: usize) -> Result<DecompCostLedger, SignedTensorCrossingError> {
    if k == 0 || k > 3 {
        return Err(SignedTensorCrossingError::IndexOutOfBounds { index: k, bound: 4 });
    }
    let n_branch = 4 * k + 2;
    let branch_count = 1u64 << k;
    let mut branch_arith_ops = 0u128;
    let mut peak_memory_entries = 0u128;
    for mask in 0..(1usize << k) {
        let sigma: Vec<bool> = (0..k).map(|b| ((mask >> b) & 1) != 0).collect();
        let edges = ladder_branch_edges(k, &sigma);
        let opt = subset_dp_min_contraction_cost(n_branch, &edges)?;
        branch_arith_ops = branch_arith_ops
            .checked_add(opt.min_ops)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("ladder branch ops"))?;
        peak_memory_entries = peak_memory_entries.max(opt.min_peak);
    }
    Ok(DecompCostLedger::new(
        branch_count,
        1,
        branch_arith_ops,
        peak_memory_entries,
        u128::from(branch_count),
    ))
}

/// Cell-by-cell unsplit contraction cost for `k` independent `FramedCrossing8(64,2,4)` cells in series.
pub fn series_cells_unsplit_ops(k: u64) -> Result<u128, SignedTensorCrossingError> {
    let k128 = u128::from(k);
    k128.checked_mul(2_751_496_192u128)
        .and_then(|p| p.checked_add(k128.saturating_sub(1)))
        .ok_or(SignedTensorCrossingError::IntegerOverflow("series_cells_unsplit_ops"))
}

/// Naive global `2^k`-branch expansion ledger for `SeriesCells(k)` (`loses for all k >= 2`).
pub fn series_cells_global_signed_ledger(
    k: u32,
) -> Result<DecompCostLedger, SignedTensorCrossingError> {
    if k >= 64 {
        return Err(SignedTensorCrossingError::IntegerOverflow("series_cells 2^k"));
    }
    let branch_count = 1u64 << k;
    let bc128 = u128::from(branch_count);
    let k128 = u128::from(k);
    let per_branch = k128
        .checked_mul(1_145_045_504u128)
        .and_then(|p| p.checked_add(k128.saturating_sub(1)))
        .ok_or(SignedTensorCrossingError::IntegerOverflow("series per_branch"))?;
    let branch_arith_ops = bc128
        .checked_mul(per_branch)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("series branch_arith_ops"))?;
    Ok(DecompCostLedger::new(
        branch_count,
        1,
        branch_arith_ops,
        2_097_152,
        bc128,
    ))
}

// ============================================================================
// 4. Part 4 (`FI-11`): Dual Certificates, Terms / Receipt & Party Pseudometrics
// ============================================================================

/// Diagnostic comparison outcome (`SignedTensorCrossing.CostOutcome`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CostOutcome {
    NetSaving,
    OverheadDominates,
    NeutralOrMixed,
}

/// Exact semantic preservation certificate (`SignedTensorCrossing.SemanticCert`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticCert {
    pub target_net: TensorNet,
    pub denom_scale: u64,
    pub branches: Vec<(i64, TensorNet, PlanExpr)>,
}

/// Realized upper-bound resource certificate (`SignedTensorCrossing.UpperResourceCert`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UpperResourceCert {
    pub n_base_nodes: usize,
    pub base_edges: Vec<WEdge>,
    pub base_tree: ContractionTree,
    pub branch_specs: Vec<(usize, Vec<WEdge>, ContractionTree)>,
    pub ledger: DecompCostLedger,
    pub outcome: CostOutcome,
}

/// Global lower-bound / obstruction certificate via `MaskTrie` (`SignedTensorCrossing.ObstructionResourceCert`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObstructionResourceCert {
    pub scope: LowerBoundScope,
    pub n_nodes: usize,
    pub edges: Vec<WEdge>,
    pub ops_trie: MaskTrie,
    pub peak_trie: MaskTrie,
    pub claimed_min_op: u128,
    pub claimed_min_pk: u128,
}

/// Resource certificate sum type (`Upper | Obstruction | Paired`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResourceCert {
    Upper(UpperResourceCert),
    Obstruction(ObstructionResourceCert),
    Paired(UpperResourceCert, ObstructionResourceCert),
}

/// Dual Computon reframing certificate pairing `SemanticCert` with `ResourceCert`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualReframingCert {
    pub semantic: SemanticCert,
    pub resource: ResourceCert,
}

/// Verifies `SemanticCert` fail-closed (`SignedTensorCrossing.verifySemanticCert`).
pub fn verify_semantic_cert(cert: &SemanticCert) -> Result<(), SignedTensorCrossingError> {
    if cert.denom_scale == 0 {
        return Err(SignedTensorCrossingError::InvalidCertificate("denom_scale must be >= 1"));
    }
    if cert.branches.is_empty() {
        return Err(SignedTensorCrossingError::InvalidCertificate("branches must be non-empty"));
    }
    let target_val = eval_tensor_net(&cert.target_net)?;
    let lhs = i128::from(cert.denom_scale)
        .checked_mul(target_val)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("semantic cert lhs"))?;
    let mut rhs = 0i128;
    for (coeff, b_net, b_plan) in &cert.branches {
        if !check_complete_contraction_plan(b_net, b_plan) {
            return Err(SignedTensorCrossingError::InvalidCertificate(
                "branch plan is not complete",
            ));
        }
        let b_val = eval_plan(b_net, b_plan)?;
        let term = i128::from(*coeff)
            .checked_mul(b_val)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("semantic cert branch term"))?;
        rhs = rhs
            .checked_add(term)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("semantic cert branch sum"))?;
    }
    if lhs != rhs {
        return Err(SignedTensorCrossingError::InvalidCertificate(
            "denom_scale * target_net != branch sum",
        ));
    }
    Ok(())
}

/// Verifies `UpperResourceCert` fail-closed (`SignedTensorCrossing.verifyUpperResourceCert`).
pub fn verify_upper_resource_cert(cert: &UpperResourceCert) -> Result<(), SignedTensorCrossingError> {
    if !valid_contraction_tree(cert.n_base_nodes, &cert.base_tree) {
        return Err(SignedTensorCrossingError::InvalidCertificate("invalid base_tree"));
    }
    if cert.branch_specs.is_empty() {
        return Err(SignedTensorCrossingError::InvalidCertificate("empty branch_specs"));
    }
    cert.ledger.validate_signed_branch_costs()?;
    if usize::try_from(cert.ledger.branch_count).ok() != Some(cert.branch_specs.len()) {
        return Err(SignedTensorCrossingError::InvalidCertificate("branch_count mismatch"));
    }
    let mut sum_ops = 0u128;
    let mut max_pk = 0u128;
    for (nb, eb, tb) in &cert.branch_specs {
        if !valid_contraction_tree(*nb, tb) {
            return Err(SignedTensorCrossingError::InvalidCertificate("invalid branch tree"));
        }
        let op = tree_ops(*nb, eb, tb)?;
        let pk = tree_peak(*nb, eb, tb)?;
        sum_ops = sum_ops
            .checked_add(op)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("upper cert sum_ops"))?;
        max_pk = max_pk.max(pk);
    }
    if cert.ledger.branch_arith_ops != sum_ops || cert.ledger.peak_memory_entries != max_pk {
        return Err(SignedTensorCrossingError::InvalidCertificate(
            "ledger ops or peak mismatch against branch_specs",
        ));
    }
    let base_ops = tree_ops(cert.n_base_nodes, &cert.base_edges, &cert.base_tree)?;
    let base_peak = tree_peak(cert.n_base_nodes, &cert.base_edges, &cert.base_tree)?;
    let total_ops = cert.ledger.total_arith_ops()?;
    match cert.outcome {
        CostOutcome::NetSaving => {
            if !(total_ops < base_ops && cert.ledger.peak_memory_entries < base_peak) {
                return Err(SignedTensorCrossingError::InvalidCertificate(
                    "NetSaving requires strict reduction in both ops and peak",
                ));
            }
        }
        CostOutcome::OverheadDominates => {
            if !(base_ops < total_ops) {
                return Err(SignedTensorCrossingError::InvalidCertificate(
                    "OverheadDominates requires base_ops < total_ops",
                ));
            }
        }
        CostOutcome::NeutralOrMixed => {}
    }
    Ok(())
}

/// Verifies `ObstructionResourceCert` fail-closed (`SignedTensorCrossing.verifyObstructionCert`).
pub fn verify_obstruction_cert(
    cert: &ObstructionResourceCert,
) -> Result<(), SignedTensorCrossingError> {
    cert.scope.validate()?;
    if !check_ops_trie(cert.n_nodes, &cert.edges, &cert.ops_trie)? {
        return Err(SignedTensorCrossingError::InvalidCertificate("ops_trie check failed"));
    }
    if !check_peak_trie(cert.n_nodes, &cert.edges, &cert.peak_trie)? {
        return Err(SignedTensorCrossingError::InvalidCertificate("peak_trie check failed"));
    }
    let all_true = vec![true; cert.n_nodes];
    if cert.claimed_min_op > trie_lookup(&cert.ops_trie, &all_true) {
        return Err(SignedTensorCrossingError::InvalidCertificate("claimed_min_op exceeds ops_trie"));
    }
    if cert.claimed_min_pk > trie_lookup(&cert.peak_trie, &all_true) {
        return Err(SignedTensorCrossingError::InvalidCertificate("claimed_min_pk exceeds peak_trie"));
    }
    Ok(())
}

/// Verifies `ResourceCert` fail-closed (`SignedTensorCrossing.verifyResourceCert`).
pub fn verify_resource_cert(cert: &ResourceCert) -> Result<(), SignedTensorCrossingError> {
    match cert {
        ResourceCert::Upper(u) => verify_upper_resource_cert(u),
        ResourceCert::Obstruction(o) => verify_obstruction_cert(o),
        ResourceCert::Paired(u, o) => {
            verify_upper_resource_cert(u)?;
            verify_obstruction_cert(o)?;
            if u.n_base_nodes != o.n_nodes || u.base_edges != o.edges {
                return Err(SignedTensorCrossingError::InvalidCertificate(
                    "Paired resource cert base graph mismatch",
                ));
            }
            Ok(())
        }
    }
}

/// Verifies `DualReframingCert` fail-closed (`SignedTensorCrossing.verifyDualReframingCert`).
pub fn verify_dual_reframing_cert(cert: &DualReframingCert) -> Result<(), SignedTensorCrossingError> {
    verify_semantic_cert(&cert.semantic)?;
    verify_resource_cert(&cert.resource)?;
    if let ResourceCert::Upper(upper) | ResourceCert::Paired(upper, _) = &cert.resource {
        let branches = &cert.semantic.branches;
        let max_coeff = branches.iter().map(|(coeff, _, _)| coeff.unsigned_abs()).max();
        if branches.len() != upper.branch_specs.len() || max_coeff != Some(upper.ledger.max_coeff_abs) {
            return Err(SignedTensorCrossingError::InvalidCertificate(
                "semantic branches and coefficients disagree with the resource ledger",
            ));
        }
    }
    Ok(())
}

/// Concrete verified `ObstructionResourceCert` on `FramedCrossing8(64, 2, 4)`.
pub fn framed64_obstruction_cert() -> Result<ObstructionResourceCert, SignedTensorCrossingError> {
    let edges = framed_unsplit_edges(64, 2, 4);
    let opt = subset_dp_min_contraction_cost(8, &edges)?;
    Ok(ObstructionResourceCert {
        scope: LowerBoundScope {
            task: "Contract unsplit 8-node FramedCrossing8(64, 2, 4) tensor network".to_string(),
            comparison_class: "All 135,135 valid binary ContractionTree schedules on 8 nodes"
                .to_string(),
            cost_measure: "Exact pairwise contraction treeOps and intermediate treePeak"
                .to_string(),
        },
        n_nodes: 8,
        edges,
        ops_trie: opt.ops_trie,
        peak_trie: opt.peak_trie,
        claimed_min_op: 2_751_496_192,
        claimed_min_pk: 4_194_304,
    })
}

/// Concrete verified `UpperResourceCert` on `FramedCrossing8(64, 2, 4)` (`NetSaving`).
pub fn framed64_upper_cert() -> Result<UpperResourceCert, SignedTensorCrossingError> {
    Ok(UpperResourceCert {
        n_base_nodes: 8,
        base_edges: framed_unsplit_edges(64, 2, 4),
        base_tree: framed64_unsplit_opt_tree(),
        branch_specs: vec![
            (10, framed_r_edges(64, 2, 4), framed_tree_r()),
            (10, framed_c_edges(64, 2, 4), framed_tree_c()),
        ],
        ledger: framed_signed_ledger(64, 2, 4)?,
        outcome: CostOutcome::NetSaving,
    })
}

/// Concrete verified `UpperResourceCert` on `Ladder2x2(2, 8)` (`OverheadDominates`).
pub fn ladder1_upper_cert() -> Result<UpperResourceCert, SignedTensorCrossingError> {
    Ok(UpperResourceCert {
        n_base_nodes: 4,
        base_edges: ladder_unsplit_edges(1),
        base_tree: ladder1_unsplit_tree(),
        branch_specs: vec![
            (6, ladder_branch_edges(1, &[false]), ladder1_tree_r()),
            (6, ladder_branch_edges(1, &[true]), ladder1_tree_c()),
        ],
        ledger: ladder_signed_min_ledger(1)?,
        outcome: CostOutcome::OverheadDominates,
    })
}

/// Concrete verified `SemanticCert` on `concrete_crossed_network_fixture`.
pub fn concrete_semantic_cert() -> Result<SemanticCert, SignedTensorCrossingError> {
    let (unsplit, br_r, br_c, plan_r, plan_c) = concrete_crossed_network_fixture()?;
    Ok(SemanticCert {
        target_net: unsplit,
        denom_scale: 2,
        branches: vec![(1, br_r, plan_r), (1, br_c, plan_c)],
    })
}

/// Concrete verified `DualReframingCert` pairing `concrete_semantic_cert` with `Paired` `FramedCrossing8(64,2,4)`.
pub fn concrete_dual_cert() -> Result<DualReframingCert, SignedTensorCrossingError> {
    Ok(DualReframingCert {
        semantic: concrete_semantic_cert()?,
        resource: ResourceCert::Paired(framed64_upper_cert()?, framed64_obstruction_cert()?),
    })
}

/// Shared agreement `Terms` between parties (`AGENTS.md`, `SignedTensorReframing.Terms`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms {
    pub term_ids: Vec<String>,
    pub carrier_rule: String,
    pub cost_rule: String,
}

/// Checks whether `supplied` covers every term listed in `holds_on` (`supplies_terms`).
pub fn supplies_terms(supplied: &Terms, holds_on: &[String]) -> bool {
    holds_on.iter().all(|t| supplied.term_ids.contains(t))
}

/// Private-field receipt token constructible exclusively by passing `verify_reframing_receipt`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedReframingReceipt {
    holds_on: Vec<String>,
    denom_scale: u64,
    branch_count: usize,
    outcome: Option<CostOutcome>,
}

impl VerifiedReframingReceipt {
    pub fn holds_on(&self) -> &[String] {
        &self.holds_on
    }

    pub const fn denom_scale(&self) -> u64 {
        self.denom_scale
    }

    pub const fn branch_count(&self) -> usize {
        self.branch_count
    }

    pub const fn outcome(&self) -> Option<CostOutcome> {
        self.outcome
    }
}

/// Verifies `supplies_terms(supplied, &holds_on)` AND `verify_dual_reframing_cert(cert)` before minting `VerifiedReframingReceipt`.
pub fn verify_reframing_receipt(
    supplied: &Terms,
    holds_on: Vec<String>,
    cert: &DualReframingCert,
) -> Result<VerifiedReframingReceipt, SignedTensorCrossingError> {
    if let Some(missing) = holds_on.iter().find(|t| !supplied.term_ids.contains(t)) {
        return Err(SignedTensorCrossingError::UnsuppliedTerms {
            missing_term: missing.clone(),
        });
    }
    verify_dual_reframing_cert(cert)?;
    let outcome = match &cert.resource {
        ResourceCert::Upper(u) | ResourceCert::Paired(u, _) => Some(u.outcome),
        ResourceCert::Obstruction(_) => None,
    };
    Ok(VerifiedReframingReceipt {
        holds_on,
        denom_scale: cert.semantic.denom_scale,
        branch_count: cert.semantic.branches.len(),
        outcome,
    })
}

/// Monograph-level semantic summary (`SignedTensorReframing.lean:L1785`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiptSemanticSummary {
    pub denom: u64,
    pub branch_count: u64,
    pub checked_domain_size: u64,
    pub retains_pieces_and_rule: bool,
    pub exact_identity_verified: bool,
}

/// Monograph-level upper resource summary (`SignedTensorReframing.lean:L1809`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiptUpperSummary {
    pub family_name: String,
    pub baseline_min_ops: u128,
    pub baseline_min_peak: u128,
    pub ledger: DecompCostLedger,
    pub saving_certified: bool,
}

/// Monograph-level obstruction resource summary (`SignedTensorReframing.lean:L1826`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiptObstructionSummary {
    pub scope: LowerBoundScope,
    pub lower_bound_value: u128,
    pub proposed_value: u128,
    pub obstructed: bool,
}

/// Monograph-level resource summary (`SignedTensorReframing.lean:L1839`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptResourceSummary {
    Upper(ReceiptUpperSummary),
    Obstruction(ReceiptObstructionSummary),
}

/// Typed `Receipt` record checked against `Terms` (`SignedTensorReframing.Receipt`, `L1845`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub holds_on: Vec<String>,
    pub semantic: ReceiptSemanticSummary,
    pub resource: ReceiptResourceSummary,
}

/// Checks arithmetic and terms in the monograph's reported summary
/// (`SignedTensorReframing.verifyReceipt`). Baseline minima and identity flags
/// are inputs. Replay the trees and lower-bound certificate with
/// [`verify_reframing_receipt`] and [`verify_obstruction_cert`] for independent evidence.
pub fn receipt_summary_is_consistent(supplied: &Terms, receipt: &Receipt) -> bool {
    if !supplies_terms(supplied, &receipt.holds_on) {
        return false;
    }
    if receipt.semantic.denom == 0
        || receipt.semantic.branch_count == 0
        || !receipt.semantic.retains_pieces_and_rule
        || !receipt.semantic.exact_identity_verified
    {
        return false;
    }
    match &receipt.resource {
        ReceiptResourceSummary::Upper(u) => {
            if u.ledger.validate_signed_branch_costs().is_err() {
                return false;
            }
            let Ok(total_ops) = u.ledger.total_arith_ops() else {
                return false;
            };
            if u.saving_certified {
                total_ops < u.baseline_min_ops && u.ledger.peak_memory_entries <= u.baseline_min_peak
            } else {
                u.baseline_min_ops <= total_ops
            }
        }
        ReceiptResourceSummary::Obstruction(o) => {
            o.scope.validate().is_ok() && (o.obstructed == (o.proposed_value < o.lower_bound_value))
        }
    }
}

/// Standard `hostTerms` from `SignedTensorReframing.lean:L1956`.
pub fn host_terms() -> Terms {
    Terms {
        term_ids: vec![
            "S0_lean_core_host".to_string(),
            "finite_tensor_contraction_cost".to_string(),
        ],
        carrier_rule: "Exact Int / ExactRat finite arrays".to_string(),
        cost_rule: "Explicit DecompCostLedger and LowerBoundScope triples".to_string(),
    }
}

/// `framed64Receipt` (`SignedTensorReframing.lean:L1960`).
pub fn framed64_receipt() -> Receipt {
    Receipt {
        holds_on: vec![
            "S0_lean_core_host".to_string(),
            "finite_tensor_contraction_cost".to_string(),
        ],
        semantic: ReceiptSemanticSummary {
            denom: 2,
            branch_count: 2,
            checked_domain_size: 4096,
            retains_pieces_and_rule: true,
            exact_identity_verified: true,
        },
        resource: ReceiptResourceSummary::Upper(ReceiptUpperSummary {
            family_name: "FramedCrossing8(64,2,4)".to_string(),
            baseline_min_ops: 2_751_496_192,
            baseline_min_peak: 4_194_304,
            ledger: DecompCostLedger::new(2, 1, 2_290_091_008, 2_097_152, 2),
            saving_certified: true,
        }),
    }
}

/// `ladderK4Receipt` (`SignedTensorReframing.lean:L1969`).
pub fn ladder_k4_receipt() -> Receipt {
    Receipt {
        holds_on: vec![
            "S0_lean_core_host".to_string(),
            "finite_tensor_contraction_cost".to_string(),
        ],
        semantic: ReceiptSemanticSummary {
            denom: 2,
            branch_count: 2,
            checked_domain_size: 4096,
            retains_pieces_and_rule: true,
            exact_identity_verified: true,
        },
        resource: ReceiptResourceSummary::Upper(ReceiptUpperSummary {
            family_name: "Ladder2x2(2,8)".to_string(),
            baseline_min_ops: 272,
            baseline_min_peak: 16,
            ledger: DecompCostLedger::new(2, 1, 10_304, 256, 2),
            saving_certified: false,
        }),
    }
}

/// `nonnegObstructionReceipt` (`SignedTensorReframing.lean:L1978`).
pub fn nonneg_obstruction_receipt() -> Receipt {
    Receipt {
        holds_on: vec!["S0_lean_core_host".to_string()],
        semantic: ReceiptSemanticSummary {
            denom: 2,
            branch_count: 2,
            checked_domain_size: 4096,
            retains_pieces_and_rule: true,
            exact_identity_verified: true,
        },
        resource: ReceiptResourceSummary::Obstruction(ReceiptObstructionSummary {
            scope: nonneg_decomp_scope(),
            lower_bound_value: 64,
            proposed_value: 16,
            obstructed: true,
        }),
    }
}

/// `dynamicsSeparateReceipt` (`SignedTensorReframing.lean:L1986`): requires `"shared_matter_geometry_dynamics"`,
/// so `receipt_summary_is_consistent(&host_terms(), &dynamics_separate_receipt()) == false`!
pub fn dynamics_separate_receipt() -> Receipt {
    let mut r = framed64_receipt();
    r.holds_on = vec![
        "S0_lean_core_host".to_string(),
        "shared_matter_geometry_dynamics".to_string(),
    ];
    r
}

/// Constructive rational party pseudometric on `0..n_parties` valued in `[0, 1]` (`SignedTensorCrossing.RatPseudometric`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteRatPseudometric {
    n_parties: usize,
    dist: Vec<ExactRat>,
}

/// Type alias matching Lean `RatPseudometric`.
pub type RatPseudometric = FiniteRatPseudometric;

fn validate_pm_pairs(n: usize, dist: &[ExactRat]) -> Result<(), SignedTensorCrossingError> {
    let zero = ExactRat::zero();
    let one = ExactRat::one();
    for u in 0..n {
        if dist[u * n + u] != zero {
            return Err(SignedTensorCrossingError::PseudometricViolation("nonzero diagonal"));
        }
        for v in 0..n {
            let duv = dist[u * n + v];
            let dvu = dist[v * n + u];
            if duv < zero || duv > one {
                return Err(SignedTensorCrossingError::PseudometricViolation("distance outside [0, 1]"));
            }
            if duv != dvu {
                return Err(SignedTensorCrossingError::PseudometricViolation("asymmetric distance"));
            }
        }
    }
    Ok(())
}

fn validate_pm_triangles(n: usize, dist: &[ExactRat]) -> Result<(), SignedTensorCrossingError> {
    for u in 0..n {
        for v in 0..n {
            let duv = dist[u * n + v];
            for w in 0..n {
                let sum = duv.checked_add(dist[v * n + w]).map_err(map_rat_err)?;
                if dist[u * n + w] > sum {
                    return Err(SignedTensorCrossingError::PseudometricViolation(
                        "triangle inequality violated",
                    ));
                }
            }
        }
    }
    Ok(())
}

impl FiniteRatPseudometric {
    pub fn try_new(
        n_parties: usize,
        dist: Vec<ExactRat>,
    ) -> Result<Self, SignedTensorCrossingError> {
        let expected = n_parties
            .checked_mul(n_parties)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("pseudometric shape"))?;
        if dist.len() != expected {
            return Err(SignedTensorCrossingError::DimensionMismatch {
                expected,
                actual: dist.len(),
            });
        }
        validate_pm_pairs(n_parties, &dist)?;
        validate_pm_triangles(n_parties, &dist)?;
        Ok(Self { n_parties, dist })
    }

    pub const fn n_parties(&self) -> usize {
        self.n_parties
    }

    pub const fn num_parties(&self) -> usize {
        self.n_parties
    }

    pub fn dist(&self, u: usize, v: usize) -> Result<ExactRat, SignedTensorCrossingError> {
        if u >= self.n_parties || v >= self.n_parties {
            return Err(SignedTensorCrossingError::IndexOutOfBounds {
                index: u.max(v),
                bound: self.n_parties,
            });
        }
        Ok(self.dist[u * self.n_parties + v])
    }

    pub fn is_metric_separated(&self) -> bool {
        self.non_separated_witness().is_none()
    }

    pub fn non_separated_witness(&self) -> Option<(usize, usize)> {
        let zero = ExactRat::zero();
        for u in 0..self.n_parties {
            for v in (u + 1)..self.n_parties {
                if self.dist[u * self.n_parties + v] == zero {
                    return Some((u, v));
                }
            }
        }
        None
    }

    pub fn zero_distance_quotient_classes(&self) -> Vec<Vec<usize>> {
        let zero = ExactRat::zero();
        let mut visited = vec![false; self.n_parties];
        let mut classes = Vec::new();
        for u in 0..self.n_parties {
            if visited[u] {
                continue;
            }
            let mut cls = Vec::new();
            for v in u..self.n_parties {
                if self.dist[u * self.n_parties + v] == zero {
                    visited[v] = true;
                    cls.push(v);
                }
            }
            classes.push(cls);
        }
        classes
    }

    pub fn wire_bit_length(
        &self,
        wires: &[(usize, usize, u64)],
    ) -> Result<ExactRat, SignedTensorCrossingError> {
        let mut acc = ExactRat::zero();
        for &(u, v, cap_bits) in wires {
            let d = self.dist(u, v)?;
            let w = exact_rat_from_i128(i128::from(cap_bits))?;
            let term = w.checked_mul(d).map_err(map_rat_err)?;
            acc = acc.checked_add(term).map_err(map_rat_err)?;
        }
        Ok(acc)
    }
}

/// Bipartition cut pseudometric `d_cut(u, v) = [cut[u] != cut[v]]`.
pub fn bipartition_pseudometric(
    cut: &[bool],
) -> Result<FiniteRatPseudometric, SignedTensorCrossingError> {
    let n = cut.len();
    let mut dist = Vec::with_capacity(n.checked_mul(n).ok_or(SignedTensorCrossingError::IntegerOverflow("cut n^2"))?);
    for u in 0..n {
        for v in 0..n {
            dist.push(if cut[u] == cut[v] {
                ExactRat::zero()
            } else {
                ExactRat::one()
            });
        }
    }
    FiniteRatPseudometric::try_new(n, dist)
}

/// Scales `pm` by `alpha in [0, 1]`.
pub fn scale_pseudometric(
    alpha: ExactRat,
    pm: &FiniteRatPseudometric,
) -> Result<FiniteRatPseudometric, SignedTensorCrossingError> {
    if alpha < ExactRat::zero() || alpha > ExactRat::one() {
        return Err(SignedTensorCrossingError::PseudometricViolation("scale alpha outside [0, 1]"));
    }
    let mut dist = Vec::with_capacity(pm.dist.len());
    for &d in &pm.dist {
        dist.push(alpha.checked_mul(d).map_err(map_rat_err)?);
    }
    FiniteRatPseudometric::try_new(pm.n_parties, dist)
}

/// Adds two pseudometrics on `n_parties` provided all pairwise sums remain `<= 1`.
pub fn add_pseudometric(
    pm1: &FiniteRatPseudometric,
    pm2: &FiniteRatPseudometric,
) -> Result<FiniteRatPseudometric, SignedTensorCrossingError> {
    if pm1.n_parties != pm2.n_parties {
        return Err(SignedTensorCrossingError::DimensionMismatch {
            expected: pm1.n_parties,
            actual: pm2.n_parties,
        });
    }
    let mut dist = Vec::with_capacity(pm1.dist.len());
    for (&a, &b) in pm1.dist.iter().zip(pm2.dist.iter()) {
        dist.push(a.checked_add(b).map_err(map_rat_err)?);
    }
    FiniteRatPseudometric::try_new(pm1.n_parties, dist)
}

/// Canonical 4-party `rowCrossingPseudometric` (`(1/2)*d_row01 + (1/3)*d_iso2`, values `(0, 5/6, 1/2, 1/3)`).
pub fn row_crossing_pseudometric() -> Result<FiniteRatPseudometric, SignedTensorCrossingError> {
    let d_row01 = bipartition_pseudometric(&[false, false, true, true])?;
    let d_iso2 = bipartition_pseudometric(&[false, false, true, false])?;
    let half = ExactRat::new(1, 2).map_err(map_rat_err)?;
    let third = ExactRat::new(1, 3).map_err(map_rat_err)?;
    let s1 = scale_pseudometric(half, &d_row01)?;
    let s2 = scale_pseudometric(third, &d_iso2)?;
    add_pseudometric(&s1, &s2)
}

/// Verifies `bipartition_hub_wire_bound`: `d_cut.wire_bit_length(wires) == sum_{cut[u] != cut[v]} cap_bits`.
pub fn verify_bipartition_hub_wire_bound(
    cut: &[bool],
    wires: &[(usize, usize, u64)],
) -> Result<ExactRat, SignedTensorCrossingError> {
    let pm = bipartition_pseudometric(cut)?;
    let length = pm.wire_bit_length(wires)?;
    let mut cut_sum = 0u128;
    for &(u, v, cap_bits) in wires {
        if cut[u] != cut[v] {
            cut_sum = cut_sum
                .checked_add(u128::from(cap_bits))
                .ok_or(SignedTensorCrossingError::IntegerOverflow("cut wire capacity"))?;
        }
    }
    let expected = exact_rat_from_i128(
        i128::try_from(cut_sum).map_err(|_| SignedTensorCrossingError::IntegerOverflow("cut_sum i128"))?,
    )?;
    if length != expected {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed(
            "bipartition hub-wire bound mismatch",
        ));
    }
    Ok(length)
}

// ============================================================================
// 5. Part 5 (`FI-13`): DER-193 Bridge, 4-Guard Normalizer, Width-3 Compiler & CCZ
// ============================================================================

pub type Lit = (usize, bool);
pub type Clause = Vec<Lit>;
pub type Cnf = Vec<Clause>;
pub type Monomial = Vec<usize>;
pub type Poly = Vec<Monomial>;

/// Negates a CNF literal `(v, pol) -> (v, !pol)`.
pub const fn neg_lit(lit: Lit) -> Lit {
    (lit.0, !lit.1)
}

/// Checks `SignedSumCount.WellFormed n p` (`all i in m, i < n`).
pub fn well_formed_poly(n: usize, p: &[Monomial]) -> bool {
    p.iter().all(|m| m.iter().all(|&i| i < n))
}

/// Syntactic polynomial degree `max_{m in p} m.len()`.
pub fn poly_degree(p: &[Monomial]) -> usize {
    p.iter().map(Vec::len).max().unwrap_or(0)
}

/// Evaluates `p` over `F_2` (`XOR` of monomial conjunctions).
pub fn eval_poly(x: &[bool], p: &[Monomial]) -> bool {
    let mut acc = false;
    for m in p {
        let mono_val = m.iter().all(|&i| x.get(i).copied().unwrap_or(false));
        acc ^= mono_val;
    }
    acc
}

/// Counts exact zeros of `p` on `{0, 1}^n` (`n <= 24`).
pub fn zeros_poly(n: usize, p: &[Monomial]) -> Result<u64, SignedTensorCrossingError> {
    if n > 24 {
        return Err(SignedTensorCrossingError::IntegerOverflow("zeros_poly n > 24"));
    }
    let mut count = 0u64;
    let mut x = vec![false; n];
    for mask in 0..(1usize << n) {
        for (i, slot) in x.iter_mut().enumerate() {
            *slot = ((mask >> (n - 1 - i)) & 1) != 0;
        }
        if !eval_poly(&x, p) {
            count += 1;
        }
    }
    Ok(count)
}

/// Computes `S(n, p) = sum_{x in {0,1}^n} (-1)^{p(x)}` (`n <= 24`).
pub fn signed_sum_poly(n: usize, p: &[Monomial]) -> Result<i128, SignedTensorCrossingError> {
    let z = zeros_poly(n, p)?;
    let total = 1i128 << n;
    Ok(2 * i128::from(z) - total)
}

/// Guard 1 right-to-left monomial deduplication (`SignedTensorCrossing.dedupMono`, `L5854`):
/// `[0, 1, 0]` normalizes to `[1, 0]` (retaining the rightmost occurrence of each index).
pub fn dedup_mono(mono: &[usize]) -> Monomial {
    let mut rev_seen = Vec::with_capacity(mono.len());
    for &v in mono.iter().rev() {
        if !rev_seen.contains(&v) {
            rev_seen.push(v);
        }
    }
    rev_seen.reverse();
    rev_seen
}

/// Guard 1 polynomial deduplication (`p.map dedupMono`, preserving monomial list entries).
pub fn dedup_poly(p: &[Monomial]) -> Poly {
    p.iter().map(|m| dedup_mono(m)).collect()
}

/// Guard 2 sorted occurring variable list in `0..n` (`SignedTensorCrossing.occurringVars`).
pub fn occurring_vars(n: usize, p: &[Monomial]) -> Vec<usize> {
    (0..n).filter(|i| p.iter().any(|m| m.contains(i))).collect()
}

/// Maps `target` to its index in `vars` (`vars.len()` if absent, matching `indexOfNat`).
pub fn index_of_nat(vars: &[usize], target: usize) -> usize {
    vars.iter().position(|&v| v == target).unwrap_or(vars.len())
}

/// Guard 2 variable-compacted polynomial (`SignedTensorCrossing.compactPoly`).
pub fn compact_poly(vars: &[usize], p: &[Monomial]) -> Poly {
    p.iter()
        .map(|m| m.iter().map(|&i| index_of_nat(vars, i)).collect())
        .collect()
}

/// Exact `DER-193` `SignedSumCount.cnf(n, p)` construction returning `(num_vars = n + 2m, cnf)`.
pub fn der193_cnf(n: usize, p: &[Monomial]) -> Result<(usize, Cnf), SignedTensorCrossingError> {
    let m = p.len();
    let num_vars = m
        .checked_mul(2)
        .and_then(|two_m| n.checked_add(two_m))
        .ok_or(SignedTensorCrossingError::IntegerOverflow("der193_cnf num_vars"))?;
    let mut clauses = Vec::new();
    for (j, mono) in p.iter().enumerate() {
        let yv = n + j;
        for &iv in mono {
            clauses.push(vec![(yv, false), (iv, true)]);
        }
        let mut wide = Vec::with_capacity(mono.len() + 1);
        wide.push((yv, true));
        for &iv in mono {
            wide.push((iv, false));
        }
        clauses.push(wide);
    }
    for j in 0..m {
        if j == 0 {
            clauses.push(vec![(n + m, false), (n, true)]);
            clauses.push(vec![(n + m, true), (n, false)]);
        } else {
            let zj = n + m + j;
            let zprev = zj - 1;
            let yj = n + j;
            clauses.push(vec![(zj, false), (zprev, true), (yj, true)]);
            clauses.push(vec![(zj, false), (zprev, false), (yj, false)]);
            clauses.push(vec![(zj, true), (zprev, false), (yj, true)]);
            clauses.push(vec![(zj, true), (zprev, true), (yj, false)]);
        }
    }
    if m > 0 {
        clauses.push(vec![(n + 2 * m - 1, false)]);
    }
    Ok((num_vars, clauses))
}

/// Evaluates `SignedSumCount.cnfSat` on `assign`.
pub fn cnf_sat(assign: &[bool], cnf: &[Clause]) -> bool {
    cnf.iter().all(|c| {
        c.iter()
            .any(|&(v, pol)| assign.get(v).copied().unwrap_or(false) == pol)
    })
}

/// Counts satisfying assignments of `cnf` among `{0, 1}^num_vars` (`num_vars <= 24`).
pub fn count_cnf_models(num_vars: usize, cnf: &[Clause]) -> Result<u64, SignedTensorCrossingError> {
    if num_vars > 24 {
        return Err(SignedTensorCrossingError::IntegerOverflow("count_cnf_models num_vars > 24"));
    }
    let mut count = 0u64;
    let mut assign = vec![false; num_vars];
    for mask in 0..(1usize << num_vars) {
        for (i, slot) in assign.iter_mut().enumerate() {
            *slot = ((mask >> (num_vars - 1 - i)) & 1) != 0;
        }
        if cnf_sat(&assign, cnf) {
            count += 1;
        }
    }
    Ok(count)
}

/// Checks `List.Nodup` on `cnf` (zero duplicate clauses).
pub fn cnf_is_nodup(cnf: &[Clause]) -> bool {
    (0..cnf.len()).all(|i| ((i + 1)..cnf.len()).all(|j| cnf[i] != cnf[j]))
}

/// Checks `AllOccur num_vars cnf` (every `v in 0..num_vars` occurs in at least one literal).
pub fn cnf_all_occur(num_vars: usize, cnf: &[Clause]) -> bool {
    (0..num_vars).all(|v| cnf.iter().any(|c| c.iter().any(|&(lv, _)| lv == v)))
}

/// Maximum clause length in `cnf`.
pub fn cnf_max_width(cnf: &[Clause]) -> usize {
    cnf.iter().map(Vec::len).max().unwrap_or(0)
}

/// Maps `(num_vars, cnf)` to an exact `TensorNet` (`cnfTensorNet`, `eval_tensor_net == count_cnf_models`).
pub fn cnf_tensor_net(num_vars: usize, cnf: &[Clause]) -> Result<TensorNet, SignedTensorCrossingError> {
    let wire_dims = vec![2usize; num_vars];
    let mut factors = Vec::with_capacity(cnf.len());
    for clause in cnf {
        for &(v, _) in clause {
            if v >= num_vars {
                return Err(SignedTensorCrossingError::InvalidCnf("literal variable >= num_vars"));
            }
        }
        let k = clause.len();
        if k > 20 {
            return Err(SignedTensorCrossingError::IntegerOverflow("clause width > 20"));
        }
        let scope: Vec<usize> = clause.iter().map(|&(v, _)| v).collect();
        let dims = vec![2usize; k];
        let mut values = Vec::with_capacity(1usize << k);
        for mask in 0..(1usize << k) {
            // Flat row-major index: position `pos` has value `((mask >> (k - 1 - pos)) & 1)`.
            // Note if `scope` repeats a variable `v`, only consistent slices can be queried by `eval`,
            // and for each assignment on `scope` positions we check whether any literal is satisfied!
            let sat = clause.iter().enumerate().any(|(pos, &(_, pol))| {
                let bit = ((mask >> (k - 1 - pos)) & 1) != 0;
                bit == pol
            });
            values.push(if sat { 1 } else { 0 });
        }
        factors.push(TensorFactor::try_new(scope, dims, values)?);
    }
    TensorNet::try_new(wire_dims, factors)
}

/// Summary of the 4 Guard-3 countermodels (`SignedTensorCrossing.guard_countermodel_witnesses`, `L6557`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Guard3CountermodelSummary {
    pub empty_poly_clauses: usize,
    pub single_var_num_v4: usize,
    pub dup_var_raw_nodup: bool,
    pub dup_var_dedup_nodup: bool,
    pub unused_vars_raw_all_occur: bool,
    pub unused_vars_scaled_signed_sum: i128,
}

/// Verifies all 4 Guard-3 countermodels (`p = []`, `n=1,p=[[0]]`, `n=2,p=[[0,0]]`, `n=5,p=[[0,1,2]]`).
pub fn verify_guard3_countermodels() -> Result<Guard3CountermodelSummary, SignedTensorCrossingError> {
    let (_, cnf_empty) = der193_cnf(3, &[])?;
    if !cnf_empty.is_empty() {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("empty poly cnf non-empty"));
    }
    let (nv_single, _) = der193_cnf(1, &[vec![0]])?;
    if nv_single != 3 {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed("n=1,[[0]] num_v4 != 3"));
    }
    let (_, cnf_dup_raw) = der193_cnf(2, &[vec![0, 0]])?;
    let (_, cnf_dup_dedup) = der193_cnf(2, &dedup_poly(&[vec![0, 0]]))?;
    if cnf_is_nodup(&cnf_dup_raw) || !cnf_is_nodup(&cnf_dup_dedup) {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed(
            "[[0,0]] duplicate-clause countermodel failed",
        ));
    }
    let (nv_unused, cnf_unused) = der193_cnf(5, &[vec![0, 1, 2]])?;
    let s5 = signed_sum_poly(5, &[vec![0, 1, 2]])?;
    if cnf_all_occur(nv_unused, &cnf_unused) || s5 != 24 {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed(
            "n=5,[[0,1,2]] unused-variable countermodel failed",
        ));
    }
    Ok(Guard3CountermodelSummary {
        empty_poly_clauses: cnf_empty.len(),
        single_var_num_v4: nv_single,
        dup_var_raw_nodup: cnf_is_nodup(&cnf_dup_raw),
        dup_var_dedup_nodup: cnf_is_nodup(&cnf_dup_dedup),
        unused_vars_raw_all_occur: cnf_all_occur(nv_unused, &cnf_unused),
        unused_vars_scaled_signed_sum: s5,
    })
}

/// Parsimonious single-clause width-4-to-width-3 Tseitin split (`SignedTensorCrossing.compileClause4To3`, `L6577`).
pub fn compile_clause_4_to_3(
    next_var: usize,
    clause: &[Lit],
) -> Result<(usize, Cnf), SignedTensorCrossingError> {
    if clause.len() > 4 {
        return Err(SignedTensorCrossingError::InvalidCnf("clause width exceeds 4"));
    }
    if let [l0, l1, l2, l3] = *clause {
        let w = next_var;
        let next = w
            .checked_add(1)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("compile_clause_4_to_3 next_var"))?;
        Ok((
            next,
            vec![
                vec![(w, false), l0, l1],
                vec![(w, true), neg_lit(l0)],
                vec![(w, true), neg_lit(l1)],
                vec![(w, true), l2, l3],
            ],
        ))
    } else {
        Ok((next_var, vec![clause.to_vec()]))
    }
}

/// Full-list fresh-index width-4-to-width-3 compiler (`SignedTensorCrossing.compileWidth4To3CNF`, `L6588`).
pub fn compile_width4_to_3_cnf(
    mut next_var: usize,
    cnf4: &[Clause],
) -> Result<(usize, Cnf), SignedTensorCrossingError> {
    // Check against the original bound before any clause can allocate an auxiliary.
    if cnf4.iter().flatten().any(|&(var, _)| var >= next_var) {
        return Err(SignedTensorCrossingError::InvalidCnf("variable outside input range"));
    }
    let mut out = Vec::new();
    for c in cnf4 {
        let (nv, mut sub) = compile_clause_4_to_3(next_var, c)?;
        next_var = nv;
        out.append(&mut sub);
    }
    Ok((next_var, out))
}

/// Binary bit-width `logBitWidth(x)` (`0` for `0`, else `floor(log2(x)) + 1`).
pub const fn log_bit_width(x: usize) -> usize {
    if x == 0 {
        0
    } else {
        (usize::BITS - x.leading_zeros()) as usize
    }
}

fn push_fixed_bits_lsb(out: &mut Vec<bool>, w: usize, mut x: usize) {
    for _ in 0..w {
        out.push((x & 1) == 1);
        x >>= 1;
    }
}

/// Canonical self-delimiting LSB-first bit encoder (`SignedTensorCrossing.encodeCnfBits`, `L7307`).
pub fn encode_cnf_bits(k: usize, num_v: usize, cnf: &[Clause]) -> Vec<bool> {
    let w = log_bit_width(k.max(num_v));
    let mut out = Vec::new();
    out.extend(std::iter::repeat(true).take(w));
    out.push(false);
    push_fixed_bits_lsb(&mut out, w, k);
    push_fixed_bits_lsb(&mut out, w, num_v);
    for clause in cnf {
        out.push(true);
        for &(v, pol) in clause {
            out.push(true);
            out.push(pol);
            push_fixed_bits_lsb(&mut out, w, v);
        }
        out.push(false);
    }
    out.push(false);
    out
}

fn decode_unary_prefix(bits: &[bool]) -> Option<(usize, &[bool])> {
    let zero_pos = bits.iter().position(|&b| !b)?;
    Some((zero_pos, &bits[zero_pos + 1..]))
}

fn decode_fixed_lsb(w: usize, rem: &[bool]) -> Option<(usize, &[bool])> {
    if w > usize::BITS as usize || rem.len() < w {
        return None;
    }
    let mut acc = 0usize;
    for &b in rem[..w].iter().rev() {
        acc = acc.checked_mul(2)?.checked_add(usize::from(b))?;
    }
    Some((acc, &rem[w..]))
}

fn decode_clause_loop(w: usize, mut rem: &[bool]) -> Option<(Clause, &[bool])> {
    let mut lits = Vec::new();
    loop {
        let (&tag, after_tag) = rem.split_first()?;
        if !tag {
            return Some((lits, after_tag));
        }
        let (&pol, after_pol) = after_tag.split_first()?;
        let (v, after_v) = decode_fixed_lsb(w, after_pol)?;
        lits.push((v, pol));
        rem = after_v;
    }
}

/// Overflow-safe inverse bit decoder (`SignedTensorCrossing.decodeCnfBits`, `L7311`).
pub fn decode_cnf_bits(bits: &[bool]) -> Option<(usize, usize, Cnf)> {
    let (w, rem0) = decode_unary_prefix(bits)?;
    let (k, rem1) = decode_fixed_lsb(w, rem0)?;
    let (num_v, mut rem) = decode_fixed_lsb(w, rem1)?;
    let mut cnf = Vec::new();
    loop {
        let (&tag, after_tag) = rem.split_first()?;
        if !tag {
            return after_tag.is_empty().then_some((k, num_v, cnf));
        }
        let (clause, after_clause) = decode_clause_loop(w, after_tag)?;
        cnf.push(clause);
        rem = after_clause;
    }
}

/// Execution branch taken by `guarded_signed_sum_with_3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GuardedWidth3Branch {
    EmptyPolyBaseCase,
    SmallNumVarsBruteForce { num_v3: usize },
    PromiseSolverInvoked {
        num_v4: usize,
        clauses4: usize,
        num_v3: usize,
        clauses3: usize,
        encoded_bit_len: usize,
    },
}

/// Result of `guarded_signed_sum_with_3` (`SignedTensorCrossing.guardedSignedSumWith3`, `L7585`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GuardedWidth3Result {
    pub signed_sum: i128,
    pub steps: u64,
    pub branch: GuardedWidth3Branch,
}

fn signed_sum_from_solver_count(
    count: u64,
    occurring_assignments: i128,
    unused_scale: i128,
) -> Result<i128, SignedTensorCrossingError> {
    let count = i128::from(count);
    if count > occurring_assignments {
        return Err(SignedTensorCrossingError::InvalidCertificate(
            "model count exceeds the normalized polynomial assignment range",
        ));
    }
    unused_scale
        .checked_mul(2 * count - occurring_assignments)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("scaled signed sum"))
}

/// 3-branch guarded `#3-SAT` transfer (`SignedTensorCrossing.guardedSignedSumWith3`, `L7585`):
/// normalizes `p` via `dedup_poly` + `compact_poly`, handles `p_norm == []` (Branch 1) and
/// `num_v3 < 4` (Branch 2, `2^num_v3 + 2 <= 10` steps) directly, and invokes `solver3` ONLY
/// when all `MainResults` promise guards hold (`4 <= num_v3`, `2 <= clauses3`, `Nodup`, `width <= 3`,
/// `vars < num_v3`, `AllOccur`).
pub fn guarded_signed_sum_with_3<F>(
    n: usize,
    p: &[Monomial],
    solver3: F,
) -> Result<GuardedWidth3Result, SignedTensorCrossingError>
where
    F: FnOnce(usize, &[Clause], &[bool]) -> Result<(u64, u64), SignedTensorCrossingError>,
{
    if n > 100 {
        return Err(SignedTensorCrossingError::IntegerOverflow("n > 100"));
    }
    if !well_formed_poly(n, p) {
        return Err(SignedTensorCrossingError::MalformedPolynomial("variable index >= n"));
    }
    let p1 = dedup_poly(p);
    if poly_degree(&p1) > 3 {
        return Err(SignedTensorCrossingError::MalformedPolynomial(
            "deduplicated polynomial degree exceeds 3",
        ));
    }
    let vars = occurring_vars(n, &p1);
    let n_occ = vars.len();
    let unused = n - n_occ;
    let p_norm = compact_poly(&vars, &p1);

    if p_norm.is_empty() {
        let full = 1i128
            .checked_shl(n as u32)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("2^n"))?;
        return Ok(GuardedWidth3Result {
            signed_sum: full,
            steps: 1,
            branch: GuardedWidth3Branch::EmptyPolyBaseCase,
        });
    }

    let (num_v4, phi4) = der193_cnf(n_occ, &p_norm)?;
    let (num_v3, phi3) = compile_width4_to_3_cnf(num_v4, &phi4)?;
    let scale = 1i128
        .checked_shl(unused as u32)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("2^unused"))?;
    let occ_total = 1i128
        .checked_shl(n_occ as u32)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("2^n_occ"))?;

    if num_v3 < 4 {
        let cnt = count_cnf_models(num_v3, &phi3)?;
        let inner = 2 * i128::from(cnt) - occ_total;
        let signed_sum = scale
            .checked_mul(inner)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("branch 2 signed_sum"))?;
        return Ok(GuardedWidth3Result {
            signed_sum,
            steps: (1u64 << num_v3) + 2,
            branch: GuardedWidth3Branch::SmallNumVarsBruteForce { num_v3 },
        });
    }

    let bits = encode_cnf_bits(3, num_v3, &phi3);
    let (cnt, solver_steps) = solver3(num_v3, &phi3, &bits)?;
    let signed_sum = signed_sum_from_solver_count(cnt, occ_total, scale)?;
    let steps = solver_steps
        .checked_add(2)
        .ok_or(SignedTensorCrossingError::IntegerOverflow("branch 3 steps"))?;
    Ok(GuardedWidth3Result {
        signed_sum,
        steps,
        branch: GuardedWidth3Branch::PromiseSolverInvoked {
            num_v4,
            clauses4: phi4.len(),
            num_v3,
            clauses3: phi3.len(),
            encoded_bit_len: bits.len(),
        },
    })
}

/// Guarded `#4-SAT` transfer (`SignedTensorCrossing.guardedSignedSumWith4`, `L7477`).
pub fn guarded_signed_sum_with_4<F>(
    n: usize,
    p: &[Monomial],
    solver4: F,
) -> Result<(i128, u64), SignedTensorCrossingError>
where
    F: FnOnce(usize, &[Clause]) -> Result<(u64, u64), SignedTensorCrossingError>,
{
    if n > 100 {
        return Err(SignedTensorCrossingError::IntegerOverflow("n > 100"));
    }
    if !well_formed_poly(n, p) {
        return Err(SignedTensorCrossingError::MalformedPolynomial("variable index >= n"));
    }
    let p1 = dedup_poly(p);
    if poly_degree(&p1) > 3 {
        return Err(SignedTensorCrossingError::MalformedPolynomial(
            "deduplicated polynomial degree exceeds 3",
        ));
    }
    let vars = occurring_vars(n, &p1);
    let n_occ = vars.len();
    let unused = n - n_occ;
    let p_norm = compact_poly(&vars, &p1);
    if p_norm.is_empty() {
        return Ok((1i128 << n, 1));
    }
    let (num_v4, phi4) = der193_cnf(n_occ, &p_norm)?;
    let scale = 1i128 << unused;
    let occ_total = 1i128 << n_occ;
    if num_v4 < 4 {
        let cnt = count_cnf_models(num_v4, &phi4)?;
        return Ok((scale * (2 * i128::from(cnt) - occ_total), (1u64 << num_v4) + 2));
    }
    let (cnt, st) = solver4(num_v4, &phi4)?;
    Ok((
        signed_sum_from_solver_count(cnt, occ_total, scale)?,
        st.checked_add(2)
            .ok_or(SignedTensorCrossingError::IntegerOverflow("steps + 2"))?,
    ))
}

fn vec_of_fin_msb(n: usize, idx: usize) -> Vec<bool> {
    (0..n).map(|b| ((idx >> (n - 1 - b)) & 1) != 0).collect()
}

/// Constructs cleared-denominator `M = H_2^{\otimes n} D_p H_2^{\otimes n}` (`2^n x 2^n` `ExactRatMatrix`).
pub fn hadamard_diag_hadamard_matrix(
    n: usize,
    p: &[Monomial],
) -> Result<ExactRatMatrix, SignedTensorCrossingError> {
    if n > 6 {
        return Err(SignedTensorCrossingError::IndexOutOfBounds { index: n, bound: 7 });
    }
    let dim = 1usize << n;
    let vecs: Vec<Vec<bool>> = (0..dim).map(|i| vec_of_fin_msb(n, i)).collect();
    let diag_signs: Vec<i128> = vecs
        .iter()
        .map(|v| if eval_poly(v, p) { -1 } else { 1 })
        .collect();

    ExactRatMatrix::try_from_fn(dim, dim, |r, c| {
        let mut acc = 0i128;
        for k in 0..dim {
            let dot_rk = ((r & k).count_ones() & 1) != 0;
            let dot_kc = ((k & c).count_ones() & 1) != 0;
            let h_rk = if dot_rk { -1i128 } else { 1i128 };
            let h_kc = if dot_kc { -1i128 } else { 1i128 };
            acc += h_rk * diag_signs[k] * h_kc;
        }
        exact_rat_from_i128(acc)
    })
}

/// Verifies `(H_2^{\otimes n} D_p H_2^{\otimes n})_{0,0} == S(n, p)` and `M * M^T == 4^n * I_{2^n}`.
pub fn verify_hadamard_unitary_and_zero_zero_amp(
    n: usize,
    p: &[Monomial],
) -> Result<i128, SignedTensorCrossingError> {
    let mat = hadamard_diag_hadamard_matrix(n, p)?;
    let amp00 = mat.get(0, 0)?.num();
    let s = signed_sum_poly(n, p)?;
    if amp00 != s {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed(
            "Hadamard (0,0) amplitude != signedSum",
        ));
    }
    let mt = mat.try_transpose()?;
    let prod = mat.checked_mul(&mt)?;
    let dim = 1usize << n;
    let scale = ExactRat::from_int(1i128 << (2 * n));
    for r in 0..dim {
        for c in 0..dim {
            let expected = if r == c { scale } else { ExactRat::zero() };
            if prod.get(r, c)? != expected {
                return Err(SignedTensorCrossingError::IdentityVerificationFailed(
                    "M * M^T != 4^n * I",
                ));
            }
        }
    }
    Ok(amp00)
}

/// Third-order Boolean finite difference `diff3(0, 1, 2, p)(0, 0, 0)` on 3-bit `p`.
pub fn diff3_poly_at_zero(p: &[Monomial]) -> bool {
    let mut acc = false;
    for mask in 0..8usize {
        let x = [
            ((mask >> 2) & 1) != 0,
            ((mask >> 1) & 1) != 0,
            (mask & 1) != 0,
        ];
        acc ^= eval_poly(&x, p);
    }
    acc
}

/// Prefix-booking substitution on variable `0` (`SignedTensorReframing.bookHead`, `L716`).
pub fn book_head_poly(b: bool, p: &[Monomial]) -> Poly {
    p.iter()
        .filter_map(|m| {
            if m.iter().all(|&i| i > 0 || b) {
                Some(
                    m.iter()
                        .copied()
                        .filter(|&i| i > 0)
                        .map(|i| i - 1)
                        .collect(),
                )
            } else {
                None
            }
        })
        .collect()
}

/// Summary of Hadamard-CCZ tie-outs and degree-`<= 2` vs degree-`3` dichotomy (`SignedTensorReframing.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HadamardCczTieOutSummary {
    pub pure_cubic: (i128, u64, usize, usize, usize, u64),
    pub mixed_cubic: (i128, u64, usize, usize, usize, u64),
    pub deg_le_two_checked: usize,
    pub ccz_book_split: (i128, i128),
}

/// Verifies `[[0,1,2]] -> (6,7,7,6,10,7)`, `[[0,1,2],[0,1],[2]] -> (-2,3,20,10,23,3)`,
/// all `128` degree-`<= 2` 3-bit polynomials having `diff3 == false` and `S % 4 == 0`,
/// and `book_head` splitting `6 = 4 + 2`.
pub fn verify_hadamard_ccz_and_deg2_dichotomy(
) -> Result<HadamardCczTieOutSummary, SignedTensorCrossingError> {
    let pure = vec![vec![0, 1, 2]];
    let amp_pure = verify_hadamard_unitary_and_zero_zero_amp(3, &pure)?;
    let (nv4_pure, cnf4_pure) = der193_cnf(3, &pure)?;
    let m4_pure = count_cnf_models(nv4_pure, &cnf4_pure)?;
    let (nv3_pure, cnf3_pure) = compile_width4_to_3_cnf(nv4_pure, &cnf4_pure)?;
    let m3_pure = count_cnf_models(nv3_pure, &cnf3_pure)?;

    let mixed = vec![vec![0, 1, 2], vec![0, 1], vec![2]];
    let amp_mixed = verify_hadamard_unitary_and_zero_zero_amp(3, &mixed)?;
    let (nv4_mixed, cnf4_mixed) = der193_cnf(3, &mixed)?;
    let m4_mixed = count_cnf_models(nv4_mixed, &cnf4_mixed)?;
    let (nv3_mixed, cnf3_mixed) = compile_width4_to_3_cnf(nv4_mixed, &cnf4_mixed)?;
    let m3_mixed = count_cnf_models(nv3_mixed, &cnf3_mixed)?;

    let basis_deg2: [Monomial; 7] = [
        vec![],
        vec![0],
        vec![1],
        vec![2],
        vec![0, 1],
        vec![0, 2],
        vec![1, 2],
    ];
    let mut checked = 0usize;
    for subset in 0..128usize {
        let q: Poly = (0..7)
            .filter(|&b| ((subset >> b) & 1) != 0)
            .map(|b| basis_deg2[b].clone())
            .collect();
        let sq = signed_sum_poly(3, &q)?;
        if diff3_poly_at_zero(&q) || sq.rem_euclid(4) != 0 || !matches!(sq, -8 | -4 | 0 | 4 | 8) {
            return Err(SignedTensorCrossingError::IdentityVerificationFailed(
                "degree <= 2 polynomial violated diff3=false or S % 4 == 0",
            ));
        }
        checked += 1;
    }
    if !diff3_poly_at_zero(&pure) || amp_pure.rem_euclid(4) == 0 {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed(
            "CCZ cubic failed diff3=true or S % 4 != 0",
        ));
    }

    let bf = signed_sum_poly(2, &book_head_poly(false, &pure))?;
    let bt = signed_sum_poly(2, &book_head_poly(true, &pure))?;
    if bf != 4 || bt != 2 || bf + bt != amp_pure {
        return Err(SignedTensorCrossingError::IdentityVerificationFailed(
            "book_head split mismatch on [[0,1,2]]",
        ));
    }

    Ok(HadamardCczTieOutSummary {
        pure_cubic: (amp_pure, m4_pure, cnf4_pure.len(), nv3_pure, cnf3_pure.len(), m3_pure),
        mixed_cubic: (
            amp_mixed,
            m4_mixed,
            cnf4_mixed.len(),
            nv3_mixed,
            cnf3_mixed.len(),
            m3_mixed,
        ),
        deg_le_two_checked: checked,
        ccz_book_split: (bf, bt),
    })
}

// ============================================================================
// 6. Focused Unit Tests (`omega_codex_kernels::spine::signed_tensor_crossing`)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_part1_census_and_nonneg_obstruction() {
        let census = verify_crossing3_census().expect("4096 census must succeed");
        assert_eq!(census.checked_inputs, 4096);
        assert_eq!(census.abs_failure_count, 448);
        assert_eq!(
            census.canonical_abs_witness,
            (Block3::ZERO, Block3::ZERO, Block3::ONE, Block3::ONE)
        );
        assert_eq!(census.asymmetry_witness, (Block3(4), Block3(2)));
        assert_eq!(census.piece_r_histogram, (224, 3584, 288));
        assert_eq!(census.piece_c_histogram, (224, 3584, 288));
        assert_eq!(census.subtraction_at_origin, 0);

        let mut r_prime = vec![ExactRat::zero(); 4096];
        let mut c_prime = vec![ExactRat::zero(); 4096];
        for idx in 0..4096usize {
            let x = Block3((idx >> 9) as u8 & 7);
            let y = Block3((idx >> 6) as u8 & 7);
            let u = Block3((idx >> 3) as u8 & 7);
            let v = Block3(idx as u8 & 7);
            if crossing3(x, y, u, v) == 1 {
                if x.index() < 4 {
                    r_prime[idx] = ExactRat::from_int(2);
                } else {
                    c_prime[idx] = ExactRat::from_int(2);
                }
            }
        }
        let report =
            check_nonneg_crossing_decomposition(ExactRat::from_int(2), &r_prime, &c_prime)
                .expect("valid nonneg split");
        assert_eq!(report.row_rank_r_prime, 32);
        assert_eq!(report.col_rank_c_prime, 32);
        assert_eq!(report.rank_sum, 64);

        // Negative control: positive off-diagonal entry is rejected.
        let mut bad_r = r_prime.clone();
        bad_r[9] = ExactRat::one();
        assert!(check_nonneg_crossing_decomposition(ExactRat::from_int(2), &bad_r, &c_prime).is_err());
    }

    #[test]
    fn test_part2_ranks_certificates_and_lemma2_lambda6() {
        let ranks = compute_all_crossing3_split_ranks().expect("split ranks");
        assert_eq!(ranks.row, (64, 8, 64));
        assert_eq!(ranks.col, (64, 64, 8));
        assert_eq!(ranks.diag, (1, 29, 29));
        assert_eq!(ranks.parity_q_ranks, (8, 8, 8));
        assert_eq!(ranks.mod2_row, (0, 8, 8));

        verify_piece_c_row_quasi_inverse().expect("pieceC quasi-inverse");
        verify_piece_r_diag_basis29().expect("pieceR 29-coset basis");

        let rref_r = exact_rat_rank_and_rref(&split_matrix_exact_rat(
            TensorKind3::PieceR,
            SplitAxis::Row,
        ))
        .expect("R row rref");
        let ker_r = exact_rat_kernel_basis(&rref_r).expect("R row kernel");
        assert_eq!(ker_r.len(), 56);

        let l2 = verify_lemma2_lambda6_profile().expect("lambda=6 profile");
        assert_eq!(l2.row_ranks, [64, 960, 4096]);
        assert_eq!(l2.col_ranks, [4096, 960, 64]);
        assert_eq!(l2.max_coeff_abs, [1, 2, 1]);
        assert_eq!(l2.c_row, [8, 11, 12]);
        assert_eq!(l2.c_col, [12, 11, 8]);

        assert!(exact_rat_from_i128(i128::MIN).is_err());
    }

    #[test]
    fn test_part3_networks_subset_dp_and_families() {
        let (unsplit, br_r, br_c, plan_r, plan_c) =
            concrete_crossed_network_fixture().expect("fixture");
        let z_u = eval_tensor_net(&unsplit).expect("eval unsplit");
        let z_r = eval_plan(&br_r, &plan_r).expect("eval R");
        let z_c = eval_plan(&br_c, &plan_c).expect("eval C");
        assert_eq!(z_u, -64_752);
        assert_eq!(z_r, -74_424);
        assert_eq!(z_c, -55_080);
        assert_eq!(2 * z_u, z_r + z_c);

        // Multi-crossing k = 2 preservation check (`2^2 * Z = sum_{sigma in {R,C}^2} Z_sigma`) on a 2-cell ladder.
        let f0 = TensorFactor::try_new(vec![0, 1], vec![8, 8], (0..64).map(|i| (i % 7) - 3).collect()).expect("f0");
        let f1 = TensorFactor::try_new(vec![4, 5], vec![8, 8], (0..64).map(|i| (i % 5) - 2).collect()).expect("f1");
        let (z2, sum4) = verify_multi_crossing_preservation(
            &[8, 8, 8, 8, 8, 8],
            &[f0, f1],
            &[(0, 1, 2, 3), (2, 3, 4, 5)],
            |_sigma, net| greedy_factored_plan(net),
        )
        .expect("k=2 preservation");
        assert_eq!(4 * z2, sum4);

        let opt64 = subset_dp_min_contraction_cost(8, &framed_unsplit_edges(64, 2, 4)).expect("dp64");
        assert_eq!(opt64.min_ops, 2_751_496_192);
        assert_eq!(opt64.min_peak, 4_194_304);
        assert!(check_ops_trie(8, &framed_unsplit_edges(64, 2, 4), &opt64.ops_trie).expect("ops trie"));
        assert!(check_peak_trie(8, &framed_unsplit_edges(64, 2, 4), &opt64.peak_trie).expect("peak trie"));

        let led64 = framed_signed_ledger(64, 2, 4).expect("led64");
        assert_eq!(led64.total_arith_ops().expect("tot"), 2_290_091_010);
        assert_eq!(led64.peak_memory_entries, 2_097_152);

        let led_l1 = ladder_signed_min_ledger(1).expect("l1");
        assert_eq!(led_l1.total_arith_ops().expect("tot"), 10_306);
        assert_eq!(led_l1.peak_memory_entries, 256);

        let s2_u = series_cells_unsplit_ops(2).expect("s2_u");
        let s2_s = series_cells_global_signed_ledger(2).expect("s2_s");
        assert_eq!(s2_u, 5_502_992_385);
        assert_eq!(s2_s.total_arith_ops().expect("tot"), 9_160_364_040);
    }

    #[test]
    fn test_part4_certificates_receipts_and_pseudometrics() {
        let dual = concrete_dual_cert().expect("dual cert");
        verify_dual_reframing_cert(&dual).expect("dual cert verifies");

        let ht = host_terms();
        let r_ok = verify_reframing_receipt(
            &ht,
            vec![
                "S0_lean_core_host".to_string(),
                "finite_tensor_contraction_cost".to_string(),
            ],
            &dual,
        )
        .expect("mint receipt");
        assert_eq!(r_ok.denom_scale(), 2);
        assert_eq!(r_ok.branch_count(), 2);
        assert_eq!(r_ok.outcome(), Some(CostOutcome::NetSaving));

        let r_missing = verify_reframing_receipt(
            &ht,
            vec![
                "S0_lean_core_host".to_string(),
                "shared_matter_geometry_dynamics".to_string(),
            ],
            &dual,
        );
        assert!(matches!(
            r_missing,
            Err(SignedTensorCrossingError::UnsuppliedTerms { .. })
        ));

        assert!(receipt_summary_is_consistent(&ht, &framed64_receipt()));
        assert!(receipt_summary_is_consistent(&ht, &ladder_k4_receipt()));
        assert!(receipt_summary_is_consistent(&ht, &nonneg_obstruction_receipt()));
        assert!(!receipt_summary_is_consistent(&ht, &dynamics_separate_receipt()));

        let pm = row_crossing_pseudometric().expect("row pseudometric");
        assert_eq!(pm.dist(0, 1).expect("d01"), ExactRat::zero());
        assert_eq!(pm.dist(0, 2).expect("d02"), ExactRat::new_reduced(5, 6));
        assert_eq!(pm.dist(0, 3).expect("d03"), ExactRat::new_reduced(1, 2));
        assert_eq!(pm.dist(2, 3).expect("d23"), ExactRat::new_reduced(1, 3));
        assert!(!pm.is_metric_separated());
        assert_eq!(pm.non_separated_witness(), Some((0, 1)));
        assert_eq!(
            pm.zero_distance_quotient_classes(),
            vec![vec![0, 1], vec![2], vec![3]]
        );
    }

    #[test]
    fn test_part5_der193_compiler_codec_and_hadamard_ccz() {
        assert_eq!(dedup_mono(&[0, 1, 0]), vec![1, 0]);
        verify_guard3_countermodels().expect("guard3 countermodels");

        let res = guarded_signed_sum_with_3(3, &[vec![0, 1, 2]], |nv3, phi3, bits| {
            assert_eq!(nv3, 6);
            assert_eq!(phi3.len(), 10);
            assert!(cnf_is_nodup(phi3));
            assert!(cnf_all_occur(nv3, phi3));
            assert!(cnf_max_width(phi3) <= 3);
            assert_eq!(decode_cnf_bits(bits), Some((3, nv3, phi3.to_vec())));
            let m = count_cnf_models(nv3, phi3)?;
            Ok((m, 42))
        })
        .expect("guarded width3");
        assert_eq!(res.signed_sum, 6);
        assert_eq!(res.steps, 44);

        // Overflow resistance on unary width w >= 70.
        let mut wide_bits = vec![true; 72];
        wide_bits.push(false);
        wide_bits.extend(std::iter::repeat(false).take(200));
        assert_eq!(decode_cnf_bits(&wide_bits), None);

        let tie = verify_hadamard_ccz_and_deg2_dichotomy().expect("ccz tie-out");
        assert_eq!(tie.pure_cubic, (6, 7, 7, 6, 10, 7));
        assert_eq!(tie.mixed_cubic, (-2, 3, 20, 10, 23, 3));
        assert_eq!(tie.deg_le_two_checked, 128);
        assert_eq!(tie.ccz_book_split, (4, 2));
    }
}
