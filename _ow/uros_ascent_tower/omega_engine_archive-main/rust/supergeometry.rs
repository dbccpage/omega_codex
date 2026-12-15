// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_4__supergeometry.rs bytes=63081 sha256=15ce8b885bb8dd77cc14b2e3e6f9fb4901632347c61a17ce5723983f4c716266
//! --- yaml
//! title: supergeometry
//! file_name: supergeometry.rs
//! file_location: omega_core/src/ascent/lambdas/l097/supergeometry.rs
//! lambda: L097
//! tower_address: ascent/lambdas/l097/supergeometry.rs
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 25e513442b8eb8681e842b58ee60796e79cfd6910c31d1cf8029e02cd6ba7d50
//! version: 2
//! ---
//!
//! # Supergeometry Primitives for the Fermion Sign Problem
//!
//! Implements Z_2-graded (super) linear algebra:
//! - SuperMatrix with Berezinian (superdeterminant) computation
//! - Super-trace: str(M) = tr(M_even) - tr(M_odd)
//! - Super Lie algebras with super-Killing form
//! - Super-vielbein for super-Cartan geometry
//! - Majorana positivity check for sign-free identification
//!
//! Mathematical foundation: The fermion sign problem arises from the
//! anticommutativity of fermionic operators. Supergeometry treats this
//! as geometric data rather than numerical noise. The Berezinian is
//! the mathematical object that carries the sign when integrating
//! out fermions.

use serde::{Deserialize, Serialize};

// Canonical Parity lives in l097::linear (single source of truth).
pub use crate::ascent::lambdas::l097::linear::Parity;

// ============================================================================
// Helper Functions for Matrix Operations
// ============================================================================

/// Compute determinant using LU decomposition with partial pivoting
pub fn matrix_determinant(m: &[Vec<f64>]) -> f64 {
    let n = m.len();
    if n == 0 {
        return 1.0;
    }
    if n == 1 {
        return m[0][0];
    }
    if n == 2 {
        return m[0][0] * m[1][1] - m[0][1] * m[1][0];
    }

    // LU decomposition with partial pivoting
    let mut a: Vec<Vec<f64>> = m.to_vec();
    let mut sign = 1.0;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    // Find pivot
                    let mut max_val = a[k][k].abs();
                    let mut max_row = k;
                    {
                        let mut __iter = ((k + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    if a[i][k].abs() > max_val {
                                        max_val = a[i][k].abs();
                                        max_row = i;
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    if max_val < 1e-14 {
                        return 0.0; // Singular matrix
                    }

                    // Swap rows if needed
                    if max_row != k {
                        a.swap(k, max_row);
                        sign = -sign;
                    }

                    // Eliminate below pivot
                    {
                        let mut __iter = ((k + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    let factor = a[i][k] / a[k][k];
                                    {
                                        let mut __iter = (k..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(j) => {
                                                    a[i][j] -= factor * a[k][j];
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    // Product of diagonal
    let mut det = sign;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    det *= a[i][i];
                }
                None => break,
            }
        }
    }
    det
}

/// Compute matrix inverse using Gauss-Jordan elimination
pub fn matrix_inverse(m: &[Vec<f64>]) -> Option<Vec<Vec<f64>>> {
    let n = m.len();
    if n == 0 {
        return Some(vec![]);
    }

    // Augmented matrix [A | I]
    let mut aug: Vec<Vec<f64>> = m
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut new_row = row.clone();
            {
                let mut __iter = (0..n).into_iter();
                loop {
                    match __iter.next() {
                        Some(j) => {
                            new_row.push(if i == j { 1.0 } else { 0.0 });
                        }
                        None => break,
                    }
                }
            }
            new_row
        })
        .collect();

    // Forward elimination with partial pivoting
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    // Find pivot
                    let mut max_val = aug[k][k].abs();
                    let mut max_row = k;
                    {
                        let mut __iter = ((k + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    if aug[i][k].abs() > max_val {
                                        max_val = aug[i][k].abs();
                                        max_row = i;
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    if max_val < 1e-14 {
                        return None; // Singular
                    }

                    if max_row != k {
                        aug.swap(k, max_row);
                    }

                    // Scale pivot row
                    let pivot = aug[k][k];
                    {
                        let mut __iter = (0..(2 * n)).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    aug[k][j] /= pivot;
                                }
                                None => break,
                            }
                        }
                    }

                    // Eliminate column
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    if i != k {
                                        let factor = aug[i][k];
                                        {
                                            let mut __iter = (0..(2 * n)).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(j) => {
                                                        aug[i][j] -= factor * aug[k][j];
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    // Extract inverse from right half
    let inv: Vec<Vec<f64>> = aug.iter().map(|row| row[n..].to_vec()).collect();
    Some(inv)
}

/// Matrix multiplication
pub fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let m = a.len();
    let n = a[0].len();
    let p = b[0].len();

    let mut result = vec![vec![0.0; p]; m];
    {
        let mut __iter = (0..m).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..p).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut __iter = (0..n).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(k) => {
                                            result[i][j] += a[i][k] * b[k][j];
                                        }
                                        None => break,
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    result
}

/// Matrix subtraction
pub fn matrix_subtract(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    a.iter()
        .zip(b.iter())
        .map(|(row_a, row_b)| row_a.iter().zip(row_b.iter()).map(|(x, y)| x - y).collect())
        .collect()
}

/// Matrix addition
fn matrix_add(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    a.iter()
        .zip(b.iter())
        .map(|(row_a, row_b)| row_a.iter().zip(row_b.iter()).map(|(x, y)| x + y).collect())
        .collect()
}

/// Scalar multiply matrix
fn matrix_scale(s: f64, m: &[Vec<f64>]) -> Vec<Vec<f64>> {
    m.iter()
        .map(|row| row.iter().map(|x| s * x).collect())
        .collect()
}

/// Matrix trace
fn matrix_trace(m: &[Vec<f64>]) -> f64 {
    let mut t = 0.0;
    {
        let mut __iter = (m.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, row)) => {
                    if i < row.len() {
                        t += row[i];
                    }
                }
                None => break,
            }
        }
    }
    t
}

/// Identity matrix of given dimension
#[allow(dead_code)]
fn identity_matrix(n: usize) -> Vec<Vec<f64>> {
    let mut m = vec![vec![0.0; n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    m[i][i] = 1.0;
                }
                None => break,
            }
        }
    }
    m
}

// ============================================================================
// SuperMatrix
// ============================================================================

/// A supermatrix with Z_2-graded block structure
///
/// Block structure: [[A, B], [C, D]]
/// - A: even_dim x even_dim (even-even block)
/// - B: even_dim x odd_dim (even-odd block)
/// - C: odd_dim x even_dim (odd-even block)
/// - D: odd_dim x odd_dim (odd-odd block)
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SuperMatrix {
    /// Full matrix data (even_dim + odd_dim) x (even_dim + odd_dim)
    pub data: Vec<Vec<f64>>,
    /// Dimension of even (bosonic) subspace
    pub even_dim: usize,
    /// Dimension of odd (fermionic) subspace
    pub odd_dim: usize,
}

impl SuperMatrix {
    /// Create a zero supermatrix
    pub fn new(even_dim: usize, odd_dim: usize) -> Self {
        let total = even_dim + odd_dim;
        Self {
            data: vec![vec![0.0; total]; total],
            even_dim,
            odd_dim,
        }
    }

    /// Create a super-identity matrix
    pub fn identity(even_dim: usize, odd_dim: usize) -> Self {
        let total = even_dim + odd_dim;
        let mut data = vec![vec![0.0; total]; total];
        {
            let mut __iter = (0..total).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        data[i][i] = 1.0;
                    }
                    None => break,
                }
            }
        }
        Self {
            data,
            even_dim,
            odd_dim,
        }
    }

    /// Create from block matrices A, B, C, D
    pub fn from_blocks(a: &[Vec<f64>], b: &[Vec<f64>], c: &[Vec<f64>], d: &[Vec<f64>]) -> Self {
        let even_dim = a.len();
        let odd_dim = d.len();
        let total = even_dim + odd_dim;

        let mut data = vec![vec![0.0; total]; total];

        // Copy A (top-left)
        {
            let mut __iter = (0..even_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..even_dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data[i][j] = a[i][j];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        // Copy B (top-right)
        {
            let mut __iter = (0..even_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..odd_dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data[i][even_dim + j] = b[i][j];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        // Copy C (bottom-left)
        {
            let mut __iter = (0..odd_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..even_dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data[even_dim + i][j] = c[i][j];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        // Copy D (bottom-right)
        {
            let mut __iter = (0..odd_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..odd_dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data[even_dim + i][even_dim + j] = d[i][j];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        Self {
            data,
            even_dim,
            odd_dim,
        }
    }

    /// Extract blocks (A, B, C, D)
    pub fn blocks(&self) -> (Vec<Vec<f64>>, Vec<Vec<f64>>, Vec<Vec<f64>>, Vec<Vec<f64>>) {
        let ed = self.even_dim;
        let od = self.odd_dim;

        // A: even_dim x even_dim
        let a: Vec<Vec<f64>> = (0..ed)
            .map(|i| (0..ed).map(|j| self.data[i][j]).collect())
            .collect();

        // B: even_dim x odd_dim
        let b: Vec<Vec<f64>> = (0..ed)
            .map(|i| (0..od).map(|j| self.data[i][ed + j]).collect())
            .collect();

        // C: odd_dim x even_dim
        let c: Vec<Vec<f64>> = (0..od)
            .map(|i| (0..ed).map(|j| self.data[ed + i][j]).collect())
            .collect();

        // D: odd_dim x odd_dim
        let d: Vec<Vec<f64>> = (0..od)
            .map(|i| (0..od).map(|j| self.data[ed + i][ed + j]).collect())
            .collect();

        (a, b, c, d)
    }

    /// Total dimension
    pub fn total_dim(&self) -> usize {
        self.even_dim + self.odd_dim
    }

    /// Supertrace: str(M) = tr(A) - tr(D)
    pub fn supertrace(&self) -> f64 {
        let (a, _, _, d) = self.blocks();
        matrix_trace(&a) - matrix_trace(&d)
    }

    /// Berezinian (superdeterminant): Ber(W) = det(A - B*D^{-1}*C) / det(D)
    ///
    /// Returns None if D is singular
    pub fn berezinian(&self) -> Option<f64> {
        let (a, b, c, d) = self.blocks();

        // Handle degenerate cases
        if self.odd_dim == 0 {
            // Purely even: Ber = det(A)
            return Some(matrix_determinant(&a));
        }

        if self.even_dim == 0 {
            // Purely odd: Ber = 1/det(D)
            let det_d = matrix_determinant(&d);
            if det_d.abs() < 1e-14 {
                return None;
            }
            return Some(1.0 / det_d);
        }

        // General case
        let det_d = matrix_determinant(&d);
        if det_d.abs() < 1e-14 {
            return None; // D is singular
        }

        let d_inv = matrix_inverse(&d)?;

        // Compute B * D^{-1} * C
        let b_dinv = matrix_multiply(&b, &d_inv);
        let b_dinv_c = matrix_multiply(&b_dinv, &c);

        // Compute A - B * D^{-1} * C
        let schur = matrix_subtract(&a, &b_dinv_c);

        let det_schur = matrix_determinant(&schur);

        Some(det_schur / det_d)
    }

    /// Matrix multiplication respecting grading
    pub fn super_multiply(&self, other: &SuperMatrix) -> SuperMatrix {
        assert_eq!(self.even_dim, other.even_dim);
        assert_eq!(self.odd_dim, other.odd_dim);

        let data = matrix_multiply(&self.data, &other.data);
        SuperMatrix {
            data,
            even_dim: self.even_dim,
            odd_dim: self.odd_dim,
        }
    }

    /// Super-commutator: [M, N]_super = MN - (-1)^{|M||N|} NM
    pub fn super_commutator(&self, other: &SuperMatrix) -> SuperMatrix {
        let mn = self.super_multiply(other);
        let nm = other.super_multiply(self);

        let sign = match (self.parity(), other.parity()) {
            (Some(Parity::Odd), Some(Parity::Odd)) => -1.0,
            _ => 1.0,
        };

        let data: Vec<Vec<f64>> = mn
            .data
            .iter()
            .zip(nm.data.iter())
            .map(|(row_mn, row_nm)| {
                row_mn
                    .iter()
                    .zip(row_nm.iter())
                    .map(|(x, y)| x - sign * y)
                    .collect()
            })
            .collect();

        SuperMatrix {
            data,
            even_dim: self.even_dim,
            odd_dim: self.odd_dim,
        }
    }

    /// Super-transpose with Koszul signs
    ///
    /// For supermatrices, the transpose involves signs on the off-diagonal blocks:
    /// [[A, B], [C, D]]^sT = [[A^T, -C^T], [B^T, D^T]]
    pub fn transpose(&self) -> SuperMatrix {
        let (a, b, c, d) = self.blocks();

        // Transpose each block
        let a_t = transpose_block(&a);
        let b_t = transpose_block(&b);
        let c_t = transpose_block(&c);
        let d_t = transpose_block(&d);

        // Apply Koszul sign to C^T (becomes upper-right)
        let neg_c_t = matrix_scale(-1.0, &c_t);

        // Reconstruct: [[A^T, -C^T], [B^T, D^T]]
        SuperMatrix::from_blocks(&a_t, &neg_c_t, &b_t, &d_t)
    }

    /// Check if matrix is even (parity-preserving): off-diagonal blocks are zero
    pub fn is_even(&self) -> bool {
        let (_, b, c, _) = self.blocks();
        is_zero_block(&b) && is_zero_block(&c)
    }

    /// Check if matrix is odd (parity-flipping): diagonal blocks are zero
    pub fn is_odd(&self) -> bool {
        let (a, _, _, d) = self.blocks();
        is_zero_block(&a) && is_zero_block(&d)
    }

    /// Determine parity: Even, Odd, or None (mixed)
    pub fn parity(&self) -> Option<Parity> {
        if self.is_even() {
            Some(Parity::Even)
        } else if self.is_odd() {
            Some(Parity::Odd)
        } else {
            None
        }
    }

    /// Add two supermatrices
    pub fn add(&self, other: &SuperMatrix) -> SuperMatrix {
        assert_eq!(self.even_dim, other.even_dim);
        assert_eq!(self.odd_dim, other.odd_dim);

        let data = matrix_add(&self.data, &other.data);
        SuperMatrix {
            data,
            even_dim: self.even_dim,
            odd_dim: self.odd_dim,
        }
    }

    /// Scale by scalar
    pub fn scale(&self, s: f64) -> SuperMatrix {
        let data = matrix_scale(s, &self.data);
        SuperMatrix {
            data,
            even_dim: self.even_dim,
            odd_dim: self.odd_dim,
        }
    }
}

/// Transpose a rectangular block
fn transpose_block(m: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if m.is_empty() {
        return vec![];
    }
    let rows = m.len();
    let cols = m[0].len();
    let mut t = vec![vec![0.0; rows]; cols];
    {
        let mut __iter = (0..rows).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..cols).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                t[j][i] = m[i][j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    t
}

/// Check if a block is effectively zero
fn is_zero_block(m: &[Vec<f64>]) -> bool {
    const TOL: f64 = 1e-12;
    {
        let mut __iter = (m).into_iter();
        loop {
            match __iter.next() {
                Some(row) => {
                    let mut __iter = (row).into_iter();
                    loop {
                        match __iter.next() {
                            Some(&val) => {
                                if val.abs() > TOL {
                                    return false;
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    true
}

// ============================================================================
// SuperLieAlgebra
// ============================================================================

/// A super Lie algebra with structure constants
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SuperLieAlgebra {
    pub even_dim: usize,
    pub odd_dim: usize,
    /// Structure constants C^k_{ij} for [e_i, e_j] = sum_k C^k_{ij} e_k
    /// Indexed as structure_constants[i][j][k]
    pub structure_constants: Vec<Vec<Vec<f64>>>,
    pub name: String,
}

impl SuperLieAlgebra {
    /// Total dimension
    pub fn total_dim(&self) -> usize {
        self.even_dim + self.odd_dim
    }

    /// Compute bracket [x, y]
    pub fn bracket(&self, x: &[f64], y: &[f64]) -> Vec<f64> {
        let n = self.total_dim();
        let mut result = vec![0.0; n];

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                result[k] +=
                                                    self.structure_constants[i][j][k] * x[i] * y[j];
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        result
    }

    /// Adjoint matrix: ad_x(y) = [x, y]
    pub fn ad_matrix(&self, x: &[f64]) -> Vec<Vec<f64>> {
        let n = self.total_dim();
        let mut ad = vec![vec![0.0; n]; n];

        // ad_x is the matrix such that ad_x * y = [x, y]
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(j) => {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(i) => {
                                                ad[k][j] +=
                                                    self.structure_constants[i][j][k] * x[i];
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        ad
    }

    /// Supertrace of a matrix with respect to this algebra's grading
    fn super_trace_matrix(&self, m: &[Vec<f64>]) -> f64 {
        let mut trace_even = 0.0;
        let mut trace_odd = 0.0;

        {
            let mut __iter = (0..self.even_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        trace_even += m[i][i];
                    }
                    None => break,
                }
            }
        }
        {
            let mut __iter = (0..self.odd_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        trace_odd += m[self.even_dim + i][self.even_dim + i];
                    }
                    None => break,
                }
            }
        }

        trace_even - trace_odd
    }

    /// Super-Killing form: B(X, Y) = str(ad_X * ad_Y)
    ///
    /// Uses SUPERTRACE, not ordinary trace
    pub fn super_killing_form(&self, x: &[f64], y: &[f64]) -> f64 {
        let ad_x = self.ad_matrix(x);
        let ad_y = self.ad_matrix(y);
        let ad_xy = matrix_multiply(&ad_x, &ad_y);
        self.super_trace_matrix(&ad_xy)
    }

    /// Compute the full super-Killing form matrix B_{ij} = B(e_i, e_j)
    pub fn super_killing_matrix(&self) -> Vec<Vec<f64>> {
        let n = self.total_dim();
        let mut b = vec![vec![0.0; n]; n];

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut ei = vec![0.0; n];
                        ei[i] = 1.0;

                        {
                            let mut __iter = (0..n).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        let mut ej = vec![0.0; n];
                                        ej[j] = 1.0;

                                        b[i][j] = self.super_killing_form(&ei, &ej);
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        b
    }

    /// Check if algebra is semisimple (non-degenerate Killing form)
    pub fn is_semisimple(&self) -> bool {
        let b = self.super_killing_matrix();
        let det = matrix_determinant(&b);
        det.abs() > 1e-10
    }

    /// Factory: osp(1|2) - the orthosymplectic superalgebra
    ///
    /// Generators: H, E, F (even), Q+, Q- (odd)
    /// even_dim = 3 (H, E, F), odd_dim = 2 (Q+, Q-)
    ///
    /// Non-zero brackets:
    /// [H, E] = 2E, [H, F] = -2F, [E, F] = H
    /// [H, Q+] = Q+, [H, Q-] = -Q-
    /// [E, Q-] = Q+, [F, Q+] = Q-
    /// {Q+, Q-} = H/2, {Q+, Q+} = E, {Q-, Q-} = -F
    pub fn osp_1_2() -> Self {
        let even_dim = 3; // H, E, F (indices 0, 1, 2)
        let odd_dim = 2; // Q+, Q- (indices 3, 4)
        let n = even_dim + odd_dim;

        let mut c = vec![vec![vec![0.0; n]; n]; n];

        // Even-even brackets (standard sl(2))
        // [H, E] = 2E
        c[0][1][1] = 2.0;
        c[1][0][1] = -2.0;

        // [H, F] = -2F
        c[0][2][2] = -2.0;
        c[2][0][2] = 2.0;

        // [E, F] = H
        c[1][2][0] = 1.0;
        c[2][1][0] = -1.0;

        // Even-odd brackets
        // [H, Q+] = Q+
        c[0][3][3] = 1.0;
        c[3][0][3] = -1.0;

        // [H, Q-] = -Q-
        c[0][4][4] = -1.0;
        c[4][0][4] = 1.0;

        // [E, Q-] = Q+
        c[1][4][3] = 1.0;
        c[4][1][3] = -1.0;

        // [F, Q+] = Q-
        c[2][3][4] = 1.0;
        c[3][2][4] = -1.0;

        // Odd-odd anticommutators (encoded as symmetric brackets)
        // {Q+, Q-} = H/2
        c[3][4][0] = 0.5;
        c[4][3][0] = 0.5;

        // {Q+, Q+} = E
        c[3][3][1] = 1.0;

        // {Q-, Q-} = -F
        c[4][4][2] = -1.0;

        Self {
            even_dim,
            odd_dim,
            structure_constants: c,
            name: "osp(1|2)".to_string(),
        }
    }

    /// Factory: gl(1|1) - the general linear superalgebra
    ///
    /// Generators: E (even), F (even), psi (odd), psi_bar (odd)
    /// even_dim = 2, odd_dim = 2
    ///
    /// Brackets:
    /// [E, psi] = psi, [E, psi_bar] = -psi_bar
    /// [F, everything] = 0 (central)
    /// {psi, psi_bar} = E + F
    pub fn gl_1_1() -> Self {
        let even_dim = 2; // E, F (indices 0, 1)
        let odd_dim = 2; // psi, psi_bar (indices 2, 3)
        let n = even_dim + odd_dim;

        let mut c = vec![vec![vec![0.0; n]; n]; n];

        // [E, psi] = psi
        c[0][2][2] = 1.0;
        c[2][0][2] = -1.0;

        // [E, psi_bar] = -psi_bar
        c[0][3][3] = -1.0;
        c[3][0][3] = 1.0;

        // {psi, psi_bar} = E + F
        c[2][3][0] = 1.0;
        c[2][3][1] = 1.0;
        c[3][2][0] = 1.0;
        c[3][2][1] = 1.0;

        Self {
            even_dim,
            odd_dim,
            structure_constants: c,
            name: "gl(1|1)".to_string(),
        }
    }
}

// ============================================================================
// SuperVielbein
// ============================================================================

/// Super-vielbein for super-Cartan geometry
///
/// The vielbein E^A_M maps coordinate indices M to frame indices A
/// in the super-tangent bundle.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SuperVielbein {
    /// Bosonic frame dimension
    pub bosonic_dim: usize,
    /// Fermionic frame dimension
    pub fermionic_dim: usize,
    /// The vielbein matrix E^A_M
    pub frame: SuperMatrix,
}

impl SuperVielbein {
    /// Construct super-metric: G = E^T eta E
    /// where eta is the flat super-metric (diag(1,...,1,-1,...,-1))
    pub fn super_metric(&self) -> SuperMatrix {
        let e_t = self.frame.transpose();

        // Flat super-metric: eta = diag(+1 for bosonic, -1 for fermionic)
        let total = self.frame.total_dim();
        let mut eta_data = vec![vec![0.0; total]; total];
        {
            let mut __iter = (0..self.bosonic_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        eta_data[i][i] = 1.0;
                    }
                    None => break,
                }
            }
        }
        {
            let mut __iter = (0..self.fermionic_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        eta_data[self.bosonic_dim + i][self.bosonic_dim + i] = -1.0;
                    }
                    None => break,
                }
            }
        }
        let eta = SuperMatrix {
            data: eta_data,
            even_dim: self.bosonic_dim,
            odd_dim: self.fermionic_dim,
        };

        // G = E^T * eta * E
        let eta_e = eta.super_multiply(&self.frame);
        e_t.super_multiply(&eta_e)
    }

    /// Compute a torsion scalar ||T||^2
    ///
    /// This is a simplified measure - full torsion computation requires
    /// connection and exterior derivatives.
    pub fn super_torsion_scalar(&self) -> f64 {
        // Simplified: measure deviation from identity frame
        let id = SuperMatrix::identity(self.bosonic_dim, self.fermionic_dim);
        let diff = matrix_subtract(&self.frame.data, &id.data);

        let mut norm_sq = 0.0;
        {
            let mut __iter = (&diff).into_iter();
            loop {
                match __iter.next() {
                    Some(row) => {
                        let mut __iter = (row).into_iter();
                        loop {
                            match __iter.next() {
                                Some(&val) => {
                                    norm_sq += val * val;
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        norm_sq
    }

    /// Compute inverse vielbein
    pub fn inverse(&self) -> Option<SuperVielbein> {
        let inv_data = matrix_inverse(&self.frame.data)?;
        Some(SuperVielbein {
            bosonic_dim: self.bosonic_dim,
            fermionic_dim: self.fermionic_dim,
            frame: SuperMatrix {
                data: inv_data,
                even_dim: self.bosonic_dim,
                odd_dim: self.fermionic_dim,
            },
        })
    }
}

// ============================================================================
// Majorana Positivity
// ============================================================================

/// Method used to establish sign-free property
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MajoranaMethod {
    ReflectionPositivity,
    KramersPositivity,
    None,
}

/// Result of Majorana positivity check
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MajoranaPositivityResult {
    pub is_sign_free: bool,
    pub method: MajoranaMethod,
    pub evidence: String,
}

/// Check Majorana positivity conditions for a Hamiltonian
///
/// A Hamiltonian is "sign-free" (stoquastic) if it can be written
/// in a basis where all off-diagonal elements are non-positive.
///
/// Two main checks:
/// 1. Reflection positivity: H = H_0 + H_1 where H_1 has Majorana reflection
/// 2. Kramers positivity: exists antiunitary T with T^2 = -1 and [T, H] = 0
pub fn check_majorana_positivity(hamiltonian: &SuperMatrix) -> MajoranaPositivityResult {
    // Check 1: Reflection positivity via off-diagonal analysis
    // For the bosonic block, check if off-diagonals are non-positive
    let (a, _b, _c, d) = hamiltonian.blocks();

    let bosonic_stoquastic = check_stoquastic_block(&a);
    let fermionic_stoquastic = check_stoquastic_block(&d);

    if bosonic_stoquastic && fermionic_stoquastic {
        // Additional check: Kramers-like structure
        // A Hamiltonian with time-reversal symmetry T with T^2 = -1
        // has Kramers degeneracy protecting against the sign problem

        let has_kramers = check_kramers_structure(hamiltonian);

        if has_kramers {
            return MajoranaPositivityResult {
                is_sign_free: true,
                method: MajoranaMethod::KramersPositivity,
                evidence: "Hamiltonian has Kramers structure with T^2 = -1".to_string(),
            };
        }

        return MajoranaPositivityResult {
            is_sign_free: true,
            method: MajoranaMethod::ReflectionPositivity,
            evidence: "Off-diagonal matrix elements are non-positive in both sectors".to_string(),
        };
    }

    // Check for frustrated (non-stoquastic) structure
    let frustration_measure = compute_frustration(&a, &d);

    MajoranaPositivityResult {
        is_sign_free: false,
        method: MajoranaMethod::None,
        evidence: format!(
            "Positive off-diagonal elements detected. Frustration measure: {:.4}",
            frustration_measure
        ),
    }
}

/// Check if a block is stoquastic (off-diagonals <= 0)
fn check_stoquastic_block(m: &[Vec<f64>]) -> bool {
    const TOL: f64 = 1e-12;
    {
        let mut __iter = (m.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, row)) => {
                    let mut __iter = (row.iter().enumerate()).into_iter();
                    loop {
                        match __iter.next() {
                            Some((j, &val)) => {
                                if i != j && val > TOL {
                                    return false;
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    true
}

/// Check for Kramers-like structure
/// This is a simplified check - true Kramers requires antiunitary T
fn check_kramers_structure(h: &SuperMatrix) -> bool {
    // Check: is the fermionic dimension even? (necessary for Kramers)
    if !h.odd_dim.is_multiple_of(2) {
        return false;
    }

    // Check: does the Hamiltonian have the right symmetry structure?
    // For true Kramers: [H, T] = 0 where T is antiunitary with T^2 = -1
    // Simplified proxy: check if H is real and has paired fermionic structure

    // Reality check
    let (a, b, c, d) = h.blocks();

    // Check symmetry of fermionic block
    // For Kramers, D should have a specific paired structure
    if h.odd_dim >= 2 {
        // Check if D has block-diagonal structure suggesting pairing
        {
            let mut __iter = (0..(h.odd_dim / 2)).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let i1 = 2 * i;
                        let i2 = 2 * i + 1;
                        // Kramers pairs should have related structure
                        if (d[i1][i1] - d[i2][i2]).abs() > 1e-10 {
                            return false;
                        }
                    }
                    None => break,
                }
            }
        }
    }

    // Check if off-diagonal blocks have conjugate structure
    // B should be related to -C^T for Kramers
    let c_t = transpose_block(&c);
    {
        let mut __iter = (0..a.len()).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    {
                        let mut __iter = (0..c_t.first().map_or(0, |r| r.len())).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    if i < b.len()
                                        && j < b.first().map_or(0, |r| r.len())
                                        && (b[i][j] + c_t[i][j]).abs() > 1e-10
                                    {
                                        // Not Kramers structure
                                        return false;
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    true
}

/// Compute frustration measure (how far from stoquastic)
fn compute_frustration(a: &[Vec<f64>], d: &[Vec<f64>]) -> f64 {
    let mut positive_offdiag = 0.0;
    let mut total_offdiag = 0.0;

    {
        let mut __iter = (a.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, row)) => {
                    let mut __iter = (row.iter().enumerate()).into_iter();
                    loop {
                        match __iter.next() {
                            Some((j, &val)) => {
                                if i != j {
                                    total_offdiag += val.abs();
                                    if val > 0.0 {
                                        positive_offdiag += val;
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (d.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, row)) => {
                    let mut __iter = (row.iter().enumerate()).into_iter();
                    loop {
                        match __iter.next() {
                            Some((j, &val)) => {
                                if i != j {
                                    total_offdiag += val.abs();
                                    if val > 0.0 {
                                        positive_offdiag += val;
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    if total_offdiag < 1e-14 {
        0.0
    } else {
        positive_offdiag / total_offdiag
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    fn approx_eq(a: f64, b: f64) -> bool {
        (a - b).abs() < TOL
    }

    fn matrices_approx_eq(a: &[Vec<f64>], b: &[Vec<f64>]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        {
            let mut __iter = (a.iter().zip(b.iter())).into_iter();
            loop {
                match __iter.next() {
                    Some((row_a, row_b)) => {
                        if row_a.len() != row_b.len() {
                            return false;
                        }
                        {
                            let mut __iter = (row_a.iter().zip(row_b.iter())).into_iter();
                            loop {
                                match __iter.next() {
                                    Some((&va, &vb)) => {
                                        if !approx_eq(va, vb) {
                                            return false;
                                        }
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        true
    }

    // Test 1: SuperMatrix identity * identity = identity
    #[test]
    fn test_identity_times_identity() {
        let id = SuperMatrix::identity(2, 2);
        let result = id.super_multiply(&id);
        assert!(matrices_approx_eq(&result.data, &id.data));
    }

    // Test 2: from_blocks and blocks roundtrip
    #[test]
    fn test_blocks_roundtrip() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = vec![vec![9.0, 10.0], vec![11.0, 12.0]];
        let d = vec![vec![13.0, 14.0], vec![15.0, 16.0]];

        let sm = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let (a2, b2, c2, d2) = sm.blocks();

        assert!(matrices_approx_eq(&a, &a2));
        assert!(matrices_approx_eq(&b, &b2));
        assert!(matrices_approx_eq(&c, &c2));
        assert!(matrices_approx_eq(&d, &d2));
    }

    // Test 3: Supertrace of identity = even_dim - odd_dim
    #[test]
    fn test_supertrace_identity() {
        let id = SuperMatrix::identity(3, 2);
        assert!(approx_eq(id.supertrace(), 3.0 - 2.0));

        let id2 = SuperMatrix::identity(5, 3);
        assert!(approx_eq(id2.supertrace(), 5.0 - 3.0));
    }

    // Test 4: Supertrace linearity
    #[test]
    fn test_supertrace_linearity() {
        let a_block = vec![vec![1.0, 0.0], vec![0.0, 2.0]];
        let b_block = vec![vec![0.0], vec![0.0]];
        let c_block = vec![vec![0.0, 0.0]];
        let d_block = vec![vec![3.0]];

        let m = SuperMatrix::from_blocks(&a_block, &b_block, &c_block, &d_block);

        let a2 = vec![vec![4.0, 0.0], vec![0.0, 5.0]];
        let d2 = vec![vec![6.0]];
        let n = SuperMatrix::from_blocks(&a2, &b_block, &c_block, &d2);

        let alpha = 2.0;
        let beta = 3.0;

        let am = m.scale(alpha);
        let bn = n.scale(beta);
        let sum = am.add(&bn);

        let str_sum = sum.supertrace();
        let expected = alpha * m.supertrace() + beta * n.supertrace();

        assert!(approx_eq(str_sum, expected));
    }

    // Test 5: Berezinian of identity = 1.0
    #[test]
    fn test_berezinian_identity() {
        let id = SuperMatrix::identity(2, 2);
        assert!(approx_eq(id.berezinian().unwrap(), 1.0));

        let id2 = SuperMatrix::identity(3, 1);
        assert!(approx_eq(id2.berezinian().unwrap(), 1.0));
    }

    // Test 6: Berezinian of block-diagonal = det(A)/det(D)
    #[test]
    fn test_berezinian_block_diagonal() {
        let a = vec![vec![2.0, 0.0], vec![0.0, 3.0]];
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![5.0]];

        let sm = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let ber = sm.berezinian().unwrap();

        // det(A) = 6, det(D) = 5, Ber = 6/5 = 1.2
        assert!(approx_eq(ber, 6.0 / 5.0));
    }

    // Test 7: Berezinian multiplicativity
    #[test]
    fn test_berezinian_multiplicativity() {
        let a1 = vec![vec![2.0, 1.0], vec![0.0, 3.0]];
        let d1 = vec![vec![2.0]];
        let b1 = vec![vec![0.0], vec![0.0]];
        let c1 = vec![vec![0.0, 0.0]];
        let m = SuperMatrix::from_blocks(&a1, &b1, &c1, &d1);

        let a2 = vec![vec![1.0, 1.0], vec![0.0, 2.0]];
        let d2 = vec![vec![3.0]];
        let n = SuperMatrix::from_blocks(&a2, &b1, &c1, &d2);

        let mn = m.super_multiply(&n);

        let ber_m = m.berezinian().unwrap();
        let ber_n = n.berezinian().unwrap();
        let ber_mn = mn.berezinian().unwrap();

        assert!(approx_eq(ber_mn, ber_m * ber_n));
    }

    // Test 8: Berezinian returns None for singular D
    #[test]
    fn test_berezinian_singular_d() {
        let a = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let b = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let c = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let d = vec![vec![0.0, 0.0], vec![0.0, 0.0]]; // Singular

        let sm = SuperMatrix::from_blocks(&a, &b, &c, &d);
        assert!(sm.berezinian().is_none());
    }

    // Test 9: Super-commutator of even matrices = standard commutator
    #[test]
    fn test_super_commutator_even() {
        let a1 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let a2 = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let zero = vec![vec![0.0]];
        let d_zero = vec![vec![0.0]];

        let m = SuperMatrix::from_blocks(&a1, &zero, &transpose_block(&zero), &d_zero);
        let n = SuperMatrix::from_blocks(&a2, &zero, &transpose_block(&zero), &d_zero);

        let comm = m.super_commutator(&n);

        // For even matrices, [M,N] = MN - NM
        let mn = m.super_multiply(&n);
        let nm = n.super_multiply(&m);
        let expected = matrix_subtract(&mn.data, &nm.data);

        assert!(matrices_approx_eq(&comm.data, &expected));
    }

    // Test 10: Super-commutator anticommutativity for odd matrices
    #[test]
    fn test_super_commutator_odd_anticomm() {
        // Odd matrix: diagonal blocks are zero
        let zero22 = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let b1 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let c1 = vec![vec![5.0, 6.0], vec![7.0, 8.0]];

        let m = SuperMatrix::from_blocks(&zero22, &b1, &c1, &zero22);

        let b2 = vec![vec![2.0, 1.0], vec![4.0, 3.0]];
        let c2 = vec![vec![6.0, 5.0], vec![8.0, 7.0]];

        let n = SuperMatrix::from_blocks(&zero22, &b2, &c2, &zero22);

        assert!(m.is_odd());
        assert!(n.is_odd());

        let comm_mn = m.super_commutator(&n);
        let comm_nm = n.super_commutator(&m);

        // For odd-odd: [M,N] = MN - (-1)NM = MN + NM (anticommutator)
        // So [M,N] = [N,M] (symmetric, not antisymmetric)
        assert!(matrices_approx_eq(&comm_mn.data, &comm_nm.data));
    }

    // Test 11: Super-commutator formula [M,N] = MN - (-1)^{|M||N|}NM
    #[test]
    fn test_super_commutator_formula() {
        // Even * Odd case
        let a1 = vec![vec![1.0, 0.0], vec![0.0, 2.0]];
        let zero_b = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let zero_c = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let d1 = vec![vec![3.0, 0.0], vec![0.0, 4.0]];

        let even = SuperMatrix::from_blocks(&a1, &zero_b, &zero_c, &d1);
        assert!(even.is_even());

        let zero22 = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let b2 = vec![vec![1.0, 1.0], vec![1.0, 1.0]];
        let c2 = vec![vec![1.0, 1.0], vec![1.0, 1.0]];

        let odd = SuperMatrix::from_blocks(&zero22, &b2, &c2, &zero22);
        assert!(odd.is_odd());

        let comm = even.super_commutator(&odd);

        // Even * Odd: sign = 1, so [E,O] = EO - OE (standard commutator)
        let eo = even.super_multiply(&odd);
        let oe = odd.super_multiply(&even);
        let expected = matrix_subtract(&eo.data, &oe.data);

        assert!(matrices_approx_eq(&comm.data, &expected));
    }

    // Test 12: Super-transpose involution
    #[test]
    fn test_super_transpose_involution() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = vec![vec![9.0, 10.0], vec![11.0, 12.0]];
        let d = vec![vec![13.0, 14.0], vec![15.0, 16.0]];

        let m = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let m_t = m.transpose();
        let m_tt = m_t.transpose();

        assert!(matrices_approx_eq(&m.data, &m_tt.data));
    }

    // Test 13: Parity detection
    #[test]
    fn test_parity_detection() {
        // Even matrix
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let zero_b = vec![vec![0.0], vec![0.0]];
        let zero_c = vec![vec![0.0, 0.0]];
        let d = vec![vec![5.0]];

        let even = SuperMatrix::from_blocks(&a, &zero_b, &zero_c, &d);
        assert_eq!(even.parity(), Some(Parity::Even));

        // Odd matrix
        let zero22 = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let b = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let c = vec![vec![5.0, 6.0], vec![7.0, 8.0]];

        let odd = SuperMatrix::from_blocks(&zero22, &b, &c, &zero22);
        assert_eq!(odd.parity(), Some(Parity::Odd));

        // Mixed
        let mixed = SuperMatrix::from_blocks(&a, &b, &c, &d);
        assert_eq!(mixed.parity(), None);
    }

    // Test 14: osp(1|2) bracket
    #[test]
    fn test_osp_bracket() {
        let osp = SuperLieAlgebra::osp_1_2();

        // [H, E] = 2E
        let h = vec![1.0, 0.0, 0.0, 0.0, 0.0];
        let e = vec![0.0, 1.0, 0.0, 0.0, 0.0];
        let result = osp.bracket(&h, &e);

        assert!(approx_eq(result[1], 2.0)); // E coefficient
        {
            let mut __iter = (result.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, &r)) => {
                        if i != 1 {
                            assert!(approx_eq(r, 0.0));
                        }
                    }
                    None => break,
                }
            }
        }
    }

    // Test 15: gl(1|1) bracket
    #[test]
    fn test_gl_bracket() {
        let gl = SuperLieAlgebra::gl_1_1();

        // [E, psi] = psi
        let e_vec = vec![1.0, 0.0, 0.0, 0.0];
        let psi = vec![0.0, 0.0, 1.0, 0.0];
        let result = gl.bracket(&e_vec, &psi);

        assert!(approx_eq(result[2], 1.0)); // psi coefficient
    }

    // Test 16: Super-Killing form symmetry
    #[test]
    fn test_killing_symmetry() {
        let osp = SuperLieAlgebra::osp_1_2();

        let x = vec![1.0, 2.0, -1.0, 0.5, 0.3];
        let y = vec![0.5, -1.0, 2.0, 0.1, -0.2];

        let bxy = osp.super_killing_form(&x, &y);
        let byx = osp.super_killing_form(&y, &x);

        assert!(approx_eq(bxy, byx));
    }

    // Test 17: Super-Killing form uses supertrace
    #[test]
    fn test_killing_uses_supertrace() {
        let osp = SuperLieAlgebra::osp_1_2();

        // The Killing form B(X,Y) = str(ad_X * ad_Y)
        // For osp(1|2), the supertrace should give different results than trace

        let x = vec![1.0, 0.0, 0.0, 0.0, 0.0]; // H
        let y = vec![1.0, 0.0, 0.0, 0.0, 0.0]; // H

        let ad_x = osp.ad_matrix(&x);
        let ad_y = osp.ad_matrix(&y);
        let ad_xy = matrix_multiply(&ad_x, &ad_y);

        let ordinary_trace = matrix_trace(&ad_xy);
        let super_trace = osp.super_trace_matrix(&ad_xy);

        // They should differ because supertrace = tr(even) - tr(odd)
        // (unless the odd block is zero)
        let killing = osp.super_killing_form(&x, &y);
        assert!(approx_eq(killing, super_trace));
    }

    // Test 18: osp(1|2) is semisimple
    #[test]
    fn test_osp_semisimple() {
        let osp = SuperLieAlgebra::osp_1_2();
        assert!(osp.is_semisimple());
    }

    // Test 19: gl(1|1) is NOT semisimple
    #[test]
    fn test_gl_not_semisimple() {
        let gl = SuperLieAlgebra::gl_1_1();
        // gl(1|1) has an abelian ideal (F is central), so Killing form is degenerate
        assert!(!gl.is_semisimple());
    }

    // Test 20: SuperVielbein super-metric computation
    #[test]
    fn test_super_metric() {
        let frame = SuperMatrix::identity(2, 1);
        let vielbein = SuperVielbein {
            bosonic_dim: 2,
            fermionic_dim: 1,
            frame,
        };

        let g = vielbein.super_metric();

        // For identity frame: G = I^T * eta * I = eta = diag(1,1,-1)
        assert!(approx_eq(g.data[0][0], 1.0));
        assert!(approx_eq(g.data[1][1], 1.0));
        assert!(approx_eq(g.data[2][2], -1.0));
    }

    // Test 21: Matrix determinant 2x2, 3x3
    #[test]
    fn test_determinant() {
        let m2 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        assert!(approx_eq(matrix_determinant(&m2), -2.0));

        let m3 = vec![
            vec![1.0, 2.0, 3.0],
            vec![4.0, 5.0, 6.0],
            vec![7.0, 8.0, 10.0],
        ];
        assert!(approx_eq(matrix_determinant(&m3), -3.0));
    }

    // Test 22: Matrix inverse correctness
    #[test]
    fn test_matrix_inverse() {
        let m = vec![vec![4.0, 7.0], vec![2.0, 6.0]];
        let inv = matrix_inverse(&m).unwrap();
        let product = matrix_multiply(&m, &inv);

        let id = identity_matrix(2);
        assert!(matrices_approx_eq(&product, &id));
    }

    // Test 23: Majorana positivity - trivially positive
    #[test]
    fn test_majorana_positive() {
        // Stoquastic Hamiltonian: diagonal with non-positive off-diagonals
        let a = vec![vec![2.0, -1.0], vec![-1.0, 3.0]];
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![1.0]];

        let h = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let result = check_majorana_positivity(&h);

        assert!(result.is_sign_free);
    }

    // Test 24: Majorana positivity - frustrated (non-positive)
    #[test]
    fn test_majorana_frustrated() {
        // Frustrated: positive off-diagonal elements
        let a = vec![vec![2.0, 1.0], vec![1.0, 3.0]]; // +1 off-diagonal
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![1.0]];

        let h = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let result = check_majorana_positivity(&h);

        assert!(!result.is_sign_free);
        assert!(result.evidence.contains("Positive off-diagonal"));
    }

    // Test 25: Berezinian sign tracking
    #[test]
    fn test_berezinian_sign() {
        // Create matrix with negative Berezinian
        let a = vec![vec![-2.0, 0.0], vec![0.0, 1.0]];
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![1.0]];

        let sm = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let ber = sm.berezinian().unwrap();

        // det(A) = -2, det(D) = 1, Ber = -2
        assert!(ber < 0.0);
        assert!(approx_eq(ber, -2.0));
    }

    // Test 26: str(MN) = str(NM) - cyclic property of supertrace
    #[test]
    fn test_supertrace_cyclic() {
        let a1 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let d1 = vec![vec![5.0]];
        let b1 = vec![vec![0.5], vec![0.6]];
        let c1 = vec![vec![0.7, 0.8]];

        let m = SuperMatrix::from_blocks(&a1, &b1, &c1, &d1);

        let a2 = vec![vec![2.0, 1.0], vec![1.0, 3.0]];
        let d2 = vec![vec![4.0]];
        let b2 = vec![vec![0.1], vec![0.2]];
        let c2 = vec![vec![0.3, 0.4]];

        let n = SuperMatrix::from_blocks(&a2, &b2, &c2, &d2);

        let mn = m.super_multiply(&n);
        let nm = n.super_multiply(&m);

        assert!(approx_eq(mn.supertrace(), nm.supertrace()));
    }

    // Test 27: det and Ber agree for purely even matrices (odd_dim = 0)
    #[test]
    fn test_berezinian_equals_det_for_even() {
        let a = vec![
            vec![1.0, 2.0, 0.0],
            vec![3.0, 4.0, 1.0],
            vec![0.0, 1.0, 2.0],
        ];

        // Purely even supermatrix (no odd part)
        let sm = SuperMatrix {
            data: a.clone(),
            even_dim: 3,
            odd_dim: 0,
        };

        let det = matrix_determinant(&a);
        let ber = sm.berezinian().unwrap();

        assert!(approx_eq(det, ber));
    }

    // Additional test: Parity flip
    #[test]
    fn test_parity_flip() {
        assert_eq!(Parity::Even.flip(), Parity::Odd);
        assert_eq!(Parity::Odd.flip(), Parity::Even);
    }

    // Additional test: Koszul sign
    #[test]
    fn test_koszul_sign() {
        assert_eq!(Parity::Even.koszul_sign(Parity::Even), 1);
        assert_eq!(Parity::Even.koszul_sign(Parity::Odd), 1);
        assert_eq!(Parity::Odd.koszul_sign(Parity::Even), 1);
        assert_eq!(Parity::Odd.koszul_sign(Parity::Odd), -1);
    }

    // Additional test: Total dimension
    #[test]
    fn test_total_dim() {
        let sm = SuperMatrix::new(3, 2);
        assert_eq!(sm.total_dim(), 5);
    }

    // Additional test: SuperVielbein inverse
    #[test]
    fn test_vielbein_inverse() {
        let a = vec![vec![2.0, 0.0], vec![0.0, 3.0]];
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![4.0]];

        let frame = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let vielbein = SuperVielbein {
            bosonic_dim: 2,
            fermionic_dim: 1,
            frame,
        };

        let inv = vielbein.inverse().unwrap();
        let product = vielbein.frame.super_multiply(&inv.frame);
        let id = SuperMatrix::identity(2, 1);

        assert!(matrices_approx_eq(&product.data, &id.data));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_4__supergeometry.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__supergeometry.rs bytes=50765 sha256=3768171de6221da756aea2c28de4d269cfea76209a7a4f9369e508408e62ddd4

use serde::{Deserialize, Serialize};

pub use crate::ascent::lambdas::l097::linear::Parity;

pub fn matrix_determinant(m: &[Vec<f64>]) -> f64 {
    let n = m.len();
    if n == 0 {
        return 1.0;
    }
    if n == 1 {
        return m[0][0];
    }
    if n == 2 {
        return m[0][0] * m[1][1] - m[0][1] * m[1][0];
    }

    let mut a: Vec<Vec<f64>> = m.to_vec();
    let mut sign = 1.0;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    let mut max_val = a[k][k].abs();
                    let mut max_row = k;
                    {
                        let mut __iter = ((k + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    if a[i][k].abs() > max_val {
                                        max_val = a[i][k].abs();
                                        max_row = i;
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    if max_val < 1e-14 {
                        return 0.0; // Singular matrix
                    }

                    if max_row != k {
                        a.swap(k, max_row);
                        sign = -sign;
                    }

                    {
                        let mut __iter = ((k + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    let factor = a[i][k] / a[k][k];
                                    {
                                        let mut __iter = (k..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(j) => {
                                                    a[i][j] -= factor * a[k][j];
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    let mut det = sign;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    det *= a[i][i];
                }
                None => break,
            }
        }
    }
    det
}

pub fn matrix_inverse(m: &[Vec<f64>]) -> Option<Vec<Vec<f64>>> {
    let n = m.len();
    if n == 0 {
        return Some(vec![]);
    }

    let mut aug: Vec<Vec<f64>> = m
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut new_row = row.clone();
            {
                let mut __iter = (0..n).into_iter();
                loop {
                    match __iter.next() {
                        Some(j) => {
                            new_row.push(if i == j { 1.0 } else { 0.0 });
                        }
                        None => break,
                    }
                }
            }
            new_row
        })
        .collect();

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    let mut max_val = aug[k][k].abs();
                    let mut max_row = k;
                    {
                        let mut __iter = ((k + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    if aug[i][k].abs() > max_val {
                                        max_val = aug[i][k].abs();
                                        max_row = i;
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    if max_val < 1e-14 {
                        return None; // Singular
                    }

                    if max_row != k {
                        aug.swap(k, max_row);
                    }

                    let pivot = aug[k][k];
                    {
                        let mut __iter = (0..(2 * n)).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    aug[k][j] /= pivot;
                                }
                                None => break,
                            }
                        }
                    }

                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    if i != k {
                                        let factor = aug[i][k];
                                        {
                                            let mut __iter = (0..(2 * n)).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(j) => {
                                                        aug[i][j] -= factor * aug[k][j];
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    let inv: Vec<Vec<f64>> = aug.iter().map(|row| row[n..].to_vec()).collect();
    Some(inv)
}

pub fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let m = a.len();
    let n = a[0].len();
    let p = b[0].len();

    let mut result = vec![vec![0.0; p]; m];
    {
        let mut __iter = (0..m).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..p).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut __iter = (0..n).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(k) => {
                                            result[i][j] += a[i][k] * b[k][j];
                                        }
                                        None => break,
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    result
}

pub fn matrix_subtract(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    a.iter()
        .zip(b.iter())
        .map(|(row_a, row_b)| row_a.iter().zip(row_b.iter()).map(|(x, y)| x - y).collect())
        .collect()
}

fn matrix_add(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    a.iter()
        .zip(b.iter())
        .map(|(row_a, row_b)| row_a.iter().zip(row_b.iter()).map(|(x, y)| x + y).collect())
        .collect()
}

fn matrix_scale(s: f64, m: &[Vec<f64>]) -> Vec<Vec<f64>> {
    m.iter()
        .map(|row| row.iter().map(|x| s * x).collect())
        .collect()
}

fn matrix_trace(m: &[Vec<f64>]) -> f64 {
    let mut t = 0.0;
    {
        let mut __iter = (m.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, row)) => {
                    if i < row.len() {
                        t += row[i];
                    }
                }
                None => break,
            }
        }
    }
    t
}

#[allow(dead_code)]
fn identity_matrix(n: usize) -> Vec<Vec<f64>> {
    let mut m = vec![vec![0.0; n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    m[i][i] = 1.0;
                }
                None => break,
            }
        }
    }
    m
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SuperMatrix {
    pub data: Vec<Vec<f64>>,
    pub even_dim: usize,
    pub odd_dim: usize,
}

impl SuperMatrix {
    pub fn new(even_dim: usize, odd_dim: usize) -> Self {
        let total = even_dim + odd_dim;
        Self {
            data: vec![vec![0.0; total]; total],
            even_dim,
            odd_dim,
        }
    }

    pub fn identity(even_dim: usize, odd_dim: usize) -> Self {
        let total = even_dim + odd_dim;
        let mut data = vec![vec![0.0; total]; total];
        {
            let mut __iter = (0..total).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        data[i][i] = 1.0;
                    }
                    None => break,
                }
            }
        }
        Self {
            data,
            even_dim,
            odd_dim,
        }
    }

    pub fn from_blocks(a: &[Vec<f64>], b: &[Vec<f64>], c: &[Vec<f64>], d: &[Vec<f64>]) -> Self {
        let even_dim = a.len();
        let odd_dim = d.len();
        let total = even_dim + odd_dim;

        let mut data = vec![vec![0.0; total]; total];

        {
            let mut __iter = (0..even_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..even_dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data[i][j] = a[i][j];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        {
            let mut __iter = (0..even_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..odd_dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data[i][even_dim + j] = b[i][j];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        {
            let mut __iter = (0..odd_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..even_dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data[even_dim + i][j] = c[i][j];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        {
            let mut __iter = (0..odd_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..odd_dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data[even_dim + i][even_dim + j] = d[i][j];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        Self {
            data,
            even_dim,
            odd_dim,
        }
    }

    pub fn blocks(&self) -> (Vec<Vec<f64>>, Vec<Vec<f64>>, Vec<Vec<f64>>, Vec<Vec<f64>>) {
        let ed = self.even_dim;
        let od = self.odd_dim;

        let a: Vec<Vec<f64>> = (0..ed)
            .map(|i| (0..ed).map(|j| self.data[i][j]).collect())
            .collect();

        let b: Vec<Vec<f64>> = (0..ed)
            .map(|i| (0..od).map(|j| self.data[i][ed + j]).collect())
            .collect();

        let c: Vec<Vec<f64>> = (0..od)
            .map(|i| (0..ed).map(|j| self.data[ed + i][j]).collect())
            .collect();

        let d: Vec<Vec<f64>> = (0..od)
            .map(|i| (0..od).map(|j| self.data[ed + i][ed + j]).collect())
            .collect();

        (a, b, c, d)
    }

    pub fn total_dim(&self) -> usize {
        self.even_dim + self.odd_dim
    }

    pub fn supertrace(&self) -> f64 {
        let (a, _, _, d) = self.blocks();
        matrix_trace(&a) - matrix_trace(&d)
    }

    pub fn berezinian(&self) -> Option<f64> {
        let (a, b, c, d) = self.blocks();

        if self.odd_dim == 0 {
            return Some(matrix_determinant(&a));
        }

        if self.even_dim == 0 {
            let det_d = matrix_determinant(&d);
            if det_d.abs() < 1e-14 {
                return None;
            }
            return Some(1.0 / det_d);
        }

        let det_d = matrix_determinant(&d);
        if det_d.abs() < 1e-14 {
            return None; // D is singular
        }

        let d_inv = matrix_inverse(&d)?;

        let b_dinv = matrix_multiply(&b, &d_inv);
        let b_dinv_c = matrix_multiply(&b_dinv, &c);

        let schur = matrix_subtract(&a, &b_dinv_c);

        let det_schur = matrix_determinant(&schur);

        Some(det_schur / det_d)
    }

    pub fn super_multiply(&self, other: &SuperMatrix) -> SuperMatrix {
        assert_eq!(self.even_dim, other.even_dim);
        assert_eq!(self.odd_dim, other.odd_dim);

        let data = matrix_multiply(&self.data, &other.data);
        SuperMatrix {
            data,
            even_dim: self.even_dim,
            odd_dim: self.odd_dim,
        }
    }

    pub fn super_commutator(&self, other: &SuperMatrix) -> SuperMatrix {
        let mn = self.super_multiply(other);
        let nm = other.super_multiply(self);

        let sign = match (self.parity(), other.parity()) {
            (Some(Parity::Odd), Some(Parity::Odd)) => -1.0,
            _ => 1.0,
        };

        let data: Vec<Vec<f64>> = mn
            .data
            .iter()
            .zip(nm.data.iter())
            .map(|(row_mn, row_nm)| {
                row_mn
                    .iter()
                    .zip(row_nm.iter())
                    .map(|(x, y)| x - sign * y)
                    .collect()
            })
            .collect();

        SuperMatrix {
            data,
            even_dim: self.even_dim,
            odd_dim: self.odd_dim,
        }
    }

    pub fn transpose(&self) -> SuperMatrix {
        let (a, b, c, d) = self.blocks();

        let a_t = transpose_block(&a);
        let b_t = transpose_block(&b);
        let c_t = transpose_block(&c);
        let d_t = transpose_block(&d);

        let neg_c_t = matrix_scale(-1.0, &c_t);

        SuperMatrix::from_blocks(&a_t, &neg_c_t, &b_t, &d_t)
    }

    pub fn is_even(&self) -> bool {
        let (_, b, c, _) = self.blocks();
        is_zero_block(&b) && is_zero_block(&c)
    }

    pub fn is_odd(&self) -> bool {
        let (a, _, _, d) = self.blocks();
        is_zero_block(&a) && is_zero_block(&d)
    }

    pub fn parity(&self) -> Option<Parity> {
        if self.is_even() {
            Some(Parity::Even)
        } else if self.is_odd() {
            Some(Parity::Odd)
        } else {
            None
        }
    }

    pub fn add(&self, other: &SuperMatrix) -> SuperMatrix {
        assert_eq!(self.even_dim, other.even_dim);
        assert_eq!(self.odd_dim, other.odd_dim);

        let data = matrix_add(&self.data, &other.data);
        SuperMatrix {
            data,
            even_dim: self.even_dim,
            odd_dim: self.odd_dim,
        }
    }

    pub fn scale(&self, s: f64) -> SuperMatrix {
        let data = matrix_scale(s, &self.data);
        SuperMatrix {
            data,
            even_dim: self.even_dim,
            odd_dim: self.odd_dim,
        }
    }
}

fn transpose_block(m: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if m.is_empty() {
        return vec![];
    }
    let rows = m.len();
    let cols = m[0].len();
    let mut t = vec![vec![0.0; rows]; cols];
    {
        let mut __iter = (0..rows).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..cols).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                t[j][i] = m[i][j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    t
}

fn is_zero_block(m: &[Vec<f64>]) -> bool {
    const TOL: f64 = 1e-12;
    {
        let mut __iter = (m).into_iter();
        loop {
            match __iter.next() {
                Some(row) => {
                    let mut __iter = (row).into_iter();
                    loop {
                        match __iter.next() {
                            Some(&val) => {
                                if val.abs() > TOL {
                                    return false;
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    true
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SuperLieAlgebra {
    pub even_dim: usize,
    pub odd_dim: usize,
    pub structure_constants: Vec<Vec<Vec<f64>>>,
    pub name: String,
}

impl SuperLieAlgebra {
    pub fn total_dim(&self) -> usize {
        self.even_dim + self.odd_dim
    }

    pub fn bracket(&self, x: &[f64], y: &[f64]) -> Vec<f64> {
        let n = self.total_dim();
        let mut result = vec![0.0; n];

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                result[k] +=
                                                    self.structure_constants[i][j][k] * x[i] * y[j];
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        result
    }

    pub fn ad_matrix(&self, x: &[f64]) -> Vec<Vec<f64>> {
        let n = self.total_dim();
        let mut ad = vec![vec![0.0; n]; n];

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(j) => {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(i) => {
                                                ad[k][j] +=
                                                    self.structure_constants[i][j][k] * x[i];
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        ad
    }

    fn super_trace_matrix(&self, m: &[Vec<f64>]) -> f64 {
        let mut trace_even = 0.0;
        let mut trace_odd = 0.0;

        {
            let mut __iter = (0..self.even_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        trace_even += m[i][i];
                    }
                    None => break,
                }
            }
        }
        {
            let mut __iter = (0..self.odd_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        trace_odd += m[self.even_dim + i][self.even_dim + i];
                    }
                    None => break,
                }
            }
        }

        trace_even - trace_odd
    }

    pub fn super_killing_form(&self, x: &[f64], y: &[f64]) -> f64 {
        let ad_x = self.ad_matrix(x);
        let ad_y = self.ad_matrix(y);
        let ad_xy = matrix_multiply(&ad_x, &ad_y);
        self.super_trace_matrix(&ad_xy)
    }

    pub fn super_killing_matrix(&self) -> Vec<Vec<f64>> {
        let n = self.total_dim();
        let mut b = vec![vec![0.0; n]; n];

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut ei = vec![0.0; n];
                        ei[i] = 1.0;

                        {
                            let mut __iter = (0..n).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        let mut ej = vec![0.0; n];
                                        ej[j] = 1.0;

                                        b[i][j] = self.super_killing_form(&ei, &ej);
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        b
    }

    pub fn is_semisimple(&self) -> bool {
        let b = self.super_killing_matrix();
        let det = matrix_determinant(&b);
        det.abs() > 1e-10
    }

    pub fn osp_1_2() -> Self {
        let even_dim = 3; // H, E, F (indices 0, 1, 2)
        let odd_dim = 2; // Q+, Q- (indices 3, 4)
        let n = even_dim + odd_dim;

        let mut c = vec![vec![vec![0.0; n]; n]; n];

        c[0][1][1] = 2.0;
        c[1][0][1] = -2.0;

        c[0][2][2] = -2.0;
        c[2][0][2] = 2.0;

        c[1][2][0] = 1.0;
        c[2][1][0] = -1.0;

        c[0][3][3] = 1.0;
        c[3][0][3] = -1.0;

        c[0][4][4] = -1.0;
        c[4][0][4] = 1.0;

        c[1][4][3] = 1.0;
        c[4][1][3] = -1.0;

        c[2][3][4] = 1.0;
        c[3][2][4] = -1.0;

        c[3][4][0] = 0.5;
        c[4][3][0] = 0.5;

        c[3][3][1] = 1.0;

        c[4][4][2] = -1.0;

        Self {
            even_dim,
            odd_dim,
            structure_constants: c,
            name: "osp(1|2)".to_string(),
        }
    }

    pub fn gl_1_1() -> Self {
        let even_dim = 2; // E, F (indices 0, 1)
        let odd_dim = 2; // psi, psi_bar (indices 2, 3)
        let n = even_dim + odd_dim;

        let mut c = vec![vec![vec![0.0; n]; n]; n];

        c[0][2][2] = 1.0;
        c[2][0][2] = -1.0;

        c[0][3][3] = -1.0;
        c[3][0][3] = 1.0;

        c[2][3][0] = 1.0;
        c[2][3][1] = 1.0;
        c[3][2][0] = 1.0;
        c[3][2][1] = 1.0;

        Self {
            even_dim,
            odd_dim,
            structure_constants: c,
            name: "gl(1|1)".to_string(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SuperVielbein {
    pub bosonic_dim: usize,
    pub fermionic_dim: usize,
    pub frame: SuperMatrix,
}

impl SuperVielbein {
    pub fn super_metric(&self) -> SuperMatrix {
        let e_t = self.frame.transpose();

        let total = self.frame.total_dim();
        let mut eta_data = vec![vec![0.0; total]; total];
        {
            let mut __iter = (0..self.bosonic_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        eta_data[i][i] = 1.0;
                    }
                    None => break,
                }
            }
        }
        {
            let mut __iter = (0..self.fermionic_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        eta_data[self.bosonic_dim + i][self.bosonic_dim + i] = -1.0;
                    }
                    None => break,
                }
            }
        }
        let eta = SuperMatrix {
            data: eta_data,
            even_dim: self.bosonic_dim,
            odd_dim: self.fermionic_dim,
        };

        let eta_e = eta.super_multiply(&self.frame);
        e_t.super_multiply(&eta_e)
    }

    pub fn super_torsion_scalar(&self) -> f64 {
        let id = SuperMatrix::identity(self.bosonic_dim, self.fermionic_dim);
        let diff = matrix_subtract(&self.frame.data, &id.data);

        let mut norm_sq = 0.0;
        {
            let mut __iter = (&diff).into_iter();
            loop {
                match __iter.next() {
                    Some(row) => {
                        let mut __iter = (row).into_iter();
                        loop {
                            match __iter.next() {
                                Some(&val) => {
                                    norm_sq += val * val;
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        norm_sq
    }

    pub fn inverse(&self) -> Option<SuperVielbein> {
        let inv_data = matrix_inverse(&self.frame.data)?;
        Some(SuperVielbein {
            bosonic_dim: self.bosonic_dim,
            fermionic_dim: self.fermionic_dim,
            frame: SuperMatrix {
                data: inv_data,
                even_dim: self.bosonic_dim,
                odd_dim: self.fermionic_dim,
            },
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MajoranaMethod {
    ReflectionPositivity,
    KramersPositivity,
    None,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MajoranaPositivityResult {
    pub is_sign_free: bool,
    pub method: MajoranaMethod,
    pub evidence: String,
}

pub fn check_majorana_positivity(hamiltonian: &SuperMatrix) -> MajoranaPositivityResult {
    let (a, _b, _c, d) = hamiltonian.blocks();

    let bosonic_stoquastic = check_stoquastic_block(&a);
    let fermionic_stoquastic = check_stoquastic_block(&d);

    if bosonic_stoquastic && fermionic_stoquastic {

        let has_kramers = check_kramers_structure(hamiltonian);

        if has_kramers {
            return MajoranaPositivityResult {
                is_sign_free: true,
                method: MajoranaMethod::KramersPositivity,
                evidence: "Hamiltonian has Kramers structure with T^2 = -1".to_string(),
            };
        }

        return MajoranaPositivityResult {
            is_sign_free: true,
            method: MajoranaMethod::ReflectionPositivity,
            evidence: "Off-diagonal matrix elements are non-positive in both sectors".to_string(),
        };
    }

    let frustration_measure = compute_frustration(&a, &d);

    MajoranaPositivityResult {
        is_sign_free: false,
        method: MajoranaMethod::None,
        evidence: format!(
            "Positive off-diagonal elements detected. Frustration measure: {:.4}",
            frustration_measure
        ),
    }
}

fn check_stoquastic_block(m: &[Vec<f64>]) -> bool {
    const TOL: f64 = 1e-12;
    {
        let mut __iter = (m.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, row)) => {
                    let mut __iter = (row.iter().enumerate()).into_iter();
                    loop {
                        match __iter.next() {
                            Some((j, &val)) => {
                                if i != j && val > TOL {
                                    return false;
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    true
}

fn check_kramers_structure(h: &SuperMatrix) -> bool {
    if !h.odd_dim.is_multiple_of(2) {
        return false;
    }

    let (a, b, c, d) = h.blocks();

    if h.odd_dim >= 2 {
        {
            let mut __iter = (0..(h.odd_dim / 2)).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let i1 = 2 * i;
                        let i2 = 2 * i + 1;
                        if (d[i1][i1] - d[i2][i2]).abs() > 1e-10 {
                            return false;
                        }
                    }
                    None => break,
                }
            }
        }
    }

    let c_t = transpose_block(&c);
    {
        let mut __iter = (0..a.len()).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    {
                        let mut __iter = (0..c_t.first().map_or(0, |r| r.len())).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    if i < b.len()
                                        && j < b.first().map_or(0, |r| r.len())
                                        && (b[i][j] + c_t[i][j]).abs() > 1e-10
                                    {
                                        return false;
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    true
}

fn compute_frustration(a: &[Vec<f64>], d: &[Vec<f64>]) -> f64 {
    let mut positive_offdiag = 0.0;
    let mut total_offdiag = 0.0;

    {
        let mut __iter = (a.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, row)) => {
                    let mut __iter = (row.iter().enumerate()).into_iter();
                    loop {
                        match __iter.next() {
                            Some((j, &val)) => {
                                if i != j {
                                    total_offdiag += val.abs();
                                    if val > 0.0 {
                                        positive_offdiag += val;
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (d.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, row)) => {
                    let mut __iter = (row.iter().enumerate()).into_iter();
                    loop {
                        match __iter.next() {
                            Some((j, &val)) => {
                                if i != j {
                                    total_offdiag += val.abs();
                                    if val > 0.0 {
                                        positive_offdiag += val;
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    if total_offdiag < 1e-14 {
        0.0
    } else {
        positive_offdiag / total_offdiag
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    fn approx_eq(a: f64, b: f64) -> bool {
        (a - b).abs() < TOL
    }

    fn matrices_approx_eq(a: &[Vec<f64>], b: &[Vec<f64>]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        {
            let mut __iter = (a.iter().zip(b.iter())).into_iter();
            loop {
                match __iter.next() {
                    Some((row_a, row_b)) => {
                        if row_a.len() != row_b.len() {
                            return false;
                        }
                        {
                            let mut __iter = (row_a.iter().zip(row_b.iter())).into_iter();
                            loop {
                                match __iter.next() {
                                    Some((&va, &vb)) => {
                                        if !approx_eq(va, vb) {
                                            return false;
                                        }
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        true
    }

    #[test]
    fn test_identity_times_identity() {
        let id = SuperMatrix::identity(2, 2);
        let result = id.super_multiply(&id);
        assert!(matrices_approx_eq(&result.data, &id.data));
    }

    #[test]
    fn test_blocks_roundtrip() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = vec![vec![9.0, 10.0], vec![11.0, 12.0]];
        let d = vec![vec![13.0, 14.0], vec![15.0, 16.0]];

        let sm = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let (a2, b2, c2, d2) = sm.blocks();

        assert!(matrices_approx_eq(&a, &a2));
        assert!(matrices_approx_eq(&b, &b2));
        assert!(matrices_approx_eq(&c, &c2));
        assert!(matrices_approx_eq(&d, &d2));
    }

    #[test]
    fn test_supertrace_identity() {
        let id = SuperMatrix::identity(3, 2);
        assert!(approx_eq(id.supertrace(), 3.0 - 2.0));

        let id2 = SuperMatrix::identity(5, 3);
        assert!(approx_eq(id2.supertrace(), 5.0 - 3.0));
    }

    #[test]
    fn test_supertrace_linearity() {
        let a_block = vec![vec![1.0, 0.0], vec![0.0, 2.0]];
        let b_block = vec![vec![0.0], vec![0.0]];
        let c_block = vec![vec![0.0, 0.0]];
        let d_block = vec![vec![3.0]];

        let m = SuperMatrix::from_blocks(&a_block, &b_block, &c_block, &d_block);

        let a2 = vec![vec![4.0, 0.0], vec![0.0, 5.0]];
        let d2 = vec![vec![6.0]];
        let n = SuperMatrix::from_blocks(&a2, &b_block, &c_block, &d2);

        let alpha = 2.0;
        let beta = 3.0;

        let am = m.scale(alpha);
        let bn = n.scale(beta);
        let sum = am.add(&bn);

        let str_sum = sum.supertrace();
        let expected = alpha * m.supertrace() + beta * n.supertrace();

        assert!(approx_eq(str_sum, expected));
    }

    #[test]
    fn test_berezinian_identity() {
        let id = SuperMatrix::identity(2, 2);
        assert!(approx_eq(id.berezinian().unwrap(), 1.0));

        let id2 = SuperMatrix::identity(3, 1);
        assert!(approx_eq(id2.berezinian().unwrap(), 1.0));
    }

    #[test]
    fn test_berezinian_block_diagonal() {
        let a = vec![vec![2.0, 0.0], vec![0.0, 3.0]];
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![5.0]];

        let sm = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let ber = sm.berezinian().unwrap();

        assert!(approx_eq(ber, 6.0 / 5.0));
    }

    #[test]
    fn test_berezinian_multiplicativity() {
        let a1 = vec![vec![2.0, 1.0], vec![0.0, 3.0]];
        let d1 = vec![vec![2.0]];
        let b1 = vec![vec![0.0], vec![0.0]];
        let c1 = vec![vec![0.0, 0.0]];
        let m = SuperMatrix::from_blocks(&a1, &b1, &c1, &d1);

        let a2 = vec![vec![1.0, 1.0], vec![0.0, 2.0]];
        let d2 = vec![vec![3.0]];
        let n = SuperMatrix::from_blocks(&a2, &b1, &c1, &d2);

        let mn = m.super_multiply(&n);

        let ber_m = m.berezinian().unwrap();
        let ber_n = n.berezinian().unwrap();
        let ber_mn = mn.berezinian().unwrap();

        assert!(approx_eq(ber_mn, ber_m * ber_n));
    }

    #[test]
    fn test_berezinian_singular_d() {
        let a = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let b = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let c = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let d = vec![vec![0.0, 0.0], vec![0.0, 0.0]]; // Singular

        let sm = SuperMatrix::from_blocks(&a, &b, &c, &d);
        assert!(sm.berezinian().is_none());
    }

    #[test]
    fn test_super_commutator_even() {
        let a1 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let a2 = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let zero = vec![vec![0.0]];
        let d_zero = vec![vec![0.0]];

        let m = SuperMatrix::from_blocks(&a1, &zero, &transpose_block(&zero), &d_zero);
        let n = SuperMatrix::from_blocks(&a2, &zero, &transpose_block(&zero), &d_zero);

        let comm = m.super_commutator(&n);

        let mn = m.super_multiply(&n);
        let nm = n.super_multiply(&m);
        let expected = matrix_subtract(&mn.data, &nm.data);

        assert!(matrices_approx_eq(&comm.data, &expected));
    }

    #[test]
    fn test_super_commutator_odd_anticomm() {
        let zero22 = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let b1 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let c1 = vec![vec![5.0, 6.0], vec![7.0, 8.0]];

        let m = SuperMatrix::from_blocks(&zero22, &b1, &c1, &zero22);

        let b2 = vec![vec![2.0, 1.0], vec![4.0, 3.0]];
        let c2 = vec![vec![6.0, 5.0], vec![8.0, 7.0]];

        let n = SuperMatrix::from_blocks(&zero22, &b2, &c2, &zero22);

        assert!(m.is_odd());
        assert!(n.is_odd());

        let comm_mn = m.super_commutator(&n);
        let comm_nm = n.super_commutator(&m);

        assert!(matrices_approx_eq(&comm_mn.data, &comm_nm.data));
    }

    #[test]
    fn test_super_commutator_formula() {
        let a1 = vec![vec![1.0, 0.0], vec![0.0, 2.0]];
        let zero_b = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let zero_c = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let d1 = vec![vec![3.0, 0.0], vec![0.0, 4.0]];

        let even = SuperMatrix::from_blocks(&a1, &zero_b, &zero_c, &d1);
        assert!(even.is_even());

        let zero22 = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let b2 = vec![vec![1.0, 1.0], vec![1.0, 1.0]];
        let c2 = vec![vec![1.0, 1.0], vec![1.0, 1.0]];

        let odd = SuperMatrix::from_blocks(&zero22, &b2, &c2, &zero22);
        assert!(odd.is_odd());

        let comm = even.super_commutator(&odd);

        let eo = even.super_multiply(&odd);
        let oe = odd.super_multiply(&even);
        let expected = matrix_subtract(&eo.data, &oe.data);

        assert!(matrices_approx_eq(&comm.data, &expected));
    }

    #[test]
    fn test_super_transpose_involution() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = vec![vec![9.0, 10.0], vec![11.0, 12.0]];
        let d = vec![vec![13.0, 14.0], vec![15.0, 16.0]];

        let m = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let m_t = m.transpose();
        let m_tt = m_t.transpose();

        assert!(matrices_approx_eq(&m.data, &m_tt.data));
    }

    #[test]
    fn test_parity_detection() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let zero_b = vec![vec![0.0], vec![0.0]];
        let zero_c = vec![vec![0.0, 0.0]];
        let d = vec![vec![5.0]];

        let even = SuperMatrix::from_blocks(&a, &zero_b, &zero_c, &d);
        assert_eq!(even.parity(), Some(Parity::Even));

        let zero22 = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let b = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let c = vec![vec![5.0, 6.0], vec![7.0, 8.0]];

        let odd = SuperMatrix::from_blocks(&zero22, &b, &c, &zero22);
        assert_eq!(odd.parity(), Some(Parity::Odd));

        let mixed = SuperMatrix::from_blocks(&a, &b, &c, &d);
        assert_eq!(mixed.parity(), None);
    }

    #[test]
    fn test_osp_bracket() {
        let osp = SuperLieAlgebra::osp_1_2();

        let h = vec![1.0, 0.0, 0.0, 0.0, 0.0];
        let e = vec![0.0, 1.0, 0.0, 0.0, 0.0];
        let result = osp.bracket(&h, &e);

        assert!(approx_eq(result[1], 2.0)); // E coefficient
        {
            let mut __iter = (result.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, &r)) => {
                        if i != 1 {
                            assert!(approx_eq(r, 0.0));
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_gl_bracket() {
        let gl = SuperLieAlgebra::gl_1_1();

        let e_vec = vec![1.0, 0.0, 0.0, 0.0];
        let psi = vec![0.0, 0.0, 1.0, 0.0];
        let result = gl.bracket(&e_vec, &psi);

        assert!(approx_eq(result[2], 1.0)); // psi coefficient
    }

    #[test]
    fn test_killing_symmetry() {
        let osp = SuperLieAlgebra::osp_1_2();

        let x = vec![1.0, 2.0, -1.0, 0.5, 0.3];
        let y = vec![0.5, -1.0, 2.0, 0.1, -0.2];

        let bxy = osp.super_killing_form(&x, &y);
        let byx = osp.super_killing_form(&y, &x);

        assert!(approx_eq(bxy, byx));
    }

    #[test]
    fn test_killing_uses_supertrace() {
        let osp = SuperLieAlgebra::osp_1_2();

        let x = vec![1.0, 0.0, 0.0, 0.0, 0.0]; // H
        let y = vec![1.0, 0.0, 0.0, 0.0, 0.0]; // H

        let ad_x = osp.ad_matrix(&x);
        let ad_y = osp.ad_matrix(&y);
        let ad_xy = matrix_multiply(&ad_x, &ad_y);

        let ordinary_trace = matrix_trace(&ad_xy);
        let super_trace = osp.super_trace_matrix(&ad_xy);

        let killing = osp.super_killing_form(&x, &y);
        assert!(approx_eq(killing, super_trace));
    }

    #[test]
    fn test_osp_semisimple() {
        let osp = SuperLieAlgebra::osp_1_2();
        assert!(osp.is_semisimple());
    }

    #[test]
    fn test_gl_not_semisimple() {
        let gl = SuperLieAlgebra::gl_1_1();
        assert!(!gl.is_semisimple());
    }

    #[test]
    fn test_super_metric() {
        let frame = SuperMatrix::identity(2, 1);
        let vielbein = SuperVielbein {
            bosonic_dim: 2,
            fermionic_dim: 1,
            frame,
        };

        let g = vielbein.super_metric();

        assert!(approx_eq(g.data[0][0], 1.0));
        assert!(approx_eq(g.data[1][1], 1.0));
        assert!(approx_eq(g.data[2][2], -1.0));
    }

    #[test]
    fn test_determinant() {
        let m2 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        assert!(approx_eq(matrix_determinant(&m2), -2.0));

        let m3 = vec![
            vec![1.0, 2.0, 3.0],
            vec![4.0, 5.0, 6.0],
            vec![7.0, 8.0, 10.0],
        ];
        assert!(approx_eq(matrix_determinant(&m3), -3.0));
    }

    #[test]
    fn test_matrix_inverse() {
        let m = vec![vec![4.0, 7.0], vec![2.0, 6.0]];
        let inv = matrix_inverse(&m).unwrap();
        let product = matrix_multiply(&m, &inv);

        let id = identity_matrix(2);
        assert!(matrices_approx_eq(&product, &id));
    }

    #[test]
    fn test_majorana_positive() {
        let a = vec![vec![2.0, -1.0], vec![-1.0, 3.0]];
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![1.0]];

        let h = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let result = check_majorana_positivity(&h);

        assert!(result.is_sign_free);
    }

    #[test]
    fn test_majorana_frustrated() {
        let a = vec![vec![2.0, 1.0], vec![1.0, 3.0]]; // +1 off-diagonal
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![1.0]];

        let h = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let result = check_majorana_positivity(&h);

        assert!(!result.is_sign_free);
        assert!(result.evidence.contains("Positive off-diagonal"));
    }

    #[test]
    fn test_berezinian_sign() {
        let a = vec![vec![-2.0, 0.0], vec![0.0, 1.0]];
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![1.0]];

        let sm = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let ber = sm.berezinian().unwrap();

        assert!(ber < 0.0);
        assert!(approx_eq(ber, -2.0));
    }

    #[test]
    fn test_supertrace_cyclic() {
        let a1 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let d1 = vec![vec![5.0]];
        let b1 = vec![vec![0.5], vec![0.6]];
        let c1 = vec![vec![0.7, 0.8]];

        let m = SuperMatrix::from_blocks(&a1, &b1, &c1, &d1);

        let a2 = vec![vec![2.0, 1.0], vec![1.0, 3.0]];
        let d2 = vec![vec![4.0]];
        let b2 = vec![vec![0.1], vec![0.2]];
        let c2 = vec![vec![0.3, 0.4]];

        let n = SuperMatrix::from_blocks(&a2, &b2, &c2, &d2);

        let mn = m.super_multiply(&n);
        let nm = n.super_multiply(&m);

        assert!(approx_eq(mn.supertrace(), nm.supertrace()));
    }

    #[test]
    fn test_berezinian_equals_det_for_even() {
        let a = vec![
            vec![1.0, 2.0, 0.0],
            vec![3.0, 4.0, 1.0],
            vec![0.0, 1.0, 2.0],
        ];

        let sm = SuperMatrix {
            data: a.clone(),
            even_dim: 3,
            odd_dim: 0,
        };

        let det = matrix_determinant(&a);
        let ber = sm.berezinian().unwrap();

        assert!(approx_eq(det, ber));
    }

    #[test]
    fn test_parity_flip() {
        assert_eq!(Parity::Even.flip(), Parity::Odd);
        assert_eq!(Parity::Odd.flip(), Parity::Even);
    }

    #[test]
    fn test_koszul_sign() {
        assert_eq!(Parity::Even.koszul_sign(Parity::Even), 1);
        assert_eq!(Parity::Even.koszul_sign(Parity::Odd), 1);
        assert_eq!(Parity::Odd.koszul_sign(Parity::Even), 1);
        assert_eq!(Parity::Odd.koszul_sign(Parity::Odd), -1);
    }

    #[test]
    fn test_total_dim() {
        let sm = SuperMatrix::new(3, 2);
        assert_eq!(sm.total_dim(), 5);
    }

    #[test]
    fn test_vielbein_inverse() {
        let a = vec![vec![2.0, 0.0], vec![0.0, 3.0]];
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![4.0]];

        let frame = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let vielbein = SuperVielbein {
            bosonic_dim: 2,
            fermionic_dim: 1,
            frame,
        };

        let inv = vielbein.inverse().unwrap();
        let product = vielbein.frame.super_multiply(&inv.frame);
        let id = SuperMatrix::identity(2, 1);

        assert!(matrices_approx_eq(&product.data, &id.data));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__supergeometry.rs
