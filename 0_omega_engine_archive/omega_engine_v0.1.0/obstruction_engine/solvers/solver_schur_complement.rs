// ═══════════════════════════════════════════════════════════════════
// Schur Complement Solver — Dense, Sparse, and Differentiable
// ═══════════════════════════════════════════════════════════════════
//
// Provides three layers:
//   (1) Dense Schur complement: S = D - C A⁻¹ B  (nalgebra LU)
//   (2) BlockMatrix: clean block-matrix abstraction with
//       marginalization semantics for ML (GP, factor graphs, etc.)
//   (3) SchurContext: reverse-mode AD through the Schur complement
//       via explicit matrix calculus (no autodiff crate needed).
//
// Sparse support via sprs::CsMat is available through
// schur_complement_sparse(), which converts to dense for the solve
// (A⁻¹B is typically dense even when inputs are sparse).
//
// This module is COMPUTATIONAL. It does NOT evaluate, score, rank,
// accept, or make descent decisions.

use nalgebra::DMatrix;
use sprs::CsMat;

// ═══════════════════════════════════════════════════════════════════
// (A) Dense Schur Complement
// ═══════════════════════════════════════════════════════════════════

/// Computes the Schur complement `S = D - C A^{-1} B`.
///
/// This is a pure block-elimination expression. It performs no condition
/// scoring, no pivot policy exposure, and no decomposition selection.
pub fn schur_complement(
    a: &DMatrix<f64>,
    b: &DMatrix<f64>,
    c: &DMatrix<f64>,
    d: &DMatrix<f64>,
) -> Result<DMatrix<f64>, String> {
    check_block_dims(a, b, c, d)?;

    let solved = a
        .clone()
        .lu()
        .solve(b)
        .ok_or_else(|| "A block is singular".to_string())?;

    Ok(d - c * solved)
}

/// Computes the Schur complement using Cholesky factorization.
///
/// Requires A to be symmetric positive definite. Roughly 2× faster
/// than LU and numerically more stable for SPD matrices (kernel
/// matrices in GPs, precision matrices in GMRFs).
pub fn schur_complement_cholesky(
    a: &DMatrix<f64>,
    b: &DMatrix<f64>,
    c: &DMatrix<f64>,
    d: &DMatrix<f64>,
) -> Result<DMatrix<f64>, String> {
    check_block_dims(a, b, c, d)?;

    let chol = a
        .clone()
        .cholesky()
        .ok_or_else(|| "A block is not positive definite".to_string())?;

    let solved = chol.solve(b);
    Ok(d - c * solved)
}

fn check_block_dims(
    a: &DMatrix<f64>,
    b: &DMatrix<f64>,
    c: &DMatrix<f64>,
    d: &DMatrix<f64>,
) -> Result<(), String> {
    if a.nrows() != a.ncols() {
        return Err("A block must be square".to_string());
    }
    if a.ncols() != b.nrows() {
        return Err("A/B block dimensions are incompatible".to_string());
    }
    if c.ncols() != a.nrows() {
        return Err("C/A block dimensions are incompatible".to_string());
    }
    if c.nrows() != d.nrows() || b.ncols() != d.ncols() {
        return Err("D block dimensions are incompatible with C A^{-1} B".to_string());
    }
    Ok(())
}

// ═══════════════════════════════════════════════════════════════════
// (B) Sparse Schur Complement
// ═══════════════════════════════════════════════════════════════════

/// Sparse-aware Schur complement: S = D - C A⁻¹ B
///
/// A, B, C: sparse (CSC format via sprs)
/// D: dense
///
/// Note: A⁻¹B is typically dense even when all inputs are sparse,
/// so the result S is always dense. The solve is performed via
/// dense LU after conversion (portable, no SuiteSparse required).
///
/// ML use cases: sparse precision matrices (GMRFs), structured
/// inference (SLAM, factor graphs), sparse GP approximations.
pub fn schur_complement_sparse(
    a: &CsMat<f64>,
    b: &CsMat<f64>,
    c: &CsMat<f64>,
    d: &DMatrix<f64>,
) -> Result<DMatrix<f64>, String> {
    if a.rows() != a.cols() {
        return Err("A must be square".into());
    }
    if a.cols() != b.rows() {
        return Err("A and B dimension mismatch".into());
    }
    if c.cols() != a.rows() {
        return Err("C and A dimension mismatch".into());
    }
    if c.rows() != d.nrows() || b.cols() != d.ncols() {
        return Err("D incompatible with C A⁻¹ B".into());
    }

    // Convert to dense for the solve (A⁻¹B is dense regardless).
    let a_dense = sparse_to_nalgebra(a);
    let b_dense = sparse_to_nalgebra(b);
    let c_dense = sparse_to_nalgebra(c);

    let solved = a_dense
        .lu()
        .solve(&b_dense)
        .ok_or_else(|| "A block is singular (sparse path)".to_string())?;

    Ok(d - c_dense * solved)
}

/// Convert a sprs CsMat to a nalgebra DMatrix.
fn sparse_to_nalgebra(m: &CsMat<f64>) -> DMatrix<f64> {
    let mut dense = DMatrix::zeros(m.rows(), m.cols());
    for (&val, (r, c)) in m.iter() {
        dense[(r, c)] = val;
    }
    dense
}

// ═══════════════════════════════════════════════════════════════════
// (C) BlockMatrix — Clean Block Abstraction for ML
// ═══════════════════════════════════════════════════════════════════

/// A 2×2 block matrix:
///
/// ```text
/// M = [ A  B ]
///     [ C  D ]
/// ```
///
/// Provides Schur complement computation and marginalization
/// semantics for Gaussian process inference, factor graph
/// elimination, and structured variational inference.
#[derive(Debug, Clone)]
pub struct BlockMatrix {
    pub a: DMatrix<f64>,
    pub b: DMatrix<f64>,
    pub c: DMatrix<f64>,
    pub d: DMatrix<f64>,
}

impl BlockMatrix {
    pub fn new(
        a: DMatrix<f64>,
        b: DMatrix<f64>,
        c: DMatrix<f64>,
        d: DMatrix<f64>,
    ) -> Result<Self, String> {
        check_block_dims(&a, &b, &c, &d)?;
        Ok(BlockMatrix { a, b, c, d })
    }

    /// Build from a full matrix by splitting at row/col `n`.
    pub fn from_full(m: &DMatrix<f64>, n: usize) -> Result<Self, String> {
        if n == 0 || n >= m.nrows() || n >= m.ncols() {
            return Err("Split index out of bounds".into());
        }
        let a = m.view((0, 0), (n, n)).clone_owned();
        let b = m.view((0, n), (n, m.ncols() - n)).clone_owned();
        let c = m.view((n, 0), (m.nrows() - n, n)).clone_owned();
        let d = m.view((n, n), (m.nrows() - n, m.ncols() - n)).clone_owned();
        Self::new(a, b, c, d)
    }

    /// Schur complement of the bottom-right block: `S = D - C A⁻¹ B`
    pub fn schur_of_bottom_right(&self) -> Result<DMatrix<f64>, String> {
        schur_complement(&self.a, &self.b, &self.c, &self.d)
    }

    /// Schur complement of the top-left block: `S = A - B D⁻¹ C`
    pub fn schur_of_top_left(&self) -> Result<DMatrix<f64>, String> {
        schur_complement(&self.d, &self.c, &self.b, &self.a)
    }

    /// SPD-aware Schur complement of bottom-right (Cholesky path).
    pub fn schur_of_bottom_right_spd(&self) -> Result<DMatrix<f64>, String> {
        schur_complement_cholesky(&self.a, &self.b, &self.c, &self.d)
    }

    /// Marginalize out top variables → keep bottom.
    /// In GP: latent → observed marginal covariance.
    pub fn marginalize_top(&self) -> Result<DMatrix<f64>, String> {
        self.schur_of_bottom_right()
    }

    /// Marginalize out bottom variables → keep top.
    pub fn marginalize_bottom(&self) -> Result<DMatrix<f64>, String> {
        self.schur_of_top_left()
    }

    /// Total size of the block matrix.
    pub fn shape(&self) -> (usize, usize) {
        (
            self.a.nrows() + self.c.nrows(),
            self.a.ncols() + self.b.ncols(),
        )
    }

    /// Reassemble into a single dense matrix.
    pub fn to_full(&self) -> DMatrix<f64> {
        let (rows, cols) = self.shape();
        let n = self.a.nrows();
        let m = self.a.ncols();
        let mut full = DMatrix::zeros(rows, cols);
        full.view_mut((0, 0), (n, m)).copy_from(&self.a);
        full.view_mut((0, m), (n, cols - m)).copy_from(&self.b);
        full.view_mut((n, 0), (rows - n, m)).copy_from(&self.c);
        full.view_mut((n, m), (rows - n, cols - m))
            .copy_from(&self.d);
        full
    }
}

// ═══════════════════════════════════════════════════════════════════
// (D) SchurContext — Differentiable Schur Complement (Reverse Mode)
// ═══════════════════════════════════════════════════════════════════
//
// For a scalar loss L(S) where S = D - C A⁻¹ B and X = A⁻¹ B:
//
//   ∂L/∂D = G
//   ∂L/∂C = −G Xᵀ
//   ∂L/∂B = −A⁻ᵀ Cᵀ G
//   ∂L/∂A = A⁻ᵀ Cᵀ G Bᵀ A⁻ᵀ
//
// where G = ∂L/∂S is the upstream gradient.

/// Cached forward-pass state for reverse-mode differentiation
/// through the Schur complement.
#[derive(Debug, Clone)]
pub struct SchurContext {
    /// Cached A⁻¹ B from forward pass.
    pub a_inv_b: DMatrix<f64>,
    /// LU decomposition of A for adjoint solves.
    a_lu: nalgebra::LU<f64, nalgebra::Dyn, nalgebra::Dyn>,
    /// Cached C for backward pass.
    c: DMatrix<f64>,
    /// Cached B for backward pass.
    b: DMatrix<f64>,
}

/// Gradients of the loss with respect to each block.
#[derive(Debug, Clone)]
pub struct SchurGradients {
    pub grad_a: DMatrix<f64>,
    pub grad_b: DMatrix<f64>,
    pub grad_c: DMatrix<f64>,
    pub grad_d: DMatrix<f64>,
}

impl SchurContext {
    /// Forward pass: compute S = D - C A⁻¹ B and cache state for backward.
    pub fn forward(
        a: &DMatrix<f64>,
        b: &DMatrix<f64>,
        c: &DMatrix<f64>,
        d: &DMatrix<f64>,
    ) -> Result<(DMatrix<f64>, Self), String> {
        check_block_dims(a, b, c, d)?;

        let lu = a.clone().lu();
        let a_inv_b = lu
            .solve(b)
            .ok_or_else(|| "A is singular (forward)".to_string())?;

        let s = d - c * &a_inv_b;

        let ctx = Self {
            a_inv_b,
            a_lu: lu,
            c: c.clone(),
            b: b.clone(),
        };

        Ok((s, ctx))
    }

    /// Backward pass: given ∂L/∂S, compute gradients w.r.t. A, B, C, D.
    ///
    /// Let X = A⁻¹ B, Y = A⁻ᵀ Cᵀ. Then:
    ///   ∂L/∂D = G
    ///   ∂L/∂C = −G Xᵀ
    ///   ∂L/∂B = −Y G
    ///   ∂L/∂A = Y G Xᵀ
    pub fn backward(&self, grad_s: &DMatrix<f64>) -> Result<SchurGradients, String> {
        // ∂L/∂D = G
        let grad_d = grad_s.clone();

        // ∂L/∂C = −G Xᵀ  where X = A⁻¹ B
        let grad_c = -(grad_s * self.a_inv_b.transpose());

        // Y = A⁻ᵀ Cᵀ  (solve Aᵀ Y = Cᵀ, i.e. solve A Z = C for Z then Yᵀ = Z)
        let a_inv_t_ct = self
            .a_lu
            .solve(&self.c.transpose())
            .ok_or_else(|| "Adjoint solve failed for A⁻ᵀCᵀ".to_string())?;

        // ∂L/∂B = −Y G = −A⁻ᵀ Cᵀ G
        let grad_b = -(&a_inv_t_ct * grad_s);

        // ∂L/∂A = Y G Xᵀ = A⁻ᵀ Cᵀ G (A⁻¹ B)ᵀ
        let grad_a = &a_inv_t_ct * grad_s * self.a_inv_b.transpose();

        Ok(SchurGradients {
            grad_a,
            grad_b,
            grad_c,
            grad_d,
        })
    }
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    // ── Dense Schur ──

    #[test]
    fn computes_scalar_block_schur() {
        let a = DMatrix::from_row_slice(1, 1, &[2.0]);
        let b = DMatrix::from_row_slice(1, 1, &[3.0]);
        let c = DMatrix::from_row_slice(1, 1, &[4.0]);
        let d = DMatrix::from_row_slice(1, 1, &[10.0]);

        let s = schur_complement(&a, &b, &c, &d).unwrap();
        // S = 10 - 4 * (2⁻¹) * 3 = 10 - 6 = 4
        assert!((s[(0, 0)] - 4.0).abs() < 1e-10);
    }

    #[test]
    fn schur_2x2_blocks() {
        let a = DMatrix::from_row_slice(2, 2, &[4.0, 1.0, 1.0, 3.0]);
        let b = DMatrix::from_row_slice(2, 1, &[1.0, 2.0]);
        let c = DMatrix::from_row_slice(1, 2, &[3.0, 1.0]);
        let d = DMatrix::from_row_slice(1, 1, &[10.0]);

        let s = schur_complement(&a, &b, &c, &d).unwrap();
        // Compute numerically: A⁻¹ B then C * (A⁻¹ B)
        let a_inv_b = a.clone().lu().solve(&b).unwrap();
        let expected = d[(0, 0)] - (c.clone() * a_inv_b)[(0, 0)];
        assert!(
            (s[(0, 0)] - expected).abs() < 1e-10,
            "Got {}, expected {}",
            s[(0, 0)],
            expected
        );
    }

    #[test]
    fn cholesky_matches_lu_on_spd() {
        let a = DMatrix::from_row_slice(2, 2, &[4.0, 1.0, 1.0, 3.0]); // SPD
        let b = DMatrix::from_row_slice(2, 1, &[1.0, 2.0]);
        let c = DMatrix::from_row_slice(1, 2, &[3.0, 1.0]);
        let d = DMatrix::from_row_slice(1, 1, &[10.0]);

        let s_lu = schur_complement(&a, &b, &c, &d).unwrap();
        let s_chol = schur_complement_cholesky(&a, &b, &c, &d).unwrap();

        assert!((s_lu[(0, 0)] - s_chol[(0, 0)]).abs() < 1e-10);
    }

    #[test]
    fn rejects_non_spd_in_cholesky() {
        let a = DMatrix::from_row_slice(2, 2, &[-1.0, 0.0, 0.0, 1.0]); // not SPD
        let b = DMatrix::from_row_slice(2, 1, &[1.0, 0.0]);
        let c = DMatrix::from_row_slice(1, 2, &[0.0, 1.0]);
        let d = DMatrix::from_row_slice(1, 1, &[1.0]);

        assert!(schur_complement_cholesky(&a, &b, &c, &d).is_err());
    }

    #[test]
    fn dimension_mismatch_errors() {
        let a = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 1.0]);
        let b = DMatrix::from_row_slice(3, 1, &[1.0, 2.0, 3.0]); // wrong rows
        let c = DMatrix::from_row_slice(1, 2, &[1.0, 1.0]);
        let d = DMatrix::from_row_slice(1, 1, &[1.0]);

        assert!(schur_complement(&a, &b, &c, &d).is_err());
    }

    // ── Sparse Schur ──

    #[test]
    fn sparse_schur_matches_dense() {
        let a_dense = DMatrix::from_row_slice(2, 2, &[4.0, 1.0, 1.0, 3.0]);
        let b_dense = DMatrix::from_row_slice(2, 1, &[1.0, 2.0]);
        let c_dense = DMatrix::from_row_slice(1, 2, &[3.0, 1.0]);
        let d = DMatrix::from_row_slice(1, 1, &[10.0]);

        let s_dense = schur_complement(&a_dense, &b_dense, &c_dense, &d).unwrap();

        // Convert to sparse
        let a_sp = nalgebra_to_sparse(&a_dense);
        let b_sp = nalgebra_to_sparse(&b_dense);
        let c_sp = nalgebra_to_sparse(&c_dense);

        let s_sparse = schur_complement_sparse(&a_sp, &b_sp, &c_sp, &d).unwrap();

        assert!((s_dense[(0, 0)] - s_sparse[(0, 0)]).abs() < 1e-10);
    }

    fn nalgebra_to_sparse(m: &DMatrix<f64>) -> CsMat<f64> {
        let mut triplets = sprs::TriMat::new((m.nrows(), m.ncols()));
        for r in 0..m.nrows() {
            for c in 0..m.ncols() {
                if m[(r, c)].abs() > 1e-15 {
                    triplets.add_triplet(r, c, m[(r, c)]);
                }
            }
        }
        triplets.to_csc()
    }

    // ── BlockMatrix ──

    #[test]
    fn block_matrix_roundtrip() {
        let full = DMatrix::from_row_slice(3, 3, &[4.0, 1.0, 1.0, 1.0, 3.0, 2.0, 3.0, 1.0, 10.0]);
        let bm = BlockMatrix::from_full(&full, 2).unwrap();
        let reconstructed = bm.to_full();

        for r in 0..3 {
            for c in 0..3 {
                assert!(
                    (full[(r, c)] - reconstructed[(r, c)]).abs() < 1e-12,
                    "Mismatch at ({r},{c})"
                );
            }
        }
    }

    #[test]
    fn block_marginalize_top() {
        // GP marginalization: Σ = [A B; C D], p(y) ~ N(0, D - C A⁻¹ B)
        let a = DMatrix::from_row_slice(2, 2, &[2.0, 0.5, 0.5, 2.0]);
        let b = DMatrix::from_row_slice(2, 1, &[0.3, 0.4]);
        let c = b.transpose();
        let d = DMatrix::from_row_slice(1, 1, &[1.0]);

        let bm = BlockMatrix::new(a.clone(), b.clone(), c.clone(), d.clone()).unwrap();
        let marginal = bm.marginalize_top().unwrap();

        // Compute expected numerically
        let a_inv_b = a.lu().solve(&b).unwrap();
        let expected = d[(0, 0)] - (c * a_inv_b)[(0, 0)];
        assert!(
            (marginal[(0, 0)] - expected).abs() < 1e-10,
            "GP marginal: got {}, expected {}",
            marginal[(0, 0)],
            expected
        );
    }

    #[test]
    fn block_schur_top_left() {
        let a = DMatrix::from_row_slice(1, 1, &[10.0]);
        let b = DMatrix::from_row_slice(1, 2, &[3.0, 1.0]);
        let c = DMatrix::from_row_slice(2, 1, &[1.0, 2.0]);
        let d = DMatrix::from_row_slice(2, 2, &[4.0, 1.0, 1.0, 3.0]);

        let bm = BlockMatrix::new(a, b, c, d).unwrap();
        // S = A - B D⁻¹ C
        let s = bm.schur_of_top_left().unwrap();
        assert!(
            s[(0, 0)] > 0.0,
            "Top-left Schur should be positive for this config"
        );
    }

    #[test]
    fn block_shape() {
        let a = DMatrix::zeros(3, 3);
        let b = DMatrix::zeros(3, 2);
        let c = DMatrix::zeros(4, 3);
        let d = DMatrix::zeros(4, 2);
        let bm = BlockMatrix::new(a, b, c, d).unwrap();
        assert_eq!(bm.shape(), (7, 5));
    }

    // ── SchurContext (differentiable) ──

    #[test]
    fn schur_context_forward_matches_direct() {
        let a = DMatrix::from_row_slice(2, 2, &[4.0, 1.0, 1.0, 3.0]);
        let b = DMatrix::from_row_slice(2, 1, &[1.0, 2.0]);
        let c = DMatrix::from_row_slice(1, 2, &[3.0, 1.0]);
        let d = DMatrix::from_row_slice(1, 1, &[10.0]);

        let s_direct = schur_complement(&a, &b, &c, &d).unwrap();
        let (s_ctx, _ctx) = SchurContext::forward(&a, &b, &c, &d).unwrap();

        assert!((s_direct[(0, 0)] - s_ctx[(0, 0)]).abs() < 1e-10);
    }

    #[test]
    fn schur_gradient_d_is_identity() {
        // ∂L/∂D = G when L = tr(S) and G = I
        let a = DMatrix::identity(2, 2);
        let b = DMatrix::from_row_slice(2, 2, &[0.1, 0.2, 0.3, 0.4]);
        let c = DMatrix::from_row_slice(2, 2, &[0.5, 0.6, 0.7, 0.8]);
        let d = DMatrix::identity(2, 2);

        let (_s, ctx) = SchurContext::forward(&a, &b, &c, &d).unwrap();
        let grad_s = DMatrix::identity(2, 2);
        let grads = ctx.backward(&grad_s).unwrap();

        // grad_d should be identity
        for i in 0..2 {
            for j in 0..2 {
                let expected = if i == j { 1.0 } else { 0.0 };
                assert!(
                    (grads.grad_d[(i, j)] - expected).abs() < 1e-10,
                    "grad_d[{},{}] = {}, expected {}",
                    i,
                    j,
                    grads.grad_d[(i, j)],
                    expected
                );
            }
        }
    }

    #[test]
    fn schur_gradient_finite_difference_check() {
        // Numerical gradient check for grad_a[0,0] via finite differences.
        let a = DMatrix::from_row_slice(2, 2, &[4.0, 1.0, 1.0, 3.0]);
        let b = DMatrix::from_row_slice(2, 1, &[1.0, 2.0]);
        let c = DMatrix::from_row_slice(1, 2, &[3.0, 1.0]);
        let d = DMatrix::from_row_slice(1, 1, &[10.0]);

        let (s0, ctx) = SchurContext::forward(&a, &b, &c, &d).unwrap();
        let grad_s = DMatrix::from_row_slice(1, 1, &[1.0]); // dL/dS = 1
        let grads = ctx.backward(&grad_s).unwrap();

        // Finite difference: perturb A[0,0]
        let eps = 1e-6;
        let mut a_pert = a.clone();
        a_pert[(0, 0)] += eps;
        let s1 = schur_complement(&a_pert, &b, &c, &d).unwrap();
        let fd = (s1[(0, 0)] - s0[(0, 0)]) / eps;

        assert!(
            (grads.grad_a[(0, 0)] - fd).abs() < 1e-4,
            "Analytic grad_a[0,0]={:.6} vs FD={:.6}",
            grads.grad_a[(0, 0)],
            fd
        );
    }
}
