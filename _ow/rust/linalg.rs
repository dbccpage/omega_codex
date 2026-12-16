// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013__linalg.rs bytes=10376 sha256=2229f328cd5c669435502ab5e1767326017a8e0f788cc17d1813b4cea3fc0c3e
//! # L013 — Linear Algebra: Spectral Decomposition Primitives
//!
//! status: Liquid
//! invariance_level: Tier 3
//! logic_system: Spectral Decomposition
//! substrate: Rust
//!
//! ## Operators implemented
//!
//! | Operator            | Definition                                    |
//! |---------------------|-----------------------------------------------|
//! | `power_iteration`   | Dominant eigenpair (λ₁, v₁) via iteration    |
//! | `qr_step`           | Single QR step (Gram-Schmidt) → (Q, R)       |
//! | `back_substitution` | Solves Rx = b for upper-triangular R          |
//! | `lu_factor`         | LU factorisation (Doolittle, in-place)        |
//! | `lu_solve`          | Solve Ax = b via LU factors                   |
//! | `frobenius_norm`    | ‖A‖_F = √(Σ aᵢⱼ²)                          |
//!
//! ## Tower bridges
//!
//! ```text
//! down → l002 (norms via summation)
//! down → l004 (matrix-vector products)
//! up → l097/sbe/density_matrix (spectral form of ρ)
//! up → l013/hilbert (Hilbert-space extension)
//! up → l013/jordan (Jordan normal form)
//! ```

// ---------------------------------------------------------------------------
// 1. Power Iteration — dominant eigenpair
// ---------------------------------------------------------------------------

/// Power iteration: find the dominant eigenvalue λ₁ and eigenvector v₁
/// of a symmetric matrix A (given as flat row-major n×n).
///
/// Converges when ‖Av − λv‖ < `tol` or after `max_iter` steps.
/// Returns `(eigenvalue, eigenvector)`.
pub fn power_iteration(
    a: &[f64],
    n: usize,
    mut v: Vec<f64>,
    tol: f64,
    max_iter: usize,
) -> (f64, Vec<f64>) {
    normalize(&mut v);
    let mut lambda = 0.0_f64;
    for _ in 0..max_iter {
        let w = matvec(a, &v, n);
        let lambda_new: f64 = dot(&v, &w);
        let mut w_norm = w.clone();
        normalize(&mut w_norm);
        let err = (lambda_new - lambda).abs();
        lambda = lambda_new;
        v = w_norm;
        if err < tol {
            break;
        }
    }
    (lambda, v)
}

// ---------------------------------------------------------------------------
// 2. Gram-Schmidt QR Step (thin QR of a single column)
// ---------------------------------------------------------------------------

/// Gram-Schmidt QR decomposition: A = Q·R.
///
/// `a` is an n×m matrix (column-major, m ≤ n).
/// Returns `(Q, R)` as flat column-major n×m and m×m arrays.
pub fn qr_decompose(a: &[f64], n: usize, m: usize) -> (Vec<f64>, Vec<f64>) {
    let mut q = vec![0.0_f64; n * m];
    let mut r = vec![0.0_f64; m * m];

    for j in 0..m {
        // Extract column j of A
        let col_init: Vec<f64> = (0..n).map(|i| a[i * m + j]).collect();

        // Orthogonalise against previous Q columns via fold
        let col = (0..j).fold(col_init, |mut col, k| {
            let qk: Vec<f64> = (0..n).map(|i| q[i * m + k]).collect();
            let r_kj = dot(&qk, &col);
            r[k * m + j] = r_kj;
            col.iter_mut()
                .zip(&qk)
                .for_each(|(ci, &qi)| *ci -= r_kj * qi);
            col
        });

        // Normalise
        let norm = dot(&col, &col).sqrt();
        r[j * m + j] = norm;
        if norm > f64::EPSILON {
            col.iter()
                .enumerate()
                .for_each(|(i, &c)| q[i * m + j] = c / norm);
        }
    }
    (q, r)
}

// ---------------------------------------------------------------------------
// 3. Back-substitution — solve Rx = b
// ---------------------------------------------------------------------------

/// Solve Rx = b where R is an upper-triangular n×n matrix (row-major).
pub fn back_substitution(r: &[f64], b: &[f64], n: usize) -> Vec<f64> {
    let mut x = b.to_vec();
    for i in (0..n).rev() {
        x[i] -= ((i + 1)..n).map(|j| r[i * n + j] * x[j]).sum::<f64>();
        let diag = r[i * n + i];
        assert!(diag.abs() > f64::EPSILON, "Singular R at diagonal {}", i);
        x[i] /= diag;
    }
    x
}

// ---------------------------------------------------------------------------
// 4. LU Factorisation (Doolittle, in-place, no pivoting)
// ---------------------------------------------------------------------------

/// LU factorisation: A = L·U (Doolittle, in-place, no pivoting).
///
/// Returns the combined LU matrix: L strictly lower (with 1s on diagonal),
/// U upper-triangular, stored in the returned flat n×n row-major array.
pub fn lu_factor(a: &[f64], n: usize) -> Vec<f64> {
    let mut lu = a.to_vec();
    for k in 0..n {
        for i in k + 1..n {
            assert!(lu[k * n + k].abs() > f64::EPSILON, "Zero pivot at {}", k);
            lu[i * n + k] /= lu[k * n + k];
            let factor = lu[i * n + k];
            (k + 1..n).for_each(|j| lu[i * n + j] -= factor * lu[k * n + j]);
        }
    }
    lu
}

/// Solve Ax = b using precomputed LU factors (in Doolittle form).
pub fn lu_solve(lu: &[f64], b: &[f64], n: usize) -> Vec<f64> {
    // Forward: Ly = b
    let mut y = b.to_vec();
    for i in 0..n {
        y[i] -= (0..i).map(|j| lu[i * n + j] * y[j]).sum::<f64>();
    }
    // Backward: Ux = y
    let mut x = y;
    for i in (0..n).rev() {
        x[i] -= ((i + 1)..n).map(|j| lu[i * n + j] * x[j]).sum::<f64>();
        x[i] /= lu[i * n + i];
    }
    x
}

// ---------------------------------------------------------------------------
// 5. Norms
// ---------------------------------------------------------------------------

/// Frobenius norm ‖A‖_F = √(Σᵢⱼ aᵢⱼ²).
pub fn frobenius_norm(a: &[f64]) -> f64 {
    a.iter().map(|x| x * x).sum::<f64>().sqrt()
}

/// Spectral (operator) 2-norm approximation via power iteration on A^T A.
pub fn spectral_norm_approx(a: &[f64], n: usize, m: usize, tol: f64, max_iter: usize) -> f64 {
    // Largest singular value ≈ √(dominant eigenvalue of A^T A)
    let at_a = mat_mul_t(a, n, m); // m×m
    let v0 = vec![1.0 / (m as f64).sqrt(); m];
    let (lambda, _) = power_iteration(&at_a, m, v0, tol, max_iter);
    lambda.max(0.0).sqrt()
}

// ---------------------------------------------------------------------------
// 6. Internal helpers
// ---------------------------------------------------------------------------

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn normalize(v: &mut Vec<f64>) {
    let n = dot(v, v).sqrt();
    if n > f64::EPSILON {
        v.iter_mut().for_each(|x| *x /= n);
    }
}

fn matvec(a: &[f64], v: &[f64], n: usize) -> Vec<f64> {
    (0..n).map(|i| dot(&a[i * n..(i + 1) * n], v)).collect()
}

/// Compute A^T · A (m×m result) for n×m row-major A.
fn mat_mul_t(a: &[f64], n: usize, m: usize) -> Vec<f64> {
    let mut out = vec![0.0_f64; m * m];
    (0..n).for_each(|k| {
        (0..m).for_each(|i| {
            (0..m).for_each(|j| {
                out[i * m + j] += a[k * m + i] * a[k * m + j];
            });
        });
    });
    out
}

// ---------------------------------------------------------------------------
// 7. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    /// 2×2 identity matrix (row-major)
    fn identity_2x2() -> Vec<f64> {
        vec![1.0, 0.0, 0.0, 1.0]
    }

    #[test]
    fn test_power_iteration_identity_eigenvalue() {
        // I has λ₁ = 1, any unit vector is an eigenvector
        let a = identity_2x2();
        let (lam, _v) = power_iteration(&a, 2, vec![1.0, 0.0], 1e-10, 100);
        assert!((lam - 1.0).abs() < 1e-8, "Expected λ=1, got {}", lam);
    }

    #[test]
    fn test_power_iteration_diagonal_dominant() {
        // diag(3, 1) → dominant eigenvalue = 3
        let a = vec![3.0, 0.0, 0.0, 1.0];
        let (lam, v) = power_iteration(&a, 2, vec![1.0, 1.0], 1e-10, 200);
        assert!((lam - 3.0).abs() < 1e-6, "Expected λ=3, got {}", lam);
        assert!(
            v[1].abs() < 1e-6,
            "Eigenvector should be [1,0], got {:?}",
            v
        );
    }

    #[test]
    fn test_back_substitution_2x2() {
        // [2 1; 0 3] x = [5; 6] → x = [1.5, 2]
        let r = vec![2.0, 1.0, 0.0, 3.0];
        let b = vec![5.0, 6.0];
        let x = back_substitution(&r, &b, 2);
        assert!((x[1] - 2.0).abs() < 1e-12, "x[1]={}", x[1]);
        assert!((x[0] - 1.5).abs() < 1e-12, "x[0]={}", x[0]);
    }

    #[test]
    fn test_lu_solve_3x3() {
        // A = [[2,1,1],[4,3,3],[8,7,9]], b = [1,1,1] has solution x = [1,-1,1]? let's verify
        let a = vec![2.0, 1.0, 1.0, 4.0, 3.0, 3.0, 8.0, 7.0, 9.0];
        let b = vec![4.0, 10.0, 24.0]; // Ax = b for x = [1,1,1]
        let lu = lu_factor(&a, 3);
        let x = lu_solve(&lu, &b, 3);
        // Verify Ax ≈ b
        let ax = (0..3)
            .map(|i| dot(&a[i * 3..(i + 1) * 3], &x))
            .collect::<Vec<_>>();
        for k in 0..3 {
            assert!(
                (ax[k] - b[k]).abs() < 1e-10,
                "Residual at {}: {}",
                k,
                ax[k] - b[k]
            );
        }
    }

    #[test]
    fn test_frobenius_norm_identity() {
        // ‖I_n‖_F = √n
        let id4 = vec![
            1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0,
        ];
        assert!((frobenius_norm(&id4) - 2.0).abs() < 1e-14);
    }

    #[test]
    fn test_qr_orthonormality() {
        // Q columns of QR(A) must be orthonormal
        let a = vec![
            3.0, 1.0, // 3×2 matrix, row-major
            2.0, 2.0, 1.0, 3.0,
        ];
        let (q, _r) = qr_decompose(&a, 3, 2);
        // q₀ · q₁ ≈ 0
        let q0: Vec<f64> = (0..3).map(|i| q[i * 2]).collect();
        let q1: Vec<f64> = (0..3).map(|i| q[i * 2 + 1]).collect();
        assert!(
            dot(&q0, &q1).abs() < 1e-12,
            "Q columns not orthogonal: {}",
            dot(&q0, &q1)
        );
        // ‖q₀‖ = 1
        assert!((dot(&q0, &q0) - 1.0).abs() < 1e-12);
        assert!((dot(&q1, &q1) - 1.0).abs() < 1e-12);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013__linalg.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__linalg.rs bytes=6153 sha256=6e9daa25d36fd2b778b3e271c395ee80842ee0892a998e3be6fe0b272d3885f5


pub fn power_iteration(
    a: &[f64],
    n: usize,
    mut v: Vec<f64>,
    tol: f64,
    max_iter: usize,
) -> (f64, Vec<f64>) {
    normalize(&mut v);
    let mut lambda = 0.0_f64;
    for _ in 0..max_iter {
        let w = matvec(a, &v, n);
        let lambda_new: f64 = dot(&v, &w);
        let mut w_norm = w.clone();
        normalize(&mut w_norm);
        let err = (lambda_new - lambda).abs();
        lambda = lambda_new;
        v = w_norm;
        if err < tol {
            break;
        }
    }
    (lambda, v)
}

pub fn qr_decompose(a: &[f64], n: usize, m: usize) -> (Vec<f64>, Vec<f64>) {
    let mut q = vec![0.0_f64; n * m];
    let mut r = vec![0.0_f64; m * m];

    for j in 0..m {
        let col_init: Vec<f64> = (0..n).map(|i| a[i * m + j]).collect();

        let col = (0..j).fold(col_init, |mut col, k| {
            let qk: Vec<f64> = (0..n).map(|i| q[i * m + k]).collect();
            let r_kj = dot(&qk, &col);
            r[k * m + j] = r_kj;
            col.iter_mut()
                .zip(&qk)
                .for_each(|(ci, &qi)| *ci -= r_kj * qi);
            col
        });

        let norm = dot(&col, &col).sqrt();
        r[j * m + j] = norm;
        if norm > f64::EPSILON {
            col.iter()
                .enumerate()
                .for_each(|(i, &c)| q[i * m + j] = c / norm);
        }
    }
    (q, r)
}

pub fn back_substitution(r: &[f64], b: &[f64], n: usize) -> Vec<f64> {
    let mut x = b.to_vec();
    for i in (0..n).rev() {
        x[i] -= ((i + 1)..n).map(|j| r[i * n + j] * x[j]).sum::<f64>();
        let diag = r[i * n + i];
        assert!(diag.abs() > f64::EPSILON, "Singular R at diagonal {}", i);
        x[i] /= diag;
    }
    x
}

pub fn lu_factor(a: &[f64], n: usize) -> Vec<f64> {
    let mut lu = a.to_vec();
    for k in 0..n {
        for i in k + 1..n {
            assert!(lu[k * n + k].abs() > f64::EPSILON, "Zero pivot at {}", k);
            lu[i * n + k] /= lu[k * n + k];
            let factor = lu[i * n + k];
            (k + 1..n).for_each(|j| lu[i * n + j] -= factor * lu[k * n + j]);
        }
    }
    lu
}

pub fn lu_solve(lu: &[f64], b: &[f64], n: usize) -> Vec<f64> {
    let mut y = b.to_vec();
    for i in 0..n {
        y[i] -= (0..i).map(|j| lu[i * n + j] * y[j]).sum::<f64>();
    }
    let mut x = y;
    for i in (0..n).rev() {
        x[i] -= ((i + 1)..n).map(|j| lu[i * n + j] * x[j]).sum::<f64>();
        x[i] /= lu[i * n + i];
    }
    x
}

pub fn frobenius_norm(a: &[f64]) -> f64 {
    a.iter().map(|x| x * x).sum::<f64>().sqrt()
}

pub fn spectral_norm_approx(a: &[f64], n: usize, m: usize, tol: f64, max_iter: usize) -> f64 {
    let at_a = mat_mul_t(a, n, m); // m×m
    let v0 = vec![1.0 / (m as f64).sqrt(); m];
    let (lambda, _) = power_iteration(&at_a, m, v0, tol, max_iter);
    lambda.max(0.0).sqrt()
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn normalize(v: &mut Vec<f64>) {
    let n = dot(v, v).sqrt();
    if n > f64::EPSILON {
        v.iter_mut().for_each(|x| *x /= n);
    }
}

fn matvec(a: &[f64], v: &[f64], n: usize) -> Vec<f64> {
    (0..n).map(|i| dot(&a[i * n..(i + 1) * n], v)).collect()
}

fn mat_mul_t(a: &[f64], n: usize, m: usize) -> Vec<f64> {
    let mut out = vec![0.0_f64; m * m];
    (0..n).for_each(|k| {
        (0..m).for_each(|i| {
            (0..m).for_each(|j| {
                out[i * m + j] += a[k * m + i] * a[k * m + j];
            });
        });
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn identity_2x2() -> Vec<f64> {
        vec![1.0, 0.0, 0.0, 1.0]
    }

    #[test]
    fn test_power_iteration_identity_eigenvalue() {
        let a = identity_2x2();
        let (lam, _v) = power_iteration(&a, 2, vec![1.0, 0.0], 1e-10, 100);
        assert!((lam - 1.0).abs() < 1e-8, "Expected λ=1, got {}", lam);
    }

    #[test]
    fn test_power_iteration_diagonal_dominant() {
        let a = vec![3.0, 0.0, 0.0, 1.0];
        let (lam, v) = power_iteration(&a, 2, vec![1.0, 1.0], 1e-10, 200);
        assert!((lam - 3.0).abs() < 1e-6, "Expected λ=3, got {}", lam);
        assert!(
            v[1].abs() < 1e-6,
            "Eigenvector should be [1,0], got {:?}",
            v
        );
    }

    #[test]
    fn test_back_substitution_2x2() {
        let r = vec![2.0, 1.0, 0.0, 3.0];
        let b = vec![5.0, 6.0];
        let x = back_substitution(&r, &b, 2);
        assert!((x[1] - 2.0).abs() < 1e-12, "x[1]={}", x[1]);
        assert!((x[0] - 1.5).abs() < 1e-12, "x[0]={}", x[0]);
    }

    #[test]
    fn test_lu_solve_3x3() {
        let a = vec![2.0, 1.0, 1.0, 4.0, 3.0, 3.0, 8.0, 7.0, 9.0];
        let b = vec![4.0, 10.0, 24.0]; // Ax = b for x = [1,1,1]
        let lu = lu_factor(&a, 3);
        let x = lu_solve(&lu, &b, 3);
        let ax = (0..3)
            .map(|i| dot(&a[i * 3..(i + 1) * 3], &x))
            .collect::<Vec<_>>();
        for k in 0..3 {
            assert!(
                (ax[k] - b[k]).abs() < 1e-10,
                "Residual at {}: {}",
                k,
                ax[k] - b[k]
            );
        }
    }

    #[test]
    fn test_frobenius_norm_identity() {
        let id4 = vec![
            1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0,
        ];
        assert!((frobenius_norm(&id4) - 2.0).abs() < 1e-14);
    }

    #[test]
    fn test_qr_orthonormality() {
        let a = vec![
            3.0, 1.0, // 3×2 matrix, row-major
            2.0, 2.0, 1.0, 3.0,
        ];
        let (q, _r) = qr_decompose(&a, 3, 2);
        let q0: Vec<f64> = (0..3).map(|i| q[i * 2]).collect();
        let q1: Vec<f64> = (0..3).map(|i| q[i * 2 + 1]).collect();
        assert!(
            dot(&q0, &q1).abs() < 1e-12,
            "Q columns not orthogonal: {}",
            dot(&q0, &q1)
        );
        assert!((dot(&q0, &q0) - 1.0).abs() < 1e-12);
        assert!((dot(&q1, &q1) - 1.0).abs() < 1e-12);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__linalg.rs
