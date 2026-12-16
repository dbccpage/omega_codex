// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__lanczos.rs bytes=20877 sha256=5217acc81640b2940e8788cd740d4c3cd79b97e02ec3efa3df17f98b8c229fc2
//! Lanczos iteration for fast eigenvalue estimation.
//!
//! Full eigendecomposition is O(n³). But density matrix diagnostics
//! often only need a few extremal eigenvalues:
//!
//! - λ_max → purity bound
//! - λ_min → rank detection
//! - λ₁ (spectral gap of Laplacian) → connectivity / mixing time
//! - top-k eigenvalues → entropy approximation
//!
//! Lanczos reduces this to O(n²k) where k ≪ n.
//!
//! ```text
//! Lanczos(A, k):
//!   build k×k tridiagonal T from A via matrix-vector products
//!   eigenvalues of T ≈ extremal eigenvalues of A
//!   (Ritz values converge from outside → guaranteed bounds)
//! ```
//!
//! # When to use each solver
//!
//! | Need | Solver | Cost |
//! |------|--------|------|
//! | Full spectrum | Jacobi / nalgebra | O(n³) |
//! | Top-k eigenvalues | Lanczos | O(n²k) |
//! | Spectral gap only | Lanczos k=2 | O(n²) |
//! | Just λ_max | Power iteration | O(n² × iters) |

use nalgebra::{DMatrix, DVector};

// ============================================================================
// Lanczos iteration with full reorthogonalization
// ============================================================================

/// Result of Lanczos eigenvalue estimation.
#[derive(Debug, Clone)]
pub struct LanczosResult {
    /// Ritz values (approximate eigenvalues), sorted ascending.
    pub eigenvalues: Vec<f64>,
    /// Ritz vectors (approximate eigenvectors), if requested.
    /// Column j of this matrix is the eigenvector for eigenvalues[j].
    pub eigenvectors: Option<DMatrix<f64>>,
    /// Number of Lanczos iterations actually performed.
    pub iterations: usize,
    /// Residual norms for convergence assessment.
    pub residuals: Vec<f64>,
}

/// Lanczos iteration for real symmetric matrices.
///
/// Builds a k-dimensional Krylov subspace and extracts approximate
/// eigenvalues from the resulting tridiagonal matrix.
///
/// Full reorthogonalization is used to maintain numerical stability.
/// This costs O(nk²) extra but prevents ghost eigenvalues.
///
/// # Arguments
/// - `a`: n×n real symmetric matrix
/// - `k`: number of Lanczos steps (= max eigenvalues to find)
/// - `compute_vectors`: whether to compute approximate eigenvectors
///
/// # Complexity
/// - Time: O(n²k + nk²) — dominated by matrix-vector products
/// - Space: O(nk) — stores k Lanczos vectors of length n
pub fn lanczos(a: &DMatrix<f64>, k: usize, compute_vectors: bool) -> LanczosResult {
    let n = a.nrows();
    assert_eq!(n, a.ncols(), "matrix must be square");
    debug_assert!(
        (a - a.transpose()).amax() < 1e-10,
        "lanczos requires a symmetric matrix"
    );
    let k = k.min(n); // can't exceed matrix dimension

    if k == 0 {
        return LanczosResult {
            eigenvalues: vec![],
            eigenvectors: if compute_vectors {
                Some(DMatrix::zeros(n, 0))
            } else {
                None
            },
            iterations: 0,
            residuals: vec![],
        };
    }

    // Tridiagonal coefficients
    let mut alpha = vec![0.0f64; k]; // diagonal
    let mut beta = vec![0.0f64; k]; // sub/super-diagonal

    // Lanczos vectors Q = [q_1 | q_2 | ... | q_k], stored as columns
    let mut q_vecs: Vec<DVector<f64>> = Vec::with_capacity(k);

    // Start with a random unit vector
    let mut q = DVector::from_fn(n, |i, _| {
        // Deterministic "random" start for reproducibility
        let x = (i as f64 + 1.0) * 0.618033988749895; // golden ratio
        x.fract() - 0.5
    });
    let q_norm = q.norm();
    if q_norm > 1e-15 {
        q /= q_norm;
    }

    let mut q_prev = DVector::zeros(n);
    let mut w = DVector::zeros(n); // reuse allocation
    let mut actual_k = k;

    (0..k)
        .try_for_each(|j| {
            q_vecs.push(q.clone());

            // w = A * q_j (allocation-free via gemv)
            w.gemv(1.0, a, &q, 0.0);

            // alpha_j = q_j . w
            alpha[j] = q.dot(&w);

            // w = w - alpha_j * q_j - beta_{j-1} * q_{j-1}
            w -= &q * alpha[j];
            if j > 0 {
                w -= &q_prev * beta[j - 1];
            }

            // Full reorthogonalization against all previous Lanczos vectors.
            // This is the O(nk^2) cost but prevents ghost eigenvalues.
            q_vecs.iter().for_each(|qi| {
                let overlap = qi.dot(&w);
                w -= qi * overlap;
            });

            // beta_j = ||w||
            beta[j] = w.norm();

            // Check for invariant subspace (early termination)
            if beta[j] < 1e-12 {
                actual_k = j + 1;
                return Err(()); // Break
            }

            // q_{j+1} = w / beta_j
            q_prev.copy_from(&q);
            q.copy_from(&w);
            q /= beta[j];
            Ok(())
        })
        .ok();

    // Build the tridiagonal matrix T (actual_k x actual_k)
    let t_mat = (0..actual_k).fold(DMatrix::zeros(actual_k, actual_k), |mut t, i| {
        t[(i, i)] = alpha[i];
        if i + 1 < actual_k {
            t[(i, i + 1)] = beta[i];
            t[(i + 1, i)] = beta[i];
        }
        t
    });

    // Eigendecompose T (small matrix — O(k³) is cheap)
    let eig = nalgebra::SymmetricEigen::new(t_mat);

    // Sort eigenvalues ascending
    let mut indexed: Vec<(usize, f64)> = eig
        .eigenvalues
        .iter()
        .enumerate()
        .map(|(i, &v)| (i, v))
        .collect();
    indexed.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap());

    let eigenvalues: Vec<f64> = indexed.iter().map(|(_, v)| *v).collect();

    // Compute residual norms: ||Av - θv|| ≈ |β_k * s_{k,j}|
    // where s_{k,j} is the last component of the j-th eigenvector of T
    let residuals: Vec<f64> = if actual_k > 0 {
        let last_beta = if actual_k <= k {
            beta[actual_k.saturating_sub(1)]
        } else {
            0.0
        };
        indexed
            .iter()
            .map(|&(orig_idx, _)| {
                let last_component = eig.eigenvectors[(actual_k - 1, orig_idx)].abs();
                last_beta * last_component
            })
            .collect()
    } else {
        vec![]
    };

    // Compute Ritz vectors if requested: v_j = Q * s_j
    let eigenvectors = if compute_vectors {
        // Q is n × actual_k
        let mut q_mat = DMatrix::zeros(n, actual_k);
        {
            let mut __iter = (q_vecs.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((col, qv)) => {
                        q_mat.set_column(col, qv);
                    }
                    None => break,
                }
            }
        }

        // Ritz vectors = Q * S (reordered by eigenvalue)
        let mut vectors = DMatrix::zeros(n, actual_k);
        {
            let mut __iter = (indexed.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((new_col, &(orig_col, _))) => {
                        let s_col = eig.eigenvectors.column(orig_col);
                        let ritz_vec = &q_mat * s_col;
                        vectors.set_column(new_col, &ritz_vec);
                    }
                    None => break,
                }
            }
        }
        Some(vectors)
    } else {
        None
    };

    LanczosResult {
        eigenvalues,
        eigenvectors,
        iterations: actual_k,
        residuals,
    }
}

// ============================================================================
// Convenience functions for common use cases
// ============================================================================

/// Estimate the k largest eigenvalues of a symmetric matrix.
///
/// Uses Lanczos with k steps. Returns eigenvalues in descending order.
pub fn top_k_eigenvalues(a: &DMatrix<f64>, k: usize) -> Vec<f64> {
    let k = k.min(a.nrows());
    let result = lanczos(a, k, false);
    // Lanczos returns sorted ascending; reverse for descending
    result.eigenvalues.into_iter().rev().take(k).collect()
}

/// Estimate the spectral gap λ₁ − λ₀ of a symmetric matrix.
///
/// For a graph Laplacian, λ₀ = 0 and λ₁ controls mixing time.
/// Only needs 2 Lanczos steps → O(n²).
pub fn spectral_gap_lanczos(a: &DMatrix<f64>) -> f64 {
    let result = lanczos(a, 2.min(a.nrows()), false);
    if result.eigenvalues.len() >= 2 {
        result.eigenvalues[1] - result.eigenvalues[0]
    } else {
        0.0
    }
}

/// Estimate the largest eigenvalue (spectral radius) via Lanczos.
///
/// More accurate than power iteration for the same cost.
pub fn largest_eigenvalue(a: &DMatrix<f64>) -> f64 {
    let result = lanczos(a, 6.min(a.nrows()), false);
    result.eigenvalues.last().copied().unwrap_or(0.0)
}

/// Estimate the smallest eigenvalue via Lanczos.
///
/// Useful for rank detection: if λ_min ≈ 0, matrix is rank-deficient.
pub fn smallest_eigenvalue(a: &DMatrix<f64>) -> f64 {
    let result = lanczos(a, 6.min(a.nrows()), false);
    result.eigenvalues.first().copied().unwrap_or(0.0)
}

/// Fast entropy approximation using top-k eigenvalues.
///
/// Von Neumann entropy S(ρ) = −Σ λᵢ log λᵢ.
/// For low-rank states, only the top-k eigenvalues contribute.
/// Error bound: contributions from λ < ε are at most ε·|log ε|·(n−k).
pub fn entropy_approx(rho: &DMatrix<f64>, k: usize) -> f64 {
    let result = lanczos(rho, k.min(rho.nrows()), false);
    let mut entropy = 0.0;
    {
        let mut __iter = (&result.eigenvalues).into_iter();
        loop {
            match __iter.next() {
                Some(&lambda) => {
                    if lambda > 1e-15 {
                        entropy -= lambda * lambda.ln();
                    }
                }
                None => break,
            }
        }
    }
    entropy
}

/// Effective rank via Lanczos: count eigenvalues above threshold.
pub fn effective_rank(a: &DMatrix<f64>, threshold: f64, max_k: usize) -> usize {
    let result = lanczos(a, max_k.min(a.nrows()), false);
    result
        .eigenvalues
        .iter()
        .filter(|&&v| v.abs() > threshold)
        .count()
}

// ============================================================================
// Power iteration (simplest extremal eigenvalue estimator)
// ============================================================================

/// Power iteration: converges to the largest eigenvalue.
///
/// Simpler than Lanczos but slower convergence.
/// Convergence rate: |λ₂/λ₁| per iteration.
///
/// Good for a quick estimate when you just need λ_max.
pub fn power_iteration(a: &DMatrix<f64>, max_iters: usize, tol: f64) -> (f64, DVector<f64>) {
    let n = a.nrows();
    let mut v = DVector::from_fn(n, |i, _| {
        let x = (i as f64 + 1.0) * 0.618033988749895;
        x.fract() - 0.5
    });
    let v_norm = v.norm();
    if v_norm > 1e-15 {
        v /= v_norm;
    }

    let mut lambda = 0.0;

    (0..max_iters)
        .try_for_each(|_| {
            let w = a * &v;
            let new_lambda = v.dot(&w);

            let w_norm = w.norm();
            if w_norm > 1e-15 {
                v = w / w_norm;
            }

            if (new_lambda - lambda).abs() < tol {
                lambda = new_lambda;
                return Err(()); // Break
            }
            lambda = new_lambda;
            Ok(())
        })
        .ok();

    (lambda, v)
}

// ============================================================================
// Lanczos-accelerated spectral operations
// ============================================================================

/// Lanczos-accelerated heat kernel: approximate e^{−tL} using k Ritz pairs.
///
/// Instead of full O(n³) eigendecomposition of the Laplacian,
/// this uses k Lanczos vectors to approximate the heat kernel:
///
/// ```text
/// e^{−tL} ≈ V_k · diag(e^{−tθ_i}) · V_k^T
/// ```
///
/// where V_k are Ritz vectors and θ_i are Ritz values.
///
/// Cost: O(n²k) instead of O(n³). For k = 10, n = 256:
///   full = 16.8M ops, Lanczos = 655K ops → **25× speedup**.
pub fn heat_kernel_lanczos(laplacian: &DMatrix<f64>, t: f64, k: usize) -> DMatrix<f64> {
    let n = laplacian.nrows();
    let k = k.min(n);

    let result = lanczos(laplacian, k, true);
    let evecs = result
        .eigenvectors
        .expect("lanczos must return eigenvectors");

    // K ≈ V_k · diag(e^{−tθ_i}) · V_k^T
    let actual_k = result.eigenvalues.len();
    let mut kernel = DMatrix::zeros(n, n);

    (0..actual_k).for_each(|i| {
        let exp_val = (-t * result.eigenvalues[i].max(0.0)).exp();
        let v = evecs.column(i);
        // Rank-1 update: K += e^{-t*theta_i} * v * v^T
        (0..n)
            .flat_map(|r| (r..n).map(move |c| (r, c)))
            .for_each(|(r, c)| {
                let contribution = exp_val * v[r] * v[c];
                kernel[(r, c)] += contribution;
                if r != c {
                    kernel[(c, r)] += contribution;
                }
            });
    });

    kernel
}

/// Lanczos-accelerated spectral diffusion: ρ(t) ≈ K_k ρ K_k^T / Tr(...).
///
/// Evolves a density matrix using the approximate heat kernel.
/// Cost: O(n²k) for the kernel + O(n³) for the matrix multiply.
///
/// For large n where k ≪ n, the kernel construction dominates savings.
pub fn spectral_diffusion_lanczos(
    rho: &DMatrix<f64>,
    laplacian: &DMatrix<f64>,
    t: f64,
    k: usize,
) -> DMatrix<f64> {
    let kernel = heat_kernel_lanczos(laplacian, t, k);
    let evolved = &kernel * rho * kernel.transpose();

    let trace: f64 = (0..evolved.nrows()).map(|i| evolved[(i, i)]).sum();
    if trace > 1e-15 {
        evolved / trace
    } else {
        let n = rho.nrows();
        DMatrix::identity(n, n) / n as f64
    }
}

/// Lanczos-accelerated quantum walk: U ≈ V_k · diag(cos(θ_i t)) · V_k^T.
///
/// Approximate unitary from k Ritz pairs instead of full decomposition.
pub fn quantum_walk_lanczos(
    rho: &DMatrix<f64>,
    laplacian: &DMatrix<f64>,
    t: f64,
    k: usize,
) -> DMatrix<f64> {
    let n = laplacian.nrows();
    let k = k.min(n);

    let result = lanczos(laplacian, k, true);
    let evecs = result
        .eigenvectors
        .expect("lanczos must return eigenvectors");

    // U ≈ V_k · diag(cos(θ_i t)) · V_k^T
    let actual_k = result.eigenvalues.len();
    let mut u_approx = DMatrix::zeros(n, n);

    (0..actual_k).for_each(|i| {
        let cos_val = (t * result.eigenvalues[i].max(0.0)).cos();
        let v = evecs.column(i);
        (0..n)
            .flat_map(|r| (r..n).map(move |c| (r, c)))
            .for_each(|(r, c)| {
                let contribution = cos_val * v[r] * v[c];
                u_approx[(r, c)] += contribution;
                if r != c {
                    u_approx[(c, r)] += contribution;
                }
            });
    });

    let evolved = &u_approx * rho * u_approx.transpose();

    let trace: f64 = (0..evolved.nrows()).map(|i| evolved[(i, i)]).sum();
    if trace > 1e-15 {
        evolved / trace
    } else {
        DMatrix::identity(n, n) / n as f64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EPS: f64 = 1e-10;

    #[test]
    fn test_lanczos_diagonal_matrix() {
        // A diagonal matrix's eigenvalues are its diagonal entries.
        // Lanczos should recover them exactly (or very closely).
        let a = DMatrix::from_diagonal(&DVector::from_vec(vec![1.0, 3.0, 5.0, 7.0]));
        let result = lanczos(&a, 4, false);
        // Eigenvalues should be [1, 3, 5, 7] sorted ascending
        assert_eq!(result.eigenvalues.len(), 4);
        assert!((result.eigenvalues[0] - 1.0).abs() < EPS);
        assert!((result.eigenvalues[1] - 3.0).abs() < EPS);
        assert!((result.eigenvalues[2] - 5.0).abs() < EPS);
        assert!((result.eigenvalues[3] - 7.0).abs() < EPS);
    }

    #[test]
    fn test_lanczos_single_element() {
        // Edge case: 1x1 matrix
        let a = DMatrix::from_element(1, 1, 42.0);
        let result = lanczos(&a, 1, true);
        assert_eq!(result.eigenvalues.len(), 1);
        assert!((result.eigenvalues[0] - 42.0).abs() < EPS);
        // Eigenvector should be a 1x1 matrix with value +/-1
        let vecs = result.eigenvectors.unwrap();
        assert!((vecs[(0, 0)].abs() - 1.0).abs() < EPS);
    }

    #[test]
    fn test_lanczos_zero_k() {
        // k = 0 should return empty results
        let a = DMatrix::from_diagonal(&DVector::from_vec(vec![1.0, 2.0, 3.0]));
        let result = lanczos(&a, 0, false);
        assert!(result.eigenvalues.is_empty());
        assert_eq!(result.iterations, 0);
        assert!(result.residuals.is_empty());
    }

    #[test]
    fn test_lanczos_eigenvalue_sum_equals_trace() {
        // For a symmetric matrix, the sum of eigenvalues equals the trace.
        let a = DMatrix::from_row_slice(3, 3, &[4.0, 1.0, 0.0, 1.0, 3.0, 1.0, 0.0, 1.0, 2.0]);
        let trace: f64 = (0..3).map(|i| a[(i, i)]).sum();
        let result = lanczos(&a, 3, false);
        let eig_sum: f64 = result.eigenvalues.iter().sum();
        assert!(
            (eig_sum - trace).abs() < EPS,
            "eigenvalue sum {} should equal trace {}",
            eig_sum,
            trace
        );
    }

    #[test]
    fn test_top_k_eigenvalues_descending() {
        // top_k_eigenvalues should return eigenvalues in descending order.
        let a = DMatrix::from_diagonal(&DVector::from_vec(vec![10.0, 1.0, 5.0, 3.0]));
        let top2 = top_k_eigenvalues(&a, 2);
        assert!(top2.len() <= 2);
        // Largest eigenvalue should be ~10, second ~5
        assert!((top2[0] - 10.0).abs() < EPS);
        assert!((top2[1] - 5.0).abs() < EPS);
    }

    #[test]
    fn test_spectral_gap_lanczos_diagonal() {
        // Spectral gap of diag(1, 3) should be 3 - 1 = 2.
        let a = DMatrix::from_diagonal(&DVector::from_vec(vec![1.0, 3.0]));
        let gap = spectral_gap_lanczos(&a);
        assert!(
            (gap - 2.0).abs() < EPS,
            "spectral gap should be 2.0, got {}",
            gap
        );
    }

    #[test]
    fn test_power_iteration_dominant_eigenvalue() {
        // Power iteration should converge to the largest eigenvalue.
        let a = DMatrix::from_diagonal(&DVector::from_vec(vec![1.0, 2.0, 7.0]));
        let (lambda_max, _eigvec) = power_iteration(&a, 1000, 1e-12);
        assert!(
            (lambda_max - 7.0).abs() < 1e-6,
            "power iteration should find lambda_max = 7.0, got {}",
            lambda_max
        );
    }

    #[test]
    fn test_heat_kernel_identity_at_t_zero() {
        // At t=0, the heat kernel e^{-0*L} should be close to the identity
        // (projected onto the Lanczos subspace).
        let lap =
            DMatrix::from_row_slice(3, 3, &[2.0, -1.0, -1.0, -1.0, 2.0, -1.0, -1.0, -1.0, 2.0]);
        let kernel = heat_kernel_lanczos(&lap, 0.0, 3);
        // At t=0, e^{-0*L} = I, so kernel should approximate identity
        (0..3)
            .flat_map(|i| (0..3).map(move |j| (i, j)))
            .for_each(|(i, j)| {
                let expected = if i == j { 1.0 } else { 0.0 };
                assert!(
                    (kernel[(i, j)] - expected).abs() < 1e-6,
                    "heat_kernel_lanczos at t=0: [{},{}] = {}, expected {}",
                    i,
                    j,
                    kernel[(i, j)],
                    expected
                );
            });
    }

    #[test]
    fn test_entropy_approx_pure_state() {
        // A pure state (rank 1 density matrix) has zero entropy.
        // rho = |0><0| = diag(1, 0, 0)
        let mut rho = DMatrix::zeros(3, 3);
        rho[(0, 0)] = 1.0;
        let entropy = entropy_approx(&rho, 3);
        assert!(
            entropy.abs() < EPS,
            "pure state entropy should be 0, got {}",
            entropy
        );
    }

    #[test]
    fn test_effective_rank_diagonal() {
        // diag(1, 1, 0.0001) should have effective rank 2 at threshold 0.001
        let a = DMatrix::from_diagonal(&DVector::from_vec(vec![1.0, 1.0, 0.0001]));
        let rank = effective_rank(&a, 0.001, 3);
        assert_eq!(rank, 2, "effective rank should be 2, got {}", rank);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__lanczos.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__lanczos.rs bytes=13553 sha256=b656858138e3b5abb59bec334726710a966e14eeaba7649174eb03ca297a89a7

use nalgebra::{DMatrix, DVector};

#[derive(Debug, Clone)]
pub struct LanczosResult {
    pub eigenvalues: Vec<f64>,
    pub eigenvectors: Option<DMatrix<f64>>,
    pub iterations: usize,
    pub residuals: Vec<f64>,
}

pub fn lanczos(a: &DMatrix<f64>, k: usize, compute_vectors: bool) -> LanczosResult {
    let n = a.nrows();
    assert_eq!(n, a.ncols(), "matrix must be square");
    debug_assert!(
        (a - a.transpose()).amax() < 1e-10,
        "lanczos requires a symmetric matrix"
    );
    let k = k.min(n); // can't exceed matrix dimension

    if k == 0 {
        return LanczosResult {
            eigenvalues: vec![],
            eigenvectors: if compute_vectors {
                Some(DMatrix::zeros(n, 0))
            } else {
                None
            },
            iterations: 0,
            residuals: vec![],
        };
    }

    let mut alpha = vec![0.0f64; k]; // diagonal
    let mut beta = vec![0.0f64; k]; // sub/super-diagonal

    let mut q_vecs: Vec<DVector<f64>> = Vec::with_capacity(k);

    let mut q = DVector::from_fn(n, |i, _| {
        let x = (i as f64 + 1.0) * 0.618033988749895; // golden ratio
        x.fract() - 0.5
    });
    let q_norm = q.norm();
    if q_norm > 1e-15 {
        q /= q_norm;
    }

    let mut q_prev = DVector::zeros(n);
    let mut w = DVector::zeros(n); // reuse allocation
    let mut actual_k = k;

    (0..k)
        .try_for_each(|j| {
            q_vecs.push(q.clone());

            w.gemv(1.0, a, &q, 0.0);

            alpha[j] = q.dot(&w);

            w -= &q * alpha[j];
            if j > 0 {
                w -= &q_prev * beta[j - 1];
            }

            q_vecs.iter().for_each(|qi| {
                let overlap = qi.dot(&w);
                w -= qi * overlap;
            });

            beta[j] = w.norm();

            if beta[j] < 1e-12 {
                actual_k = j + 1;
                return Err(()); // Break
            }

            q_prev.copy_from(&q);
            q.copy_from(&w);
            q /= beta[j];
            Ok(())
        })
        .ok();

    let t_mat = (0..actual_k).fold(DMatrix::zeros(actual_k, actual_k), |mut t, i| {
        t[(i, i)] = alpha[i];
        if i + 1 < actual_k {
            t[(i, i + 1)] = beta[i];
            t[(i + 1, i)] = beta[i];
        }
        t
    });

    let eig = nalgebra::SymmetricEigen::new(t_mat);

    let mut indexed: Vec<(usize, f64)> = eig
        .eigenvalues
        .iter()
        .enumerate()
        .map(|(i, &v)| (i, v))
        .collect();
    indexed.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap());

    let eigenvalues: Vec<f64> = indexed.iter().map(|(_, v)| *v).collect();

    let residuals: Vec<f64> = if actual_k > 0 {
        let last_beta = if actual_k <= k {
            beta[actual_k.saturating_sub(1)]
        } else {
            0.0
        };
        indexed
            .iter()
            .map(|&(orig_idx, _)| {
                let last_component = eig.eigenvectors[(actual_k - 1, orig_idx)].abs();
                last_beta * last_component
            })
            .collect()
    } else {
        vec![]
    };

    let eigenvectors = if compute_vectors {
        let mut q_mat = DMatrix::zeros(n, actual_k);
        {
            let mut __iter = (q_vecs.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((col, qv)) => {
                        q_mat.set_column(col, qv);
                    }
                    None => break,
                }
            }
        }

        let mut vectors = DMatrix::zeros(n, actual_k);
        {
            let mut __iter = (indexed.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((new_col, &(orig_col, _))) => {
                        let s_col = eig.eigenvectors.column(orig_col);
                        let ritz_vec = &q_mat * s_col;
                        vectors.set_column(new_col, &ritz_vec);
                    }
                    None => break,
                }
            }
        }
        Some(vectors)
    } else {
        None
    };

    LanczosResult {
        eigenvalues,
        eigenvectors,
        iterations: actual_k,
        residuals,
    }
}

pub fn top_k_eigenvalues(a: &DMatrix<f64>, k: usize) -> Vec<f64> {
    let k = k.min(a.nrows());
    let result = lanczos(a, k, false);
    result.eigenvalues.into_iter().rev().take(k).collect()
}

pub fn spectral_gap_lanczos(a: &DMatrix<f64>) -> f64 {
    let result = lanczos(a, 2.min(a.nrows()), false);
    if result.eigenvalues.len() >= 2 {
        result.eigenvalues[1] - result.eigenvalues[0]
    } else {
        0.0
    }
}

pub fn largest_eigenvalue(a: &DMatrix<f64>) -> f64 {
    let result = lanczos(a, 6.min(a.nrows()), false);
    result.eigenvalues.last().copied().unwrap_or(0.0)
}

pub fn smallest_eigenvalue(a: &DMatrix<f64>) -> f64 {
    let result = lanczos(a, 6.min(a.nrows()), false);
    result.eigenvalues.first().copied().unwrap_or(0.0)
}

pub fn entropy_approx(rho: &DMatrix<f64>, k: usize) -> f64 {
    let result = lanczos(rho, k.min(rho.nrows()), false);
    let mut entropy = 0.0;
    {
        let mut __iter = (&result.eigenvalues).into_iter();
        loop {
            match __iter.next() {
                Some(&lambda) => {
                    if lambda > 1e-15 {
                        entropy -= lambda * lambda.ln();
                    }
                }
                None => break,
            }
        }
    }
    entropy
}

pub fn effective_rank(a: &DMatrix<f64>, threshold: f64, max_k: usize) -> usize {
    let result = lanczos(a, max_k.min(a.nrows()), false);
    result
        .eigenvalues
        .iter()
        .filter(|&&v| v.abs() > threshold)
        .count()
}

pub fn power_iteration(a: &DMatrix<f64>, max_iters: usize, tol: f64) -> (f64, DVector<f64>) {
    let n = a.nrows();
    let mut v = DVector::from_fn(n, |i, _| {
        let x = (i as f64 + 1.0) * 0.618033988749895;
        x.fract() - 0.5
    });
    let v_norm = v.norm();
    if v_norm > 1e-15 {
        v /= v_norm;
    }

    let mut lambda = 0.0;

    (0..max_iters)
        .try_for_each(|_| {
            let w = a * &v;
            let new_lambda = v.dot(&w);

            let w_norm = w.norm();
            if w_norm > 1e-15 {
                v = w / w_norm;
            }

            if (new_lambda - lambda).abs() < tol {
                lambda = new_lambda;
                return Err(()); // Break
            }
            lambda = new_lambda;
            Ok(())
        })
        .ok();

    (lambda, v)
}

pub fn heat_kernel_lanczos(laplacian: &DMatrix<f64>, t: f64, k: usize) -> DMatrix<f64> {
    let n = laplacian.nrows();
    let k = k.min(n);

    let result = lanczos(laplacian, k, true);
    let evecs = result
        .eigenvectors
        .expect("lanczos must return eigenvectors");

    let actual_k = result.eigenvalues.len();
    let mut kernel = DMatrix::zeros(n, n);

    (0..actual_k).for_each(|i| {
        let exp_val = (-t * result.eigenvalues[i].max(0.0)).exp();
        let v = evecs.column(i);
        (0..n)
            .flat_map(|r| (r..n).map(move |c| (r, c)))
            .for_each(|(r, c)| {
                let contribution = exp_val * v[r] * v[c];
                kernel[(r, c)] += contribution;
                if r != c {
                    kernel[(c, r)] += contribution;
                }
            });
    });

    kernel
}

pub fn spectral_diffusion_lanczos(
    rho: &DMatrix<f64>,
    laplacian: &DMatrix<f64>,
    t: f64,
    k: usize,
) -> DMatrix<f64> {
    let kernel = heat_kernel_lanczos(laplacian, t, k);
    let evolved = &kernel * rho * kernel.transpose();

    let trace: f64 = (0..evolved.nrows()).map(|i| evolved[(i, i)]).sum();
    if trace > 1e-15 {
        evolved / trace
    } else {
        let n = rho.nrows();
        DMatrix::identity(n, n) / n as f64
    }
}

pub fn quantum_walk_lanczos(
    rho: &DMatrix<f64>,
    laplacian: &DMatrix<f64>,
    t: f64,
    k: usize,
) -> DMatrix<f64> {
    let n = laplacian.nrows();
    let k = k.min(n);

    let result = lanczos(laplacian, k, true);
    let evecs = result
        .eigenvectors
        .expect("lanczos must return eigenvectors");

    let actual_k = result.eigenvalues.len();
    let mut u_approx = DMatrix::zeros(n, n);

    (0..actual_k).for_each(|i| {
        let cos_val = (t * result.eigenvalues[i].max(0.0)).cos();
        let v = evecs.column(i);
        (0..n)
            .flat_map(|r| (r..n).map(move |c| (r, c)))
            .for_each(|(r, c)| {
                let contribution = cos_val * v[r] * v[c];
                u_approx[(r, c)] += contribution;
                if r != c {
                    u_approx[(c, r)] += contribution;
                }
            });
    });

    let evolved = &u_approx * rho * u_approx.transpose();

    let trace: f64 = (0..evolved.nrows()).map(|i| evolved[(i, i)]).sum();
    if trace > 1e-15 {
        evolved / trace
    } else {
        DMatrix::identity(n, n) / n as f64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EPS: f64 = 1e-10;

    #[test]
    fn test_lanczos_diagonal_matrix() {
        let a = DMatrix::from_diagonal(&DVector::from_vec(vec![1.0, 3.0, 5.0, 7.0]));
        let result = lanczos(&a, 4, false);
        assert_eq!(result.eigenvalues.len(), 4);
        assert!((result.eigenvalues[0] - 1.0).abs() < EPS);
        assert!((result.eigenvalues[1] - 3.0).abs() < EPS);
        assert!((result.eigenvalues[2] - 5.0).abs() < EPS);
        assert!((result.eigenvalues[3] - 7.0).abs() < EPS);
    }

    #[test]
    fn test_lanczos_single_element() {
        let a = DMatrix::from_element(1, 1, 42.0);
        let result = lanczos(&a, 1, true);
        assert_eq!(result.eigenvalues.len(), 1);
        assert!((result.eigenvalues[0] - 42.0).abs() < EPS);
        let vecs = result.eigenvectors.unwrap();
        assert!((vecs[(0, 0)].abs() - 1.0).abs() < EPS);
    }

    #[test]
    fn test_lanczos_zero_k() {
        let a = DMatrix::from_diagonal(&DVector::from_vec(vec![1.0, 2.0, 3.0]));
        let result = lanczos(&a, 0, false);
        assert!(result.eigenvalues.is_empty());
        assert_eq!(result.iterations, 0);
        assert!(result.residuals.is_empty());
    }

    #[test]
    fn test_lanczos_eigenvalue_sum_equals_trace() {
        let a = DMatrix::from_row_slice(3, 3, &[4.0, 1.0, 0.0, 1.0, 3.0, 1.0, 0.0, 1.0, 2.0]);
        let trace: f64 = (0..3).map(|i| a[(i, i)]).sum();
        let result = lanczos(&a, 3, false);
        let eig_sum: f64 = result.eigenvalues.iter().sum();
        assert!(
            (eig_sum - trace).abs() < EPS,
            "eigenvalue sum {} should equal trace {}",
            eig_sum,
            trace
        );
    }

    #[test]
    fn test_top_k_eigenvalues_descending() {
        let a = DMatrix::from_diagonal(&DVector::from_vec(vec![10.0, 1.0, 5.0, 3.0]));
        let top2 = top_k_eigenvalues(&a, 2);
        assert!(top2.len() <= 2);
        assert!((top2[0] - 10.0).abs() < EPS);
        assert!((top2[1] - 5.0).abs() < EPS);
    }

    #[test]
    fn test_spectral_gap_lanczos_diagonal() {
        let a = DMatrix::from_diagonal(&DVector::from_vec(vec![1.0, 3.0]));
        let gap = spectral_gap_lanczos(&a);
        assert!(
            (gap - 2.0).abs() < EPS,
            "spectral gap should be 2.0, got {}",
            gap
        );
    }

    #[test]
    fn test_power_iteration_dominant_eigenvalue() {
        let a = DMatrix::from_diagonal(&DVector::from_vec(vec![1.0, 2.0, 7.0]));
        let (lambda_max, _eigvec) = power_iteration(&a, 1000, 1e-12);
        assert!(
            (lambda_max - 7.0).abs() < 1e-6,
            "power iteration should find lambda_max = 7.0, got {}",
            lambda_max
        );
    }

    #[test]
    fn test_heat_kernel_identity_at_t_zero() {
        let lap =
            DMatrix::from_row_slice(3, 3, &[2.0, -1.0, -1.0, -1.0, 2.0, -1.0, -1.0, -1.0, 2.0]);
        let kernel = heat_kernel_lanczos(&lap, 0.0, 3);
        (0..3)
            .flat_map(|i| (0..3).map(move |j| (i, j)))
            .for_each(|(i, j)| {
                let expected = if i == j { 1.0 } else { 0.0 };
                assert!(
                    (kernel[(i, j)] - expected).abs() < 1e-6,
                    "heat_kernel_lanczos at t=0: [{},{}] = {}, expected {}",
                    i,
                    j,
                    kernel[(i, j)],
                    expected
                );
            });
    }

    #[test]
    fn test_entropy_approx_pure_state() {
        let mut rho = DMatrix::zeros(3, 3);
        rho[(0, 0)] = 1.0;
        let entropy = entropy_approx(&rho, 3);
        assert!(
            entropy.abs() < EPS,
            "pure state entropy should be 0, got {}",
            entropy
        );
    }

    #[test]
    fn test_effective_rank_diagonal() {
        let a = DMatrix::from_diagonal(&DVector::from_vec(vec![1.0, 1.0, 0.0001]));
        let rank = effective_rank(&a, 0.001, 3);
        assert_eq!(rank, 2, "effective rank should be 2, got {}", rank);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__lanczos.rs
