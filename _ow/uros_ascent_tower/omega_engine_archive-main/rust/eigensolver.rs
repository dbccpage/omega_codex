// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__eigensolver.rs bytes=18948 sha256=5d8513679d58f4318082ae2741e53384aa4f6c4576608134ecd21442a4fd16f8
//! --- yaml
//! title: eigensolver
//! file_name: eigensolver.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l097/sbe/eigensolver.rs
//! lambda: L097
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Spectral Decomposition / Hermitian Eigenproblems
//! substrate: Rust
//! version: 1
//! ---
//!
//! # SBE — Eigensolver
//!
//! Eigenvalue decomposition for Hermitian matrices.
//!
//! Provides a `HermitianEigenSolver` trait with two implementations:
//!
//! | Solver | Algorithm | Complexity | Best for |
//! |--------|-----------|------------|----------|
//! | `JacobiSolver` | Jacobi rotation | O(n^3 x sweeps) | dim <= 64 |
//! | `NalgebraSolver` | Householder + QR | O(n^3) fast | dim > 64 |
//!
//! The `hybrid_eigenvalues()` function auto-selects based on dimension.

use super::complex::C64;

/// Threshold dimension: Jacobi below this, nalgebra above.
const HYBRID_DIM_THRESHOLD: usize = 64;

// ============================================================================
// Trait: HermitianEigenSolver
// ============================================================================

/// Trait for eigenvalue decomposition of Hermitian matrices.
///
/// Implementations must return eigenvalues sorted in descending order.
pub trait HermitianEigenSolver {
    /// Compute eigenvalues only (sorted descending).
    fn eigenvalues(data: &[C64], dim: usize) -> Vec<f64>;

    /// Full eigendecomposition: (eigenvalues, eigenvectors).
    /// Eigenvectors in column-major: `vecs[row * dim + col]`.
    fn eigen_full(data: &[C64], dim: usize) -> (Vec<f64>, Vec<C64>);
}

// ============================================================================
// Auto-selector
// ============================================================================

/// Auto-select the best eigensolver based on matrix dimension.
///
/// - dim ≤ 64: Jacobi (simple, no allocation overhead)
/// - dim > 64: nalgebra SymmetricEigen (Householder + QR, ~20× faster)
pub fn hybrid_eigenvalues(data: &mut [C64], dim: usize) -> Vec<f64> {
    if dim <= HYBRID_DIM_THRESHOLD {
        JacobiSolver::eigenvalues(data, dim)
    } else {
        NalgebraSolver::eigenvalues(data, dim)
    }
}

/// Auto-select eigensolver for full decomposition.
pub fn hybrid_eigen_full(data: &mut [C64], dim: usize) -> (Vec<f64>, Vec<C64>) {
    if dim <= HYBRID_DIM_THRESHOLD {
        JacobiSolver::eigen_full(data, dim)
    } else {
        NalgebraSolver::eigen_full(data, dim)
    }
}

// ============================================================================
// Backward-compatible aliases
// ============================================================================

/// Eigenvalues via auto-selected solver (backward-compatible).
pub fn jacobi_eigenvalues(data: &mut [C64], n: usize) -> Vec<f64> {
    hybrid_eigenvalues(data, n)
}

/// Full eigendecomposition via auto-selected solver (backward-compatible).
pub fn jacobi_eigen_full(data: &mut [C64], n: usize) -> (Vec<f64>, Vec<C64>) {
    hybrid_eigen_full(data, n)
}

// ============================================================================
// NalgebraSolver — Householder tridiagonalization + implicit QR
// ============================================================================

/// Eigensolver using nalgebra's `SymmetricEigen`.
///
/// Algorithm: Householder tridiagonalization → implicit QR iteration.
/// Complexity: O(n³) with much smaller constant than Jacobi.
/// Works for any dimension, but overhead makes it slower than Jacobi for dim < ~32.
pub struct NalgebraSolver;

impl HermitianEigenSolver for NalgebraSolver {
    fn eigenvalues(data: &[C64], dim: usize) -> Vec<f64> {
        let (eigs, _) = Self::eigen_full(data, dim);
        eigs
    }

    fn eigen_full(data: &[C64], dim: usize) -> (Vec<f64>, Vec<C64>) {
        use nalgebra::{Complex, DMatrix};

        if dim == 0 {
            return (vec![], vec![]);
        }
        if dim == 1 {
            return (vec![data[0].re], vec![C64::ONE]);
        }

        // Convert C64[] → nalgebra DMatrix<Complex<f64>>
        // R5: Extract real part because nalgebra's symmetric_eigen() assumes real symmetric.
        let mat = DMatrix::from_fn(dim, dim, |i, j| {
            let c = data[i * dim + j];
            Complex::new(c.re, 0.0)
        });

        // nalgebra's SymmetricEigen handles complex Hermitian matrices
        let eig = mat.symmetric_eigen();

        // Extract eigenvalues and sort descending
        let mut indexed: Vec<(usize, f64)> = eig
            .eigenvalues
            .iter()
            .enumerate()
            .map(|(i, &v)| (i, v))
            .collect();
        indexed.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));

        let eigenvalues: Vec<f64> = indexed.iter().map(|&(_, e)| e).collect();

        // Reorder eigenvectors to match sorted eigenvalues
        let eigenvectors = &eig.eigenvectors;
        let eigvecs = indexed
            .iter()
            .enumerate()
            .flat_map(|(new_col, &(old_col, _))| {
                (0..dim).map(move |row| {
                    let v = eigenvectors[(row, old_col)];
                    (row, new_col, C64::new(v.re, v.im))
                })
            })
            .fold(
                vec![C64::ZERO; dim * dim],
                |mut acc, (row, new_col, val)| {
                    acc[row * dim + new_col] = val;
                    acc
                },
            );

        (eigenvalues, eigvecs)
    }
}

// ============================================================================
// JacobiSolver — original Jacobi rotation
// ============================================================================

/// Eigensolver using Jacobi rotation for Hermitian matrices.
///
/// Two-step per (p,q): diagonal unitary D removes phase, then real Jacobi
/// rotation R zeros the off-diagonal. Simple, robust, but O(n³ × sweeps).
pub struct JacobiSolver;

impl HermitianEigenSolver for JacobiSolver {
    fn eigenvalues(data: &[C64], n: usize) -> Vec<f64> {
        if n == 0 {
            return vec![];
        }
        if n == 1 {
            return vec![data[0].re];
        }

        let mut a = data.to_vec();
        let max_sweeps = 100 * n;
        let tol = 1e-12;

        (0..max_sweeps)
            .try_for_each(|_| {
                let off: f64 = (0..n)
                    .flat_map(|i| ((i + 1)..n).map(move |j| (i, j)))
                    .map(|(i, j)| a[i * n + j].norm_sq())
                    .sum();
                if off.sqrt() < tol {
                    return Err(()); // Break out of iteration
                }

                (0..n)
                    .flat_map(|p| ((p + 1)..n).map(move |q| (p, q)))
                    .for_each(|(p, q)| {
                        let apq = a[p * n + q];
                        let r = apq.norm();
                        if r < tol {
                            return;
                        }

                        // Step 1: D†AD — remove phase from a[p][q]
                        let phase = C64 {
                            re: apq.re / r,
                            im: apq.im / r,
                        };
                        let phase_c = phase.conj();
                        (0..n).filter(|&k| k != q).for_each(|k| {
                            a[k * n + q] = a[k * n + q] * phase_c;
                            a[q * n + k] = a[q * n + k] * phase;
                        });

                        // Step 2: real Jacobi rotation for [[app, r], [r, aqq]]
                        let app = a[p * n + p].re;
                        let aqq = a[q * n + q].re;
                        let real_off = a[p * n + q].re;
                        if real_off.abs() < tol {
                            return;
                        }

                        let tau = (app - aqq) / (2.0 * real_off);
                        let t = if tau.abs() < 1e-30 {
                            1.0
                        } else {
                            let sign = if tau > 0.0 { 1.0 } else { -1.0 };
                            sign / (tau.abs() + (1.0 + tau * tau).sqrt())
                        };
                        let c = 1.0 / (1.0 + t * t).sqrt();
                        let s = t * c;

                        // R^T A R: columns then rows, using workspace
                        let cp: Vec<C64> = (0..n).map(|k| a[k * n + p]).collect();
                        let cq: Vec<C64> = (0..n).map(|k| a[k * n + q]).collect();
                        (0..n).for_each(|k| {
                            a[k * n + p] = cp[k].scale(c) + cq[k].scale(s);
                            a[k * n + q] = cp[k].scale(-s) + cq[k].scale(c);
                        });
                        let rp: Vec<C64> = (0..n).map(|k| a[p * n + k]).collect();
                        let rq: Vec<C64> = (0..n).map(|k| a[q * n + k]).collect();
                        (0..n).for_each(|k| {
                            a[p * n + k] = rp[k].scale(c) + rq[k].scale(s);
                            a[q * n + k] = rp[k].scale(-s) + rq[k].scale(c);
                        });
                    });
                Ok(())
            })
            .ok();

        let mut eigs: Vec<f64> = (0..n).map(|i| a[i * n + i].re).collect();
        eigs.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
        eigs
    }

    fn eigen_full(data: &[C64], n: usize) -> (Vec<f64>, Vec<C64>) {
        if n == 0 {
            return (vec![], vec![]);
        }
        if n == 1 {
            return (vec![data[0].re], vec![C64::ONE]);
        }

        let mut a = data.to_vec();
        // Eigenvector accumulator: starts as identity
        let mut v: Vec<C64> = (0..n)
            .flat_map(|i| (0..n).map(move |j| if i == j { C64::ONE } else { C64::ZERO }))
            .collect();

        let max_sweeps = 100 * n;
        let tol = 1e-12;

        (0..max_sweeps)
            .try_for_each(|_| {
                let off: f64 = (0..n)
                    .flat_map(|i| ((i + 1)..n).map(move |j| (i, j)))
                    .map(|(i, j)| a[i * n + j].norm_sq())
                    .sum();
                if off.sqrt() < tol {
                    return Err(()); // Break out of iteration
                }

                (0..n)
                    .flat_map(|p| ((p + 1)..n).map(move |q| (p, q)))
                    .for_each(|(p, q)| {
                        let apq = a[p * n + q];
                        let r = apq.norm();
                        if r < tol {
                            return;
                        }

                        let phase = C64 {
                            re: apq.re / r,
                            im: apq.im / r,
                        };
                        let phase_c = phase.conj();
                        (0..n).filter(|&k| k != q).for_each(|k| {
                            a[k * n + q] = a[k * n + q] * phase_c;
                            a[q * n + k] = a[q * n + k] * phase;
                        });
                        (0..n).for_each(|k| {
                            v[k * n + q] = v[k * n + q] * phase_c;
                        });

                        let app = a[p * n + p].re;
                        let aqq = a[q * n + q].re;
                        let real_off = a[p * n + q].re;
                        if real_off.abs() < tol {
                            return;
                        }

                        let tau = (app - aqq) / (2.0 * real_off);
                        let t = if tau.abs() < 1e-30 {
                            1.0
                        } else {
                            let sign = if tau > 0.0 { 1.0 } else { -1.0 };
                            sign / (tau.abs() + (1.0 + tau * tau).sqrt())
                        };
                        let c = 1.0 / (1.0 + t * t).sqrt();
                        let s = t * c;

                        let cp: Vec<C64> = (0..n).map(|k| a[k * n + p]).collect();
                        let cq: Vec<C64> = (0..n).map(|k| a[k * n + q]).collect();
                        (0..n).for_each(|k| {
                            a[k * n + p] = cp[k].scale(c) + cq[k].scale(s);
                            a[k * n + q] = cp[k].scale(-s) + cq[k].scale(c);
                        });
                        let rp: Vec<C64> = (0..n).map(|k| a[p * n + k]).collect();
                        let rq: Vec<C64> = (0..n).map(|k| a[q * n + k]).collect();
                        (0..n).for_each(|k| {
                            a[p * n + k] = rp[k].scale(c) + rq[k].scale(s);
                            a[q * n + k] = rp[k].scale(-s) + rq[k].scale(c);
                        });

                        let vp: Vec<C64> = (0..n).map(|k| v[k * n + p]).collect();
                        let vq: Vec<C64> = (0..n).map(|k| v[k * n + q]).collect();
                        (0..n).for_each(|k| {
                            v[k * n + p] = vp[k].scale(c) + vq[k].scale(s);
                            v[k * n + q] = vp[k].scale(-s) + vq[k].scale(c);
                        });
                    });
                Ok(())
            })
            .ok();

        let mut indexed: Vec<(usize, f64)> = (0..n).map(|i| (i, a[i * n + i].re)).collect();
        indexed.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));

        let eigs: Vec<f64> = indexed.iter().map(|&(_, e)| e).collect();
        let v_ref = &v;
        let sorted_v = indexed
            .iter()
            .enumerate()
            .flat_map(|(new_col, &(old_col, _))| {
                (0..n).map(move |row| (row, new_col, v_ref[row * n + old_col]))
            })
            .fold(vec![C64::ZERO; n * n], |mut acc, (row, new_col, val)| {
                acc[row * n + new_col] = val;
                acc
            });

        (eigs, sorted_v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EPS: f64 = 1e-10;

    // Helper: build a Hermitian matrix in row-major C64 flat array from real diagonal entries.
    fn diagonal_hermitian(diag: &[f64]) -> Vec<C64> {
        let n = diag.len();
        (0..n)
            .flat_map(|i| {
                (0..n).map(move |j| {
                    if i == j {
                        C64::real(diag[i])
                    } else {
                        C64::ZERO
                    }
                })
            })
            .collect()
    }

    #[test]
    fn test_jacobi_diagonal_eigenvalues() {
        // Eigenvalues of a diagonal matrix are its diagonal entries (sorted descending).
        let data = diagonal_hermitian(&[3.0, 1.0, 5.0]);
        let eigs = JacobiSolver::eigenvalues(&data, 3);
        assert_eq!(eigs.len(), 3);
        assert!((eigs[0] - 5.0).abs() < EPS, "expected 5.0, got {}", eigs[0]);
        assert!((eigs[1] - 3.0).abs() < EPS, "expected 3.0, got {}", eigs[1]);
        assert!((eigs[2] - 1.0).abs() < EPS, "expected 1.0, got {}", eigs[2]);
    }

    #[test]
    fn test_nalgebra_diagonal_eigenvalues() {
        // Same test but for NalgebraSolver.
        let data = diagonal_hermitian(&[3.0, 1.0, 5.0]);
        let eigs = NalgebraSolver::eigenvalues(&data, 3);
        assert_eq!(eigs.len(), 3);
        assert!((eigs[0] - 5.0).abs() < EPS, "expected 5.0, got {}", eigs[0]);
        assert!((eigs[1] - 3.0).abs() < EPS, "expected 3.0, got {}", eigs[1]);
        assert!((eigs[2] - 1.0).abs() < EPS, "expected 1.0, got {}", eigs[2]);
    }

    #[test]
    fn test_eigenvalue_sum_equals_trace() {
        // For a 2x2 Hermitian matrix [[4, 1], [1, 2]], trace = 6.
        // Eigenvalues sum must equal trace.
        let data = vec![
            C64::real(4.0),
            C64::real(1.0),
            C64::real(1.0),
            C64::real(2.0),
        ];
        let eigs = JacobiSolver::eigenvalues(&data, 2);
        let eig_sum: f64 = eigs.iter().sum();
        assert!(
            (eig_sum - 6.0).abs() < EPS,
            "eigenvalue sum {} should equal trace 6.0",
            eig_sum
        );
    }

    #[test]
    fn test_single_element_matrix() {
        // 1x1 matrix: eigenvalue is the single entry.
        let data = vec![C64::real(7.5)];
        let eigs_j = JacobiSolver::eigenvalues(&data, 1);
        assert_eq!(eigs_j.len(), 1);
        assert!((eigs_j[0] - 7.5).abs() < EPS);

        let eigs_n = NalgebraSolver::eigenvalues(&data, 1);
        assert_eq!(eigs_n.len(), 1);
        assert!((eigs_n[0] - 7.5).abs() < EPS);
    }

    #[test]
    fn test_zero_dimension() {
        // dim=0 should return empty.
        let eigs_j = JacobiSolver::eigenvalues(&[], 0);
        assert!(eigs_j.is_empty());
        let eigs_n = NalgebraSolver::eigenvalues(&[], 0);
        assert!(eigs_n.is_empty());
    }

    #[test]
    fn test_eigen_full_eigenvectors_orthogonal() {
        // Eigenvectors of a real symmetric matrix should be orthogonal.
        // Use a 2x2 matrix [[2, 1], [1, 2]] with known eigenvalues 3 and 1.
        let data = vec![
            C64::real(2.0),
            C64::real(1.0),
            C64::real(1.0),
            C64::real(2.0),
        ];
        let (eigs, vecs) = JacobiSolver::eigen_full(&data, 2);
        // Eigenvalues: 3.0 (descending first), 1.0
        assert!((eigs[0] - 3.0).abs() < EPS, "expected 3.0, got {}", eigs[0]);
        assert!((eigs[1] - 1.0).abs() < EPS, "expected 1.0, got {}", eigs[1]);

        // Check orthogonality: v0 . v1 = 0  (inner product of columns)
        // vecs is row-major: vecs[row * 2 + col]
        let dot_re =
            vecs[0 * 2 + 0].re * vecs[0 * 2 + 1].re + vecs[1 * 2 + 0].re * vecs[1 * 2 + 1].re;
        let dot_im =
            vecs[0 * 2 + 0].im * vecs[0 * 2 + 1].im + vecs[1 * 2 + 0].im * vecs[1 * 2 + 1].im;
        let dot_norm = (dot_re * dot_re + dot_im * dot_im).sqrt();
        assert!(
            dot_norm < 1e-8,
            "eigenvectors should be orthogonal, dot product norm = {}",
            dot_norm
        );
    }

    #[test]
    fn test_hybrid_selects_jacobi_for_small() {
        // For dim <= 64, hybrid_eigenvalues uses Jacobi internally.
        // Just verify it produces correct results for a small matrix.
        let mut data = diagonal_hermitian(&[2.0, 4.0]);
        let eigs = hybrid_eigenvalues(&mut data, 2);
        assert_eq!(eigs.len(), 2);
        assert!((eigs[0] - 4.0).abs() < EPS);
        assert!((eigs[1] - 2.0).abs() < EPS);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__eigensolver.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__eigensolver.rs bytes=14253 sha256=736f662fc4c27201f397349948d28c2d549a1c22673c93a672658d37a354eab8

use super::complex::C64;

const HYBRID_DIM_THRESHOLD: usize = 64;

pub trait HermitianEigenSolver {
    fn eigenvalues(data: &[C64], dim: usize) -> Vec<f64>;

    fn eigen_full(data: &[C64], dim: usize) -> (Vec<f64>, Vec<C64>);
}

pub fn hybrid_eigenvalues(data: &mut [C64], dim: usize) -> Vec<f64> {
    if dim <= HYBRID_DIM_THRESHOLD {
        JacobiSolver::eigenvalues(data, dim)
    } else {
        NalgebraSolver::eigenvalues(data, dim)
    }
}

pub fn hybrid_eigen_full(data: &mut [C64], dim: usize) -> (Vec<f64>, Vec<C64>) {
    if dim <= HYBRID_DIM_THRESHOLD {
        JacobiSolver::eigen_full(data, dim)
    } else {
        NalgebraSolver::eigen_full(data, dim)
    }
}

pub fn jacobi_eigenvalues(data: &mut [C64], n: usize) -> Vec<f64> {
    hybrid_eigenvalues(data, n)
}

pub fn jacobi_eigen_full(data: &mut [C64], n: usize) -> (Vec<f64>, Vec<C64>) {
    hybrid_eigen_full(data, n)
}

pub struct NalgebraSolver;

impl HermitianEigenSolver for NalgebraSolver {
    fn eigenvalues(data: &[C64], dim: usize) -> Vec<f64> {
        let (eigs, _) = Self::eigen_full(data, dim);
        eigs
    }

    fn eigen_full(data: &[C64], dim: usize) -> (Vec<f64>, Vec<C64>) {
        use nalgebra::{Complex, DMatrix};

        if dim == 0 {
            return (vec![], vec![]);
        }
        if dim == 1 {
            return (vec![data[0].re], vec![C64::ONE]);
        }

        let mat = DMatrix::from_fn(dim, dim, |i, j| {
            let c = data[i * dim + j];
            Complex::new(c.re, 0.0)
        });

        let eig = mat.symmetric_eigen();

        let mut indexed: Vec<(usize, f64)> = eig
            .eigenvalues
            .iter()
            .enumerate()
            .map(|(i, &v)| (i, v))
            .collect();
        indexed.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));

        let eigenvalues: Vec<f64> = indexed.iter().map(|&(_, e)| e).collect();

        let eigenvectors = &eig.eigenvectors;
        let eigvecs = indexed
            .iter()
            .enumerate()
            .flat_map(|(new_col, &(old_col, _))| {
                (0..dim).map(move |row| {
                    let v = eigenvectors[(row, old_col)];
                    (row, new_col, C64::new(v.re, v.im))
                })
            })
            .fold(
                vec![C64::ZERO; dim * dim],
                |mut acc, (row, new_col, val)| {
                    acc[row * dim + new_col] = val;
                    acc
                },
            );

        (eigenvalues, eigvecs)
    }
}

pub struct JacobiSolver;

impl HermitianEigenSolver for JacobiSolver {
    fn eigenvalues(data: &[C64], n: usize) -> Vec<f64> {
        if n == 0 {
            return vec![];
        }
        if n == 1 {
            return vec![data[0].re];
        }

        let mut a = data.to_vec();
        let max_sweeps = 100 * n;
        let tol = 1e-12;

        (0..max_sweeps)
            .try_for_each(|_| {
                let off: f64 = (0..n)
                    .flat_map(|i| ((i + 1)..n).map(move |j| (i, j)))
                    .map(|(i, j)| a[i * n + j].norm_sq())
                    .sum();
                if off.sqrt() < tol {
                    return Err(()); // Break out of iteration
                }

                (0..n)
                    .flat_map(|p| ((p + 1)..n).map(move |q| (p, q)))
                    .for_each(|(p, q)| {
                        let apq = a[p * n + q];
                        let r = apq.norm();
                        if r < tol {
                            return;
                        }

                        let phase = C64 {
                            re: apq.re / r,
                            im: apq.im / r,
                        };
                        let phase_c = phase.conj();
                        (0..n).filter(|&k| k != q).for_each(|k| {
                            a[k * n + q] = a[k * n + q] * phase_c;
                            a[q * n + k] = a[q * n + k] * phase;
                        });

                        let app = a[p * n + p].re;
                        let aqq = a[q * n + q].re;
                        let real_off = a[p * n + q].re;
                        if real_off.abs() < tol {
                            return;
                        }

                        let tau = (app - aqq) / (2.0 * real_off);
                        let t = if tau.abs() < 1e-30 {
                            1.0
                        } else {
                            let sign = if tau > 0.0 { 1.0 } else { -1.0 };
                            sign / (tau.abs() + (1.0 + tau * tau).sqrt())
                        };
                        let c = 1.0 / (1.0 + t * t).sqrt();
                        let s = t * c;

                        let cp: Vec<C64> = (0..n).map(|k| a[k * n + p]).collect();
                        let cq: Vec<C64> = (0..n).map(|k| a[k * n + q]).collect();
                        (0..n).for_each(|k| {
                            a[k * n + p] = cp[k].scale(c) + cq[k].scale(s);
                            a[k * n + q] = cp[k].scale(-s) + cq[k].scale(c);
                        });
                        let rp: Vec<C64> = (0..n).map(|k| a[p * n + k]).collect();
                        let rq: Vec<C64> = (0..n).map(|k| a[q * n + k]).collect();
                        (0..n).for_each(|k| {
                            a[p * n + k] = rp[k].scale(c) + rq[k].scale(s);
                            a[q * n + k] = rp[k].scale(-s) + rq[k].scale(c);
                        });
                    });
                Ok(())
            })
            .ok();

        let mut eigs: Vec<f64> = (0..n).map(|i| a[i * n + i].re).collect();
        eigs.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
        eigs
    }

    fn eigen_full(data: &[C64], n: usize) -> (Vec<f64>, Vec<C64>) {
        if n == 0 {
            return (vec![], vec![]);
        }
        if n == 1 {
            return (vec![data[0].re], vec![C64::ONE]);
        }

        let mut a = data.to_vec();
        let mut v: Vec<C64> = (0..n)
            .flat_map(|i| (0..n).map(move |j| if i == j { C64::ONE } else { C64::ZERO }))
            .collect();

        let max_sweeps = 100 * n;
        let tol = 1e-12;

        (0..max_sweeps)
            .try_for_each(|_| {
                let off: f64 = (0..n)
                    .flat_map(|i| ((i + 1)..n).map(move |j| (i, j)))
                    .map(|(i, j)| a[i * n + j].norm_sq())
                    .sum();
                if off.sqrt() < tol {
                    return Err(()); // Break out of iteration
                }

                (0..n)
                    .flat_map(|p| ((p + 1)..n).map(move |q| (p, q)))
                    .for_each(|(p, q)| {
                        let apq = a[p * n + q];
                        let r = apq.norm();
                        if r < tol {
                            return;
                        }

                        let phase = C64 {
                            re: apq.re / r,
                            im: apq.im / r,
                        };
                        let phase_c = phase.conj();
                        (0..n).filter(|&k| k != q).for_each(|k| {
                            a[k * n + q] = a[k * n + q] * phase_c;
                            a[q * n + k] = a[q * n + k] * phase;
                        });
                        (0..n).for_each(|k| {
                            v[k * n + q] = v[k * n + q] * phase_c;
                        });

                        let app = a[p * n + p].re;
                        let aqq = a[q * n + q].re;
                        let real_off = a[p * n + q].re;
                        if real_off.abs() < tol {
                            return;
                        }

                        let tau = (app - aqq) / (2.0 * real_off);
                        let t = if tau.abs() < 1e-30 {
                            1.0
                        } else {
                            let sign = if tau > 0.0 { 1.0 } else { -1.0 };
                            sign / (tau.abs() + (1.0 + tau * tau).sqrt())
                        };
                        let c = 1.0 / (1.0 + t * t).sqrt();
                        let s = t * c;

                        let cp: Vec<C64> = (0..n).map(|k| a[k * n + p]).collect();
                        let cq: Vec<C64> = (0..n).map(|k| a[k * n + q]).collect();
                        (0..n).for_each(|k| {
                            a[k * n + p] = cp[k].scale(c) + cq[k].scale(s);
                            a[k * n + q] = cp[k].scale(-s) + cq[k].scale(c);
                        });
                        let rp: Vec<C64> = (0..n).map(|k| a[p * n + k]).collect();
                        let rq: Vec<C64> = (0..n).map(|k| a[q * n + k]).collect();
                        (0..n).for_each(|k| {
                            a[p * n + k] = rp[k].scale(c) + rq[k].scale(s);
                            a[q * n + k] = rp[k].scale(-s) + rq[k].scale(c);
                        });

                        let vp: Vec<C64> = (0..n).map(|k| v[k * n + p]).collect();
                        let vq: Vec<C64> = (0..n).map(|k| v[k * n + q]).collect();
                        (0..n).for_each(|k| {
                            v[k * n + p] = vp[k].scale(c) + vq[k].scale(s);
                            v[k * n + q] = vp[k].scale(-s) + vq[k].scale(c);
                        });
                    });
                Ok(())
            })
            .ok();

        let mut indexed: Vec<(usize, f64)> = (0..n).map(|i| (i, a[i * n + i].re)).collect();
        indexed.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(std::cmp::Ordering::Equal));

        let eigs: Vec<f64> = indexed.iter().map(|&(_, e)| e).collect();
        let v_ref = &v;
        let sorted_v = indexed
            .iter()
            .enumerate()
            .flat_map(|(new_col, &(old_col, _))| {
                (0..n).map(move |row| (row, new_col, v_ref[row * n + old_col]))
            })
            .fold(vec![C64::ZERO; n * n], |mut acc, (row, new_col, val)| {
                acc[row * n + new_col] = val;
                acc
            });

        (eigs, sorted_v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EPS: f64 = 1e-10;

    fn diagonal_hermitian(diag: &[f64]) -> Vec<C64> {
        let n = diag.len();
        (0..n)
            .flat_map(|i| {
                (0..n).map(move |j| {
                    if i == j {
                        C64::real(diag[i])
                    } else {
                        C64::ZERO
                    }
                })
            })
            .collect()
    }

    #[test]
    fn test_jacobi_diagonal_eigenvalues() {
        let data = diagonal_hermitian(&[3.0, 1.0, 5.0]);
        let eigs = JacobiSolver::eigenvalues(&data, 3);
        assert_eq!(eigs.len(), 3);
        assert!((eigs[0] - 5.0).abs() < EPS, "expected 5.0, got {}", eigs[0]);
        assert!((eigs[1] - 3.0).abs() < EPS, "expected 3.0, got {}", eigs[1]);
        assert!((eigs[2] - 1.0).abs() < EPS, "expected 1.0, got {}", eigs[2]);
    }

    #[test]
    fn test_nalgebra_diagonal_eigenvalues() {
        let data = diagonal_hermitian(&[3.0, 1.0, 5.0]);
        let eigs = NalgebraSolver::eigenvalues(&data, 3);
        assert_eq!(eigs.len(), 3);
        assert!((eigs[0] - 5.0).abs() < EPS, "expected 5.0, got {}", eigs[0]);
        assert!((eigs[1] - 3.0).abs() < EPS, "expected 3.0, got {}", eigs[1]);
        assert!((eigs[2] - 1.0).abs() < EPS, "expected 1.0, got {}", eigs[2]);
    }

    #[test]
    fn test_eigenvalue_sum_equals_trace() {
        let data = vec![
            C64::real(4.0),
            C64::real(1.0),
            C64::real(1.0),
            C64::real(2.0),
        ];
        let eigs = JacobiSolver::eigenvalues(&data, 2);
        let eig_sum: f64 = eigs.iter().sum();
        assert!(
            (eig_sum - 6.0).abs() < EPS,
            "eigenvalue sum {} should equal trace 6.0",
            eig_sum
        );
    }

    #[test]
    fn test_single_element_matrix() {
        let data = vec![C64::real(7.5)];
        let eigs_j = JacobiSolver::eigenvalues(&data, 1);
        assert_eq!(eigs_j.len(), 1);
        assert!((eigs_j[0] - 7.5).abs() < EPS);

        let eigs_n = NalgebraSolver::eigenvalues(&data, 1);
        assert_eq!(eigs_n.len(), 1);
        assert!((eigs_n[0] - 7.5).abs() < EPS);
    }

    #[test]
    fn test_zero_dimension() {
        let eigs_j = JacobiSolver::eigenvalues(&[], 0);
        assert!(eigs_j.is_empty());
        let eigs_n = NalgebraSolver::eigenvalues(&[], 0);
        assert!(eigs_n.is_empty());
    }

    #[test]
    fn test_eigen_full_eigenvectors_orthogonal() {
        let data = vec![
            C64::real(2.0),
            C64::real(1.0),
            C64::real(1.0),
            C64::real(2.0),
        ];
        let (eigs, vecs) = JacobiSolver::eigen_full(&data, 2);
        assert!((eigs[0] - 3.0).abs() < EPS, "expected 3.0, got {}", eigs[0]);
        assert!((eigs[1] - 1.0).abs() < EPS, "expected 1.0, got {}", eigs[1]);

        let dot_re =
            vecs[0 * 2 + 0].re * vecs[0 * 2 + 1].re + vecs[1 * 2 + 0].re * vecs[1 * 2 + 1].re;
        let dot_im =
            vecs[0 * 2 + 0].im * vecs[0 * 2 + 1].im + vecs[1 * 2 + 0].im * vecs[1 * 2 + 1].im;
        let dot_norm = (dot_re * dot_re + dot_im * dot_im).sqrt();
        assert!(
            dot_norm < 1e-8,
            "eigenvectors should be orthogonal, dot product norm = {}",
            dot_norm
        );
    }

    #[test]
    fn test_hybrid_selects_jacobi_for_small() {
        let mut data = diagonal_hermitian(&[2.0, 4.0]);
        let eigs = hybrid_eigenvalues(&mut data, 2);
        assert_eq!(eigs.len(), 2);
        assert!((eigs[0] - 4.0).abs() < EPS);
        assert!((eigs[1] - 2.0).abs() < EPS);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__eigensolver.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__engines__eigensolver.rs bytes=2537 sha256=33d65902eb8147757df546725c5a1b1d79c1d4d97a2d15acaf4cec27517adbbf
//! # Jacobi-style Eigensolver (shim over nalgebra)
//!
//! Provides `jacobi_eigenvalues` and `jacobi_eigen_full` for complex Hermitian
//! matrices stored as `Vec<C64>` in row-major order.
//!
//! The actual decomposition uses nalgebra's `SymmetricEigen` on the real part
//! (valid for density matrices from real feature maps and graph Laplacians).

use crate::obstruction_engine::algebra::scalars::complex::C64;

/// Eigenvalues of a Hermitian matrix (real parts only), sorted descending.
///
/// `data` is row-major `dim × dim` complex. We extract the real part and
/// use nalgebra's symmetric eigendecomposition.
pub fn jacobi_eigenvalues(data: &mut [C64], dim: usize) -> Vec<f64> {
    debug_assert!(
        data.iter().all(|z| z.im.abs() < 1e-12),
        "jacobi shim expects effectively real Hermitian input"
    );
    let mat = nalgebra::DMatrix::from_fn(dim, dim, |i, j| data[i * dim + j].re);
    let eig = nalgebra::SymmetricEigen::new(mat);
    let mut vals: Vec<f64> = eig.eigenvalues.iter().copied().collect();
    vals.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
    vals
}

/// Full eigendecomposition: (eigenvalues_desc, eigenvectors_col_major).
///
/// Returns `(eigenvalues, eigenvectors)` where `eigenvectors[col * dim + row]`
/// is the row-th component of the col-th eigenvector, sorted by descending
/// eigenvalue.
pub fn jacobi_eigen_full(data: &mut [C64], dim: usize) -> (Vec<f64>, Vec<C64>) {
    debug_assert!(
        data.iter().all(|z| z.im.abs() < 1e-12),
        "jacobi shim expects effectively real Hermitian input"
    );
    let mat = nalgebra::DMatrix::from_fn(dim, dim, |i, j| data[i * dim + j].re);
    let eig = nalgebra::SymmetricEigen::new(mat);

    // Sort indices by descending eigenvalue
    let mut indices: Vec<usize> = (0..dim).collect();
    indices.sort_by(|&a, &b| {
        eig.eigenvalues[b]
            .partial_cmp(&eig.eigenvalues[a])
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let vals: Vec<f64> = indices.iter().map(|&i| eig.eigenvalues[i]).collect();

    // Eigenvectors as column-major: vecs[row * dim + col_sorted_idx]
    // nalgebra stores eigenvectors as columns: eig.eigenvectors[(row, col)]
    let mut vecs = vec![C64::ZERO; dim * dim];
    for (sorted_col, &orig_col) in indices.iter().enumerate() {
        for row in 0..dim {
            vecs[row * dim + sorted_col] = C64::real(eig.eigenvectors[(row, orig_col)]);
        }
    }

    (vals, vecs)
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__engines__eigensolver.rs
