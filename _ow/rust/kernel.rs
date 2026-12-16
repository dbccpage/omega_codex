// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__kernel.rs bytes=12682 sha256=3e4e10a9979c9d6a86da0bc9b19b8ec94ad640a6472ad6be3987851ecf3d13f0
//! Kernel–density matrix correspondence.
//!
//! The SBE encoder ρ = F†F / Tr(F†F) is exactly a **normalized kernel
//! Gram operator**. This module makes that structure explicit:
//!
//! ```text
//! Data x₁...xₙ
//!     ↓  φ(xᵢ)
//! Feature vectors in H
//!     ↓  |φ⟩⟨φ|
//! Kernel Gram operator K
//!     ↓  K / Tr(K)
//! Density matrix ρ
//! ```
//!
//! # The kernel trick
//!
//! Given a feature matrix F ∈ ℝ^{n×d} (n samples, d features):
//!
//! - **Primal** (current): diagonalize Fᵀ·F (d×d).  Cost: O(d³)
//! - **Dual**  (kernel trick): diagonalize F·Fᵀ (n×n).  Cost: O(n³)
//!
//! When n << d, the dual form is dramatically faster.
//!
//! # Nyström approximation
//!
//! For very large matrices, approximate the spectrum using a random
//! subset of m columns:  O(m²d) instead of O(d³).

use super::complex::C64;
use super::density_matrix::DensityMatrix;
use super::eigensolver::hybrid_eigen_full;

// ============================================================================
// Feature Map trait
// ============================================================================

/// A feature map φ: DataSpace → H that lifts data into Hilbert space.
///
/// ```text
/// ρ = (1/N) Σᵢ |φ(xᵢ)⟩⟨φ(xᵢ)|
/// ```
///
/// Implementations define how specific data types are mapped to
/// vectors in H. The kernel structure emerges from the map itself.
pub trait FeatureMap {
    /// The input data type.
    type Input;

    /// Dimension of the target Hilbert space.
    fn dim(&self) -> usize;

    /// Map a single datum to a feature vector in H.
    /// Returns a vector of length `dim()`.
    fn embed(&self, input: &Self::Input) -> Vec<f64>;

    /// Build density matrix from a collection of data points.
    ///
    /// Uses the kernel trick when n_samples < dim (dual form).
    fn density_matrix(&self, inputs: &[Self::Input]) -> DensityMatrix {
        let d = self.dim();
        let n = inputs.len();

        if n == 0 {
            return DensityMatrix::maximally_mixed(d.max(1));
        }

        // Build feature matrix F ∈ ℝ^{n×d} (row-major)
        let mut f_matrix: Vec<f64> = Vec::with_capacity(n * d);
        {
            let mut __iter = (inputs).into_iter();
            loop {
                match __iter.next() {
                    Some(input) => {
                        let mut v = self.embed(input);
                        // Normalize to unit vector
                        let norm2: f64 = v.iter().map(|x| x * x).sum();
                        if norm2 > 1e-30 {
                            let inv_norm = 1.0 / norm2.sqrt();
                            {
                                let mut __iter = (&mut v).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(x) => {
                                            *x *= inv_norm;
                                        }
                                        None => break,
                                    }
                                }
                            }
                        }
                        f_matrix.extend_from_slice(&v);
                    }
                    None => break,
                }
            }
        }

        if n < d {
            // Kernel trick: build n×n Gram matrix, recover d×d eigenstructure
            density_from_dual(&f_matrix, n, d)
        } else {
            // Primal: build d×d density matrix directly
            density_from_primal(&f_matrix, n, d)
        }
    }
}

// ============================================================================
// Primal construction: Fᵀ·F (d×d)
// ============================================================================

/// Build rho = F^T*F / Tr(F^T*F) + regularization.
///
/// Standard path when n >= d. Cost: O(n*d^2 + d^3).
fn density_from_primal(f: &[f64], n: usize, d: usize) -> DensityMatrix {
    let inv_n = 1.0 / n as f64;

    // rho_{ij} = (1/N) Sigma_k F_{ki} * F_{kj}
    let mut data: Vec<C64> = (0..d)
        .flat_map(|i| (0..d).map(move |j| (i, j)))
        .map(|(i, j)| {
            let sum: f64 = (0..n).map(|k| f[k * d + i] * f[k * d + j] * inv_n).sum();
            C64::real(sum)
        })
        .collect();

    // Regularization
    (0..d).for_each(|i| {
        data[i * d + i] = C64::real(data[i * d + i].re + 1e-8);
    });

    // Normalize trace
    let tr: f64 = (0..d).map(|i| data[i * d + i].re).sum();
    data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));

    DensityMatrix { dim: d, data }
}

// ============================================================================
// Dual construction: F·Fᵀ (n×n) — the kernel trick
// ============================================================================

/// Build rho from the dual (kernel) form when n < d.
///
/// Instead of diagonalizing the d x d matrix F^T*F,
/// diagonalize the n x n Gram matrix G = F*F^T.
///
/// Key identity: if G*u_k = lambda_k*u_k, then
///   v_k = F^T*u_k / sqrt(lambda_k)
/// are orthonormal eigenvectors of F^T*F with the same eigenvalues.
///
/// Cost: O(n^2*d + n^3) instead of O(n*d^2 + d^3).
/// When n << d, this is dramatically faster.
fn density_from_dual(f: &[f64], n: usize, d: usize) -> DensityMatrix {
    // Build n x n Gram matrix G = F*F^T
    let mut g: Vec<C64> = (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .map(|(i, j)| {
            let dot: f64 = (0..d).map(|k| f[i * d + k] * f[j * d + k]).sum();
            C64::real(dot)
        })
        .collect();

    // Eigendecompose G (n x n) -- much smaller than d x d
    let (eigs, u_vecs) = hybrid_eigen_full(&mut g, n);

    // Recover d-dimensional eigenvectors: v_k = F^T*u_k / sqrt(lambda_k)
    // Then rho = (1/N) Sigma_k lambda_k |v_k><v_k| + regularization
    let inv_n = 1.0 / n as f64;
    let mut data = vec![C64::ZERO; d * d];

    (0..n).filter(|&k| eigs[k].max(0.0) >= 1e-15).for_each(|k| {
        let lam = eigs[k].max(0.0);

        // v_k = F^T * u_k / sqrt(lambda_k)  (d-dimensional)
        let inv_sqrt_lam = 1.0 / lam.sqrt();
        let v: Vec<f64> = (0..d)
            .map(|j| {
                let sum: f64 = (0..n).map(|i| f[i * d + j] * u_vecs[i * n + k].re).sum();
                sum * inv_sqrt_lam
            })
            .collect();

        // Accumulate lambda_k/N * |v_k><v_k|
        let weight = lam * inv_n;
        (0..d)
            .flat_map(|i| (0..d).map(move |j| (i, j)))
            .for_each(|(i, j)| {
                data[i * d + j] += C64::real(weight * v[i] * v[j]);
            });
    });

    // Regularization
    (0..d).for_each(|i| {
        data[i * d + i] = C64::real(data[i * d + i].re + 1e-8);
    });

    // Normalize trace
    let tr: f64 = (0..d).map(|i| data[i * d + i].re).sum();
    if tr > 1e-30 {
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix { dim: d, data }
}

// ============================================================================
// Nyström approximation
// ============================================================================

/// Approximate a density matrix using Nyström random column sampling.
///
/// Instead of computing the full d×d matrix, sample m columns
/// and approximate the spectrum. Cost: O(m²d + m³) vs O(d³).
///
/// # Arguments
/// - `f_matrix`: feature matrix, row-major, n×d
/// - `n`: number of samples
/// - `d`: feature dimension
/// - `m`: number of columns to sample (m ≤ d)
///
/// For m ≈ √d to d/2, gives good spectral approximation.
pub fn nystrom_density_matrix(f_matrix: &[f64], n: usize, d: usize, m: usize) -> DensityMatrix {
    let m = m.min(d).max(1);

    if m >= d {
        // Full computation, no approximation needed
        return density_from_primal(f_matrix, n, d);
    }

    // Select m columns deterministically (evenly spaced for reproducibility)
    let step = d as f64 / m as f64;
    let cols: Vec<usize> = (0..m)
        .map(|i| ((i as f64 * step) as usize).min(d - 1))
        .collect();

    // Build n×m submatrix F_sub
    let f_sub: Vec<f64> = (0..n)
        .flat_map(|row| cols.iter().map(move |&col| f_matrix[row * d + col]))
        .collect();

    // Build m x m sub-Gram matrix C = F_sub^T * F_sub
    let inv_n = 1.0 / n as f64;
    let mut c: Vec<C64> = (0..m)
        .flat_map(|i| (0..m).map(move |j| (i, j)))
        .map(|(i, j)| {
            let dot: f64 = (0..n).map(|k| f_sub[k * m + i] * f_sub[k * m + j]).sum();
            C64::real(dot * inv_n)
        })
        .collect();

    // Eigendecompose C (m x m)
    let (eigs_c, vecs_c) = hybrid_eigen_full(&mut c, m);

    // Cross-kernel: d x m matrix W = F^T * F_sub (primal features vs sampled features)
    let w: Vec<f64> = (0..d)
        .flat_map(|i| (0..m).map(move |j| (i, j)))
        .map(|(i, j)| {
            let dot: f64 = (0..n).map(|k| f_matrix[k * d + i] * f_sub[k * m + j]).sum();
            dot * inv_n
        })
        .collect();

    // Nystrom approximation: rho approx W * C^{-1} * W^T
    // Using eigendecomposition: C^{-1} = V * Lambda^{-1} * V^T
    // So rho approx (W * V * Lambda^{-1/2}) * (W * V * Lambda^{-1/2})^T
    //
    // Let Z = W * V * Lambda^{-1/2}  (d x m)
    let z: Vec<f64> = (0..d)
        .flat_map(|i| (0..m).map(move |k| (i, k)))
        .map(|(i, k)| {
            let lam = eigs_c[k].max(1e-15);
            let inv_sqrt_lam = 1.0 / lam.sqrt();
            let sum: f64 = (0..m).map(|j| w[i * m + j] * vecs_c[j * m + k].re).sum();
            sum * inv_sqrt_lam
        })
        .collect();

    // rho approx Z * Z^T (d x d from d x m outer product)
    let mut data: Vec<C64> = (0..d)
        .flat_map(|i| (0..d).map(move |j| (i, j)))
        .map(|(i, j)| {
            let sum: f64 = (0..m).map(|k| z[i * m + k] * z[j * m + k]).sum();
            C64::real(sum)
        })
        .collect();

    // Regularization + normalize
    (0..d).for_each(|i| {
        data[i * d + i] = C64::real(data[i * d + i].re + 1e-8);
    });
    let tr: f64 = (0..d).map(|i| data[i * d + i].re).sum();
    if tr > 1e-30 {
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix { dim: d, data }
}

// ============================================================================
// Concrete feature maps
// ============================================================================

/// Bigram feature map: text → frequency vectors in ℝ^d.
///
/// Each character pair (bigram) becomes a sample. The feature vector
/// for bigram (a,b) is the one-hot encoding of the context character.
/// The kernel ρ = Fᵀ·F captures context similarity.
pub struct BigramFeatureMap {
    pub dim: usize,
    pub binner: Box<dyn Fn(char) -> usize>,
}

impl BigramFeatureMap {
    pub fn new(dim: usize) -> Self {
        let binner = super::encoders::make_char_binner(dim);
        BigramFeatureMap { dim, binner }
    }

    /// Build the full feature matrix from text (for kernel trick).
    ///
    /// Returns (F, n) where F is a flat n×d matrix of bigram rows.
    pub fn feature_matrix(&self, text: &str) -> (Vec<f64>, usize) {
        let chars: Vec<usize> = text.chars().map(|c| (self.binner)(c)).collect();
        if chars.len() < 2 {
            return (vec![], 0);
        }

        let n = chars.len() - 1;
        let d = self.dim;
        let f = chars
            .windows(2)
            .enumerate()
            .fold(vec![0.0f64; n * d], |mut acc, (idx, w)| {
                // Row = source character, column = target character
                // This produces one row per bigram observation
                acc[idx * d + w[1]] = 1.0;
                // Weight by source context
                acc[idx * d + w[0]] += 0.5;
                acc
            });

        (f, n)
    }

    /// Build density matrix using automatic kernel trick selection.
    pub fn density_matrix_from_text(&self, text: &str) -> DensityMatrix {
        let (f, n) = self.feature_matrix(text);
        if n == 0 {
            return DensityMatrix::maximally_mixed(self.dim);
        }

        if n < self.dim {
            density_from_dual(&f, n, self.dim)
        } else {
            density_from_primal(&f, n, self.dim)
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__sbe__kernel.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__kernel.rs bytes=7094 sha256=5f4166364b2db3c0ff8c4bdee2e6ff71f8c16a1ba6c63c98f4eb6278fa018269

use super::complex::C64;
use super::density_matrix::DensityMatrix;
use super::eigensolver::hybrid_eigen_full;

pub trait FeatureMap {
    type Input;

    fn dim(&self) -> usize;

    fn embed(&self, input: &Self::Input) -> Vec<f64>;

    fn density_matrix(&self, inputs: &[Self::Input]) -> DensityMatrix {
        let d = self.dim();
        let n = inputs.len();

        if n == 0 {
            return DensityMatrix::maximally_mixed(d.max(1));
        }

        let mut f_matrix: Vec<f64> = Vec::with_capacity(n * d);
        {
            let mut __iter = (inputs).into_iter();
            loop {
                match __iter.next() {
                    Some(input) => {
                        let mut v = self.embed(input);
                        let norm2: f64 = v.iter().map(|x| x * x).sum();
                        if norm2 > 1e-30 {
                            let inv_norm = 1.0 / norm2.sqrt();
                            {
                                let mut __iter = (&mut v).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(x) => {
                                            *x *= inv_norm;
                                        }
                                        None => break,
                                    }
                                }
                            }
                        }
                        f_matrix.extend_from_slice(&v);
                    }
                    None => break,
                }
            }
        }

        if n < d {
            density_from_dual(&f_matrix, n, d)
        } else {
            density_from_primal(&f_matrix, n, d)
        }
    }
}

fn density_from_primal(f: &[f64], n: usize, d: usize) -> DensityMatrix {
    let inv_n = 1.0 / n as f64;

    let mut data: Vec<C64> = (0..d)
        .flat_map(|i| (0..d).map(move |j| (i, j)))
        .map(|(i, j)| {
            let sum: f64 = (0..n).map(|k| f[k * d + i] * f[k * d + j] * inv_n).sum();
            C64::real(sum)
        })
        .collect();

    (0..d).for_each(|i| {
        data[i * d + i] = C64::real(data[i * d + i].re + 1e-8);
    });

    let tr: f64 = (0..d).map(|i| data[i * d + i].re).sum();
    data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));

    DensityMatrix { dim: d, data }
}

fn density_from_dual(f: &[f64], n: usize, d: usize) -> DensityMatrix {
    let mut g: Vec<C64> = (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .map(|(i, j)| {
            let dot: f64 = (0..d).map(|k| f[i * d + k] * f[j * d + k]).sum();
            C64::real(dot)
        })
        .collect();

    let (eigs, u_vecs) = hybrid_eigen_full(&mut g, n);

    let inv_n = 1.0 / n as f64;
    let mut data = vec![C64::ZERO; d * d];

    (0..n).filter(|&k| eigs[k].max(0.0) >= 1e-15).for_each(|k| {
        let lam = eigs[k].max(0.0);

        let inv_sqrt_lam = 1.0 / lam.sqrt();
        let v: Vec<f64> = (0..d)
            .map(|j| {
                let sum: f64 = (0..n).map(|i| f[i * d + j] * u_vecs[i * n + k].re).sum();
                sum * inv_sqrt_lam
            })
            .collect();

        let weight = lam * inv_n;
        (0..d)
            .flat_map(|i| (0..d).map(move |j| (i, j)))
            .for_each(|(i, j)| {
                data[i * d + j] += C64::real(weight * v[i] * v[j]);
            });
    });

    (0..d).for_each(|i| {
        data[i * d + i] = C64::real(data[i * d + i].re + 1e-8);
    });

    let tr: f64 = (0..d).map(|i| data[i * d + i].re).sum();
    if tr > 1e-30 {
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix { dim: d, data }
}

pub fn nystrom_density_matrix(f_matrix: &[f64], n: usize, d: usize, m: usize) -> DensityMatrix {
    let m = m.min(d).max(1);

    if m >= d {
        return density_from_primal(f_matrix, n, d);
    }

    let step = d as f64 / m as f64;
    let cols: Vec<usize> = (0..m)
        .map(|i| ((i as f64 * step) as usize).min(d - 1))
        .collect();

    let f_sub: Vec<f64> = (0..n)
        .flat_map(|row| cols.iter().map(move |&col| f_matrix[row * d + col]))
        .collect();

    let inv_n = 1.0 / n as f64;
    let mut c: Vec<C64> = (0..m)
        .flat_map(|i| (0..m).map(move |j| (i, j)))
        .map(|(i, j)| {
            let dot: f64 = (0..n).map(|k| f_sub[k * m + i] * f_sub[k * m + j]).sum();
            C64::real(dot * inv_n)
        })
        .collect();

    let (eigs_c, vecs_c) = hybrid_eigen_full(&mut c, m);

    let w: Vec<f64> = (0..d)
        .flat_map(|i| (0..m).map(move |j| (i, j)))
        .map(|(i, j)| {
            let dot: f64 = (0..n).map(|k| f_matrix[k * d + i] * f_sub[k * m + j]).sum();
            dot * inv_n
        })
        .collect();

    let z: Vec<f64> = (0..d)
        .flat_map(|i| (0..m).map(move |k| (i, k)))
        .map(|(i, k)| {
            let lam = eigs_c[k].max(1e-15);
            let inv_sqrt_lam = 1.0 / lam.sqrt();
            let sum: f64 = (0..m).map(|j| w[i * m + j] * vecs_c[j * m + k].re).sum();
            sum * inv_sqrt_lam
        })
        .collect();

    let mut data: Vec<C64> = (0..d)
        .flat_map(|i| (0..d).map(move |j| (i, j)))
        .map(|(i, j)| {
            let sum: f64 = (0..m).map(|k| z[i * m + k] * z[j * m + k]).sum();
            C64::real(sum)
        })
        .collect();

    (0..d).for_each(|i| {
        data[i * d + i] = C64::real(data[i * d + i].re + 1e-8);
    });
    let tr: f64 = (0..d).map(|i| data[i * d + i].re).sum();
    if tr > 1e-30 {
        data.iter_mut().for_each(|x| *x = x.scale(1.0 / tr));
    }

    DensityMatrix { dim: d, data }
}

pub struct BigramFeatureMap {
    pub dim: usize,
    pub binner: Box<dyn Fn(char) -> usize>,
}

impl BigramFeatureMap {
    pub fn new(dim: usize) -> Self {
        let binner = super::encoders::make_char_binner(dim);
        BigramFeatureMap { dim, binner }
    }

    pub fn feature_matrix(&self, text: &str) -> (Vec<f64>, usize) {
        let chars: Vec<usize> = text.chars().map(|c| (self.binner)(c)).collect();
        if chars.len() < 2 {
            return (vec![], 0);
        }

        let n = chars.len() - 1;
        let d = self.dim;
        let f = chars
            .windows(2)
            .enumerate()
            .fold(vec![0.0f64; n * d], |mut acc, (idx, w)| {
                acc[idx * d + w[1]] = 1.0;
                acc[idx * d + w[0]] += 0.5;
                acc
            });

        (f, n)
    }

    pub fn density_matrix_from_text(&self, text: &str) -> DensityMatrix {
        let (f, n) = self.feature_matrix(text);
        if n == 0 {
            return DensityMatrix::maximally_mixed(self.dim);
        }

        if n < self.dim {
            density_from_dual(&f, n, self.dim)
        } else {
            density_from_primal(&f, n, self.dim)
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__kernel.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__sbe__kernel.rs bytes=335 sha256=abc5bf8acc94f34409bcfd9ccf5afb870d67f8dafc18ce57074d0b107d905b97
pub struct BigramFeatureMap {
    pub dim: usize,
    pub binner: Box<dyn Fn(char) -> usize + Send + Sync>,
}

impl BigramFeatureMap {
    pub fn default() -> Self {
        Self {
            dim: 28,
            binner: Box::new(crate::obstruction_engine::algebra::sbe::encoders::default_char_binner),
        }
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__sbe__kernel.rs
