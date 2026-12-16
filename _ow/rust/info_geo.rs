// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l050__info_geo.rs bytes=11850 sha256=5608710b043fa90ee53d06f6f949f87fc4afc6e8740ed2a02dbe67488e32478a
//! --- yaml
//! title: info_geo
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Information Geometry
//! substrate: Rust
//! ---
//! # L050 — Information Geometry
//!
//! Statistical manifolds: Fisher metric, exponential family, natural gradient.
//! The geometry of the space of probability distributions.
//!
//! **Key insight:** The Fisher information matrix G_ij is the Riemannian metric
//! on the statistical manifold. The natural gradient is the Riemannian gradient.
//!
//! Tower bridges:
//!   down → l018 (probability), l022 (Riemannian metric)
//!   up   → l097/sbe/metrics.rs (quantum Fisher = quantum version of classical Fisher)
//!   up   → l014 (optimization uses natural gradient)

use crate::ascent::lambdas::l013::dense_matrix;

/// Fisher information matrix: F_{ij} = E[(∂ log p/∂θᵢ)(∂ log p/∂θⱼ)].
/// For a discrete distribution parameterized by θ.
pub fn fisher_information(
    probs_fn: impl Fn(&[f64]) -> Vec<f64>,
    theta: &[f64],
    h: f64,
) -> Vec<Vec<f64>> {
    let n = theta.len();
    let p0 = probs_fn(theta);
    let mut f = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..n {
            let mut ti = theta.to_vec();
            ti[i] += h;
            let mut tj = theta.to_vec();
            tj[j] += h;
            let pi = probs_fn(&ti);
            let pj = probs_fn(&tj);
            // F_{ij} ≈ Σ_k (∂ log p_k/∂θᵢ)(∂ log p_k/∂θⱼ) p_k
            f[i][j] = p0
                .iter()
                .enumerate()
                .map(|(k, &pk)| {
                    if pk < 1e-15 {
                        return 0.0;
                    }
                    let di = (pi[k] - p0[k]) / (h * pk);
                    let dj = (pj[k] - p0[k]) / (h * pk);
                    di * dj * pk
                })
                .sum();
        }
    }
    f
}

/// KL divergence D_KL(p‖q) = Σ pᵢ log(pᵢ/qᵢ) — the information-geometric distance.
pub fn kl_div(p: &[f64], q: &[f64]) -> f64 {
    p.iter()
        .zip(q)
        .map(|(&pi, &qi)| {
            if pi < 1e-15 {
                0.0
            } else if qi < 1e-15 {
                f64::INFINITY
            } else {
                pi * (pi / qi).ln()
            }
        })
        .sum()
}

/// Natural gradient: θ̃ = F⁻¹ ∇_{θ}L (steepest descent in Fisher metric).
/// Returns F⁻¹ g for diagonal Fisher (approximate).
pub fn natural_gradient_diag(fisher_diag: &[f64], grad: &[f64], eps: f64) -> Vec<f64> {
    fisher_diag
        .iter()
        .zip(grad)
        .map(|(&f, &g)| g / (f + eps))
        .collect()
}

// =============================================================================
// ANALYTIC FISHER INFORMATION FOR CONTINUOUS DISTRIBUTIONS
// =============================================================================

/// Fisher information matrix for the univariate Gaussian family.
///
/// For p(x; mu, sigma) = (1/sqrt(2*pi*sigma^2)) * exp(-(x-mu)^2/(2*sigma^2)),
/// the Fisher matrix is:
///
/// G = [[1/sigma^2, 0], [0, 2/sigma^2]]
///
/// This is the exact analytic result (no numerical approximation).
///
/// # Arguments
/// * `sigma` - Standard deviation (must be > 0)
///
/// # Returns
/// 2x2 Fisher information matrix as [[G_mu_mu, G_mu_sigma], [G_sigma_mu, G_sigma_sigma]]
///
/// # Mathematical derivation
/// Let theta = (mu, sigma). The score functions are:
///   s_mu    = d/d_mu log p    = (x - mu) / sigma^2
///   s_sigma = d/d_sigma log p = -1/sigma + (x - mu)^2 / sigma^3
///
/// Fisher matrix components (expectations under p):
///   G_mu_mu     = E[s_mu^2]       = E[(x-mu)^2]/sigma^4 = sigma^2/sigma^4 = 1/sigma^2
///   G_mu_sigma  = E[s_mu*s_sigma] = 0 (odd moments vanish)
///   G_sigma_sigma = E[s_sigma^2]  = 2/sigma^2
pub fn fisher_gaussian(sigma: f64) -> [[f64; 2]; 2] {
    let inv_sigma_sq = 1.0 / (sigma * sigma);
    [[inv_sigma_sq, 0.0], [0.0, 2.0 * inv_sigma_sq]]
}

/// Inverse of the Fisher information matrix for the Gaussian family.
///
/// G^{-1} = [[sigma^2, 0], [0, sigma^2/2]]
///
/// # Geometric significance
/// Near sigma -> 0:
///   - G_sigma_sigma = 2/sigma^2 -> infinity (high information = distributions are distinguishable)
///   - G^{-1}_sigma_sigma = sigma^2/2 -> 0 (natural gradient shrinks steps)
///
/// This prevents overshooting when sigma is small, providing geometric regularization.
pub fn fisher_gaussian_inv(sigma: f64) -> [[f64; 2]; 2] {
    let sigma_sq = sigma * sigma;
    [[sigma_sq, 0.0], [0.0, sigma_sq / 2.0]]
}

// =============================================================================
// NATURAL GRADIENT COMPUTATION (FULL MATRIX)
// =============================================================================

/// Compute 2x2 matrix inverse for symmetric positive-definite Fisher matrix.
/// Uses the explicit formula for 2x2: A^{-1} = (1/det) * [[d, -b], [-c, a]].
fn invert_2x2(m: [[f64; 2]; 2]) -> Option<[[f64; 2]; 2]> {
    let det = m[0][0] * m[1][1] - m[0][1] * m[1][0];
    if det.abs() < 1e-15 {
        return None; // Singular matrix
    }
    let inv_det = 1.0 / det;
    Some([
        [m[1][1] * inv_det, -m[0][1] * inv_det],
        [-m[1][0] * inv_det, m[0][0] * inv_det],
    ])
}

/// Matrix-vector multiplication for 2x2.
fn mat_vec_2(m: [[f64; 2]; 2], v: [f64; 2]) -> [f64; 2] {
    [
        m[0][0] * v[0] + m[0][1] * v[1],
        m[1][0] * v[0] + m[1][1] * v[1],
    ]
}

/// Natural gradient for the Gaussian family: G^{-1} * grad.
///
/// Given a loss function L(mu, sigma), the Euclidean gradient is:
///   grad = [dL/d_mu, dL/d_sigma]
///
/// The natural gradient is:
///   grad_natural = G^{-1} * grad = [sigma^2 * dL/d_mu, (sigma^2/2) * dL/d_sigma]
///
/// # Arguments
/// * `sigma` - Current standard deviation
/// * `grad` - Euclidean gradient [dL/d_mu, dL/d_sigma]
///
/// # Returns
/// Natural gradient [sigma^2 * dL/d_mu, (sigma^2/2) * dL/d_sigma]
pub fn natural_gradient_gaussian(sigma: f64, grad: [f64; 2]) -> [f64; 2] {
    let g_inv = fisher_gaussian_inv(sigma);
    mat_vec_2(g_inv, grad)
}

/// General natural gradient with full Fisher matrix inverse.
///
/// Computes G^{-1} * grad for an arbitrary 2x2 Fisher matrix.
/// Use this for non-Gaussian families where the Fisher matrix is computed numerically.
///
/// # Arguments
/// * `fisher` - 2x2 Fisher information matrix
/// * `grad` - 2D Euclidean gradient
///
/// # Returns
/// Some(natural_gradient) if Fisher is invertible, None if singular.
pub fn natural_gradient_full(fisher: [[f64; 2]; 2], grad: [f64; 2]) -> Option<[f64; 2]> {
    invert_2x2(fisher).map(|g_inv| mat_vec_2(g_inv, grad))
}

/// General natural gradient with n-dimensional Fisher matrix inverse.
///
/// Computes G^{-1} * grad for an n×n Fisher matrix.
///
/// Solves the linear system `Fisher · x = grad` via the RREF produced
/// by `l013::dense_matrix::gaussian_elimination`, eliminating the H¹
/// tear from previously duplicated Gaussian pivoting code.
///
/// # Arguments
/// * `fisher` - n×n Fisher information matrix (must be symmetric positive-definite)
/// * `grad` - n-dimensional Euclidean gradient
///
/// # Returns
/// Some(natural_gradient) if Fisher is invertible, None if singular.
pub fn natural_gradient_full_nd(fisher: &Vec<Vec<f64>>, grad: &[f64]) -> Option<Vec<f64>> {
    let n = grad.len();
    if fisher.len() != n || fisher.iter().any(|row| row.len() != n) {
        return None;
    }

    // Build augmented matrix [Fisher | grad] and solve via RREF
    let mut aug: Vec<Vec<f64>> = fisher
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut r = row.clone();
            r.push(grad[i]);
            r
        })
        .collect();

    let (rref, rank) = dense_matrix::gaussian_elimination(&aug, 1e-15);
    if rank < n {
        return None; // Singular — Fisher not invertible
    }

    // Back-substitute from the RREF augmented system: solution is in column n
    let mut x = vec![0.0; n];
    for i in (0..n).rev() {
        let mut sum = rref[i][n];
        for j in (i + 1)..n {
            sum -= rref[i][j] * x[j];
        }
        if rref[i][i].abs() < 1e-15 {
            return None;
        }
        x[i] = sum / rref[i][i];
    }

    Some(x)
}

// =============================================================================
// TESTS
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_kl_zero_for_same() {
        let p = vec![0.5, 0.3, 0.2];
        assert!(kl_div(&p, &p) < 1e-10);
    }

    #[test]
    fn test_fisher_gaussian_at_sigma_1() {
        // At sigma = 1: G = [[1, 0], [0, 2]]
        let g = fisher_gaussian(1.0);
        assert!((g[0][0] - 1.0).abs() < 1e-10);
        assert!(g[0][1].abs() < 1e-10);
        assert!(g[1][0].abs() < 1e-10);
        assert!((g[1][1] - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_fisher_gaussian_at_sigma_2() {
        // At sigma = 2: G = [[1/4, 0], [0, 1/2]]
        let g = fisher_gaussian(2.0);
        assert!((g[0][0] - 0.25).abs() < 1e-10);
        assert!((g[1][1] - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_fisher_gaussian_inv() {
        // At sigma = 1: G^{-1} = [[1, 0], [0, 0.5]]
        let g_inv = fisher_gaussian_inv(1.0);
        assert!((g_inv[0][0] - 1.0).abs() < 1e-10);
        assert!((g_inv[1][1] - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_fisher_symmetry_and_positive_definiteness() {
        // Fisher matrix must be symmetric and positive definite
        for sigma in [0.1, 0.5, 1.0, 2.0, 10.0] {
            let g = fisher_gaussian(sigma);
            // Symmetry
            assert!((g[0][1] - g[1][0]).abs() < 1e-15);
            // Positive definiteness: eigenvalues > 0 (for diagonal, just check diagonal)
            assert!(g[0][0] > 0.0);
            assert!(g[1][1] > 0.0);
        }
    }

    #[test]
    fn test_natural_gradient_shrinks_near_zero_sigma() {
        // At small sigma, natural gradient in sigma direction shrinks
        let grad = [1.0, 1.0]; // Unit Euclidean gradient

        let nat_grad_small = natural_gradient_gaussian(0.01, grad);
        let nat_grad_large = natural_gradient_gaussian(1.0, grad);

        // Natural gradient in sigma direction at sigma=0.01 should be much smaller
        assert!(nat_grad_small[1].abs() < nat_grad_large[1].abs() / 100.0);
    }

    #[test]
    fn test_natural_gradient_full_consistency() {
        // natural_gradient_full should give same result as natural_gradient_gaussian
        let sigma = 1.5;
        let grad = [0.3, -0.7];

        let fisher = fisher_gaussian(sigma);
        let nat_full = natural_gradient_full(fisher, grad).unwrap();
        let nat_gauss = natural_gradient_gaussian(sigma, grad);

        assert!((nat_full[0] - nat_gauss[0]).abs() < 1e-10);
        assert!((nat_full[1] - nat_gauss[1]).abs() < 1e-10);
    }

    #[test]
    fn test_natural_gradient_full_nd() {
        // Test n-dimensional natural gradient with a diagonal Fisher matrix
        let fisher = vec![
            vec![2.0, 0.0, 0.0],
            vec![0.0, 4.0, 0.0],
            vec![0.0, 0.0, 1.0],
        ];
        let grad = vec![1.0, 2.0, 3.0];

        let nat_grad = natural_gradient_full_nd(&fisher, &grad).unwrap();

        // For diagonal: natural_grad = [1/2, 2/4, 3/1] = [0.5, 0.5, 3.0]
        assert!((nat_grad[0] - 0.5).abs() < 1e-10);
        assert!((nat_grad[1] - 0.5).abs() < 1e-10);
        assert!((nat_grad[2] - 3.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l050__info_geo.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__info_geo.rs bytes=6037 sha256=cbd60dbbfae03bd5bfecc8260c21ff3d97f08defc68d8ac2fdc5fae07ef0a327

use crate::ascent::lambdas::l013::dense_matrix;

pub fn fisher_information(
    probs_fn: impl Fn(&[f64]) -> Vec<f64>,
    theta: &[f64],
    h: f64,
) -> Vec<Vec<f64>> {
    let n = theta.len();
    let p0 = probs_fn(theta);
    let mut f = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..n {
            let mut ti = theta.to_vec();
            ti[i] += h;
            let mut tj = theta.to_vec();
            tj[j] += h;
            let pi = probs_fn(&ti);
            let pj = probs_fn(&tj);
            f[i][j] = p0
                .iter()
                .enumerate()
                .map(|(k, &pk)| {
                    if pk < 1e-15 {
                        return 0.0;
                    }
                    let di = (pi[k] - p0[k]) / (h * pk);
                    let dj = (pj[k] - p0[k]) / (h * pk);
                    di * dj * pk
                })
                .sum();
        }
    }
    f
}

pub fn kl_div(p: &[f64], q: &[f64]) -> f64 {
    p.iter()
        .zip(q)
        .map(|(&pi, &qi)| {
            if pi < 1e-15 {
                0.0
            } else if qi < 1e-15 {
                f64::INFINITY
            } else {
                pi * (pi / qi).ln()
            }
        })
        .sum()
}

pub fn natural_gradient_diag(fisher_diag: &[f64], grad: &[f64], eps: f64) -> Vec<f64> {
    fisher_diag
        .iter()
        .zip(grad)
        .map(|(&f, &g)| g / (f + eps))
        .collect()
}

pub fn fisher_gaussian(sigma: f64) -> [[f64; 2]; 2] {
    let inv_sigma_sq = 1.0 / (sigma * sigma);
    [[inv_sigma_sq, 0.0], [0.0, 2.0 * inv_sigma_sq]]
}

pub fn fisher_gaussian_inv(sigma: f64) -> [[f64; 2]; 2] {
    let sigma_sq = sigma * sigma;
    [[sigma_sq, 0.0], [0.0, sigma_sq / 2.0]]
}

fn invert_2x2(m: [[f64; 2]; 2]) -> Option<[[f64; 2]; 2]> {
    let det = m[0][0] * m[1][1] - m[0][1] * m[1][0];
    if det.abs() < 1e-15 {
        return None; // Singular matrix
    }
    let inv_det = 1.0 / det;
    Some([
        [m[1][1] * inv_det, -m[0][1] * inv_det],
        [-m[1][0] * inv_det, m[0][0] * inv_det],
    ])
}

fn mat_vec_2(m: [[f64; 2]; 2], v: [f64; 2]) -> [f64; 2] {
    [
        m[0][0] * v[0] + m[0][1] * v[1],
        m[1][0] * v[0] + m[1][1] * v[1],
    ]
}

pub fn natural_gradient_gaussian(sigma: f64, grad: [f64; 2]) -> [f64; 2] {
    let g_inv = fisher_gaussian_inv(sigma);
    mat_vec_2(g_inv, grad)
}

pub fn natural_gradient_full(fisher: [[f64; 2]; 2], grad: [f64; 2]) -> Option<[f64; 2]> {
    invert_2x2(fisher).map(|g_inv| mat_vec_2(g_inv, grad))
}

pub fn natural_gradient_full_nd(fisher: &Vec<Vec<f64>>, grad: &[f64]) -> Option<Vec<f64>> {
    let n = grad.len();
    if fisher.len() != n || fisher.iter().any(|row| row.len() != n) {
        return None;
    }

    let mut aug: Vec<Vec<f64>> = fisher
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut r = row.clone();
            r.push(grad[i]);
            r
        })
        .collect();

    let (rref, rank) = dense_matrix::gaussian_elimination(&aug, 1e-15);
    if rank < n {
        return None; // Singular — Fisher not invertible
    }

    let mut x = vec![0.0; n];
    for i in (0..n).rev() {
        let mut sum = rref[i][n];
        for j in (i + 1)..n {
            sum -= rref[i][j] * x[j];
        }
        if rref[i][i].abs() < 1e-15 {
            return None;
        }
        x[i] = sum / rref[i][i];
    }

    Some(x)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_kl_zero_for_same() {
        let p = vec![0.5, 0.3, 0.2];
        assert!(kl_div(&p, &p) < 1e-10);
    }

    #[test]
    fn test_fisher_gaussian_at_sigma_1() {
        let g = fisher_gaussian(1.0);
        assert!((g[0][0] - 1.0).abs() < 1e-10);
        assert!(g[0][1].abs() < 1e-10);
        assert!(g[1][0].abs() < 1e-10);
        assert!((g[1][1] - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_fisher_gaussian_at_sigma_2() {
        let g = fisher_gaussian(2.0);
        assert!((g[0][0] - 0.25).abs() < 1e-10);
        assert!((g[1][1] - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_fisher_gaussian_inv() {
        let g_inv = fisher_gaussian_inv(1.0);
        assert!((g_inv[0][0] - 1.0).abs() < 1e-10);
        assert!((g_inv[1][1] - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_fisher_symmetry_and_positive_definiteness() {
        for sigma in [0.1, 0.5, 1.0, 2.0, 10.0] {
            let g = fisher_gaussian(sigma);
            assert!((g[0][1] - g[1][0]).abs() < 1e-15);
            assert!(g[0][0] > 0.0);
            assert!(g[1][1] > 0.0);
        }
    }

    #[test]
    fn test_natural_gradient_shrinks_near_zero_sigma() {
        let grad = [1.0, 1.0]; // Unit Euclidean gradient

        let nat_grad_small = natural_gradient_gaussian(0.01, grad);
        let nat_grad_large = natural_gradient_gaussian(1.0, grad);

        assert!(nat_grad_small[1].abs() < nat_grad_large[1].abs() / 100.0);
    }

    #[test]
    fn test_natural_gradient_full_consistency() {
        let sigma = 1.5;
        let grad = [0.3, -0.7];

        let fisher = fisher_gaussian(sigma);
        let nat_full = natural_gradient_full(fisher, grad).unwrap();
        let nat_gauss = natural_gradient_gaussian(sigma, grad);

        assert!((nat_full[0] - nat_gauss[0]).abs() < 1e-10);
        assert!((nat_full[1] - nat_gauss[1]).abs() < 1e-10);
    }

    #[test]
    fn test_natural_gradient_full_nd() {
        let fisher = vec![
            vec![2.0, 0.0, 0.0],
            vec![0.0, 4.0, 0.0],
            vec![0.0, 0.0, 1.0],
        ];
        let grad = vec![1.0, 2.0, 3.0];

        let nat_grad = natural_gradient_full_nd(&fisher, &grad).unwrap();

        assert!((nat_grad[0] - 0.5).abs() < 1e-10);
        assert!((nat_grad[1] - 0.5).abs() < 1e-10);
        assert!((nat_grad[2] - 3.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__info_geo.rs
