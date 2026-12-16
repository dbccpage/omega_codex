// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l025__symplectic.rs bytes=3858 sha256=b999848614ff2db6fbe6aa5bd54edb47ea8c785a3404f873f23dc366b06b38f4
//! --- yaml
//! title: symplectic
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Symplectic Geometry
//! substrate: Rust
//! ---
//! # L025 — Symplectic Geometry
//!
//! A symplectic manifold (M, ω) has a closed non-degenerate 2-form ω.
//! This is the natural setting for Hamiltonian mechanics.
//! Phase space (q, p) with ω = Σ dpᵢ ∧ dqᵢ is the canonical example.
//!
//! Tower bridges:
//!   down → l023 (smooth manifold), l005 (exterior derivative)
//!   up   → l026 (gauge fields = connection on symplectic bundle), l049 (Hamiltonian flow)

/// Symplectic form on ℝ²ⁿ: ω(u,v) = Σᵢ (uᵢvₙ₊ᵢ - uₙ₊ᵢvᵢ) where n=dim/2.
/// Standard symplectic form on phase space with coords (q₁,...,qₙ,p₁,...,pₙ).
pub fn symplectic_product(u: &[f64], v: &[f64]) -> f64 {
    let n = u.len() / 2;
    (0..n).map(|i| u[i] * v[n + i] - u[n + i] * v[i]).sum()
}

/// Check if a matrix Ω is symplectic: ΩᵀJΩ = J where J = [[0,I],[-I,0]].
pub fn is_symplectic(omega: &Vec<Vec<f64>>) -> bool {
    let n = omega.len();
    if n % 2 != 0 {
        return false;
    }
    let half = n / 2;
    // Check ΩᵀJΩ = J by testing Ω preserves the symplectic form
    for i in 0..n {
        for j in 0..n {
            let mut val = 0.0;
            for k in 0..n {
                // J[k][l]: J[k][l] = 1 if l=k+half, -1 if l=k-half, 0 otherwise
                let jk_col: f64 = (0..n)
                    .map(|l| {
                        let jkl = if l == k + half {
                            1.0
                        } else if k >= half && l == k - half {
                            -1.0
                        } else {
                            0.0
                        };
                        jkl * omega[l][j]
                    })
                    .sum();
                val += omega[k][i] * jk_col;
            }
            let j_ij = if j == i + half {
                1.0
            } else if i >= half && j == i - half {
                -1.0
            } else {
                0.0
            };
            if (val - j_ij).abs() > 1e-8 {
                return false;
            }
        }
    }
    true
}

/// Hamiltonian vector field: Xₕ = J⁻¹ ∇H.
/// In standard coords (q,p): Xₕ = (∂H/∂p, -∂H/∂q).
pub fn hamiltonian_field(grad_h: &[f64]) -> Vec<f64> {
    let n = grad_h.len() / 2;
    let mut xh = vec![0.0; 2 * n];
    for i in 0..n {
        xh[i] = grad_h[n + i]; // dq/dt = ∂H/∂p
        xh[n + i] = -grad_h[i]; // dp/dt = -∂H/∂q
    }
    xh
}

/// Poisson bracket: {f,g} = Σᵢ (∂f/∂qᵢ ∂g/∂pᵢ - ∂f/∂pᵢ ∂g/∂qᵢ).
pub fn poisson_bracket(grad_f: &[f64], grad_g: &[f64]) -> f64 {
    let n = grad_f.len() / 2;
    (0..n)
        .map(|i| grad_f[i] * grad_g[n + i] - grad_f[n + i] * grad_g[i])
        .sum()
}

// dynamics: EXTRACTED to l025_1/dynamics.rs (Tower audit repair).
pub use crate::ascent::algebra::lambdas::l025_1::dynamics::symplectic_euler;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_symplectic_form_antisymmetric() {
        // ω(u,v) = -ω(v,u)
        let u = vec![1.0, 0.0, 0.0, 1.0];
        let v = vec![0.0, 1.0, 1.0, 0.0];
        let w1 = symplectic_product(&u, &v);
        let w2 = symplectic_product(&v, &u);
        assert!((w1 + w2).abs() < 1e-10);
    }

    #[test]
    fn test_poisson_bracket_canonical() {
        // {qᵢ, pⱼ} = δᵢⱼ: grad_q = (1,0,0,0), grad_p = (0,0,1,0) in dim 2
        let grad_q = vec![1.0, 0.0, 0.0, 0.0]; // ∂q₁/∂q₁ = 1
        let grad_p = vec![0.0, 0.0, 1.0, 0.0]; // ∂p₁/∂p₁ = 1
        let bracket = poisson_bracket(&grad_q, &grad_p);
        assert!((bracket - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l025__symplectic.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__symplectic.rs bytes=2452 sha256=123f688d5554a0d14b703947322df7356bc0838fe021dc7b88d3d815206a52f9

pub fn symplectic_product(u: &[f64], v: &[f64]) -> f64 {
    let n = u.len() / 2;
    (0..n).map(|i| u[i] * v[n + i] - u[n + i] * v[i]).sum()
}

pub fn is_symplectic(omega: &Vec<Vec<f64>>) -> bool {
    let n = omega.len();
    if n % 2 != 0 {
        return false;
    }
    let half = n / 2;
    for i in 0..n {
        for j in 0..n {
            let mut val = 0.0;
            for k in 0..n {
                let jk_col: f64 = (0..n)
                    .map(|l| {
                        let jkl = if l == k + half {
                            1.0
                        } else if k >= half && l == k - half {
                            -1.0
                        } else {
                            0.0
                        };
                        jkl * omega[l][j]
                    })
                    .sum();
                val += omega[k][i] * jk_col;
            }
            let j_ij = if j == i + half {
                1.0
            } else if i >= half && j == i - half {
                -1.0
            } else {
                0.0
            };
            if (val - j_ij).abs() > 1e-8 {
                return false;
            }
        }
    }
    true
}

pub fn hamiltonian_field(grad_h: &[f64]) -> Vec<f64> {
    let n = grad_h.len() / 2;
    let mut xh = vec![0.0; 2 * n];
    for i in 0..n {
        xh[i] = grad_h[n + i]; // dq/dt = ∂H/∂p
        xh[n + i] = -grad_h[i]; // dp/dt = -∂H/∂q
    }
    xh
}

pub fn poisson_bracket(grad_f: &[f64], grad_g: &[f64]) -> f64 {
    let n = grad_f.len() / 2;
    (0..n)
        .map(|i| grad_f[i] * grad_g[n + i] - grad_f[n + i] * grad_g[i])
        .sum()
}

pub use crate::ascent::algebra::lambdas::l025_1::dynamics::symplectic_euler;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_symplectic_form_antisymmetric() {
        let u = vec![1.0, 0.0, 0.0, 1.0];
        let v = vec![0.0, 1.0, 1.0, 0.0];
        let w1 = symplectic_product(&u, &v);
        let w2 = symplectic_product(&v, &u);
        assert!((w1 + w2).abs() < 1e-10);
    }

    #[test]
    fn test_poisson_bracket_canonical() {
        let grad_q = vec![1.0, 0.0, 0.0, 0.0]; // ∂q₁/∂q₁ = 1
        let grad_p = vec![0.0, 0.0, 1.0, 0.0]; // ∂p₁/∂p₁ = 1
        let bracket = poisson_bracket(&grad_q, &grad_p);
        assert!((bracket - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__symplectic.rs
