// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l014__opt.rs bytes=3307 sha256=bc01086ccf39571bf6123503a3762f0ba4b69b9bcd40ae9526e2a343c33aa423
//! --- yaml
//! title: opt
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Optimization & Variational Calculus
//! substrate: Rust
//! ---
//! # L014 — Optimization
//!
//! Minimization and variational methods. The Tower routes problems here
//! when the objective is to find the argument minimizing a cost functional.
//! Lanczos (l097/sbe/lanczos.rs) is the eigenvalue optimization.
//! MERA (l166) is the variational tensor optimization.
//!
//! **Composition L014 o L050:** Natural gradient descent uses the Fisher metric
//! from L050 (Information Geometry) to compute the Riemannian gradient, then
//! applies it in the standard optimization loop.
//!
//! Tower bridges:
//!   down → l005 (gradient), l007 (fixed-point = critical point)
//!   up   → l022 (geodesic = curve minimizing length), l166 (MERA variational)
//!   lateral → l050 (Fisher metric for natural gradient)

/// Gradient descent: xₙ₊₁ = xₙ - α∇f(xₙ).
pub fn gradient_descent<F, G>(
    f: F,
    grad: G,
    x0: Vec<f64>,
    lr: f64,
    tol: f64,
    max_iter: u32,
) -> Vec<f64>
where
    F: Fn(&[f64]) -> f64,
    G: Fn(&[f64]) -> Vec<f64>,
{
    let _ = f; // objective not needed in loop, only grad
    let mut x = x0;
    for _ in 0..max_iter {
        let g = grad(&x);
        let gnorm: f64 = g.iter().map(|v| v * v).sum::<f64>().sqrt();
        if gnorm < tol {
            break;
        }
        for (xi, gi) in x.iter_mut().zip(&g) {
            *xi -= lr * gi;
        }
    }
    x
}

/// Adam optimizer: adaptive moment estimation. Standard for deep learning.
/// Returns final parameter vector.
pub fn adam(
    grad_fn: impl Fn(&[f64]) -> Vec<f64>,
    x0: Vec<f64>,
    lr: f64,
    beta1: f64,
    beta2: f64,
    eps: f64,
    max_iter: u32,
) -> Vec<f64> {
    let n = x0.len();
    let mut x = x0;
    let mut m = vec![0.0; n];
    let mut v = vec![0.0; n];
    for t in 1..=max_iter {
        let g = grad_fn(&x);
        for i in 0..n {
            m[i] = beta1 * m[i] + (1.0 - beta1) * g[i];
            v[i] = beta2 * v[i] + (1.0 - beta2) * g[i] * g[i];
            let m_hat = m[i] / (1.0 - beta1.powi(t as i32));
            let v_hat = v[i] / (1.0 - beta2.powi(t as i32));
            x[i] -= lr * m_hat / (v_hat.sqrt() + eps);
        }
    }
    x
}

// scalar optimization: EXTRACTED to l014_1/scalar_opt.rs (Tower audit repair).
pub use crate::ascent::algebra::lambdas::l014_1::scalar_opt::golden_section;

// constrained optimization: EXTRACTED to l014_2/constrained.rs (Tower audit repair).
pub use crate::ascent::algebra::lambdas::l014_2::constrained::lagrange_residual;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_golden_x2() {
        // min x² on [-1, 2] → x=0
        let min = golden_section(|x| x * x, -1.0, 2.0, 1e-8);
        assert!(min.abs() < 1e-6);
    }

    #[test]
    fn test_gradient_descent_quadratic() {
        // min (x-3)² → x=3
        let result = gradient_descent(
            |x| (x[0] - 3.0).powi(2),
            |x| vec![2.0 * (x[0] - 3.0)],
            vec![0.0],
            0.1,
            1e-8,
            1000,
        );
        assert!((result[0] - 3.0).abs() < 1e-4);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l014__opt.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__opt.rs bytes=1969 sha256=32dd11b3c99fb3aca02f9455cf7b9f5a2e7c98635a102afb9bc2dbc8ed08b403

pub fn gradient_descent<F, G>(
    f: F,
    grad: G,
    x0: Vec<f64>,
    lr: f64,
    tol: f64,
    max_iter: u32,
) -> Vec<f64>
where
    F: Fn(&[f64]) -> f64,
    G: Fn(&[f64]) -> Vec<f64>,
{
    let _ = f; // objective not needed in loop, only grad
    let mut x = x0;
    for _ in 0..max_iter {
        let g = grad(&x);
        let gnorm: f64 = g.iter().map(|v| v * v).sum::<f64>().sqrt();
        if gnorm < tol {
            break;
        }
        for (xi, gi) in x.iter_mut().zip(&g) {
            *xi -= lr * gi;
        }
    }
    x
}

pub fn adam(
    grad_fn: impl Fn(&[f64]) -> Vec<f64>,
    x0: Vec<f64>,
    lr: f64,
    beta1: f64,
    beta2: f64,
    eps: f64,
    max_iter: u32,
) -> Vec<f64> {
    let n = x0.len();
    let mut x = x0;
    let mut m = vec![0.0; n];
    let mut v = vec![0.0; n];
    for t in 1..=max_iter {
        let g = grad_fn(&x);
        for i in 0..n {
            m[i] = beta1 * m[i] + (1.0 - beta1) * g[i];
            v[i] = beta2 * v[i] + (1.0 - beta2) * g[i] * g[i];
            let m_hat = m[i] / (1.0 - beta1.powi(t as i32));
            let v_hat = v[i] / (1.0 - beta2.powi(t as i32));
            x[i] -= lr * m_hat / (v_hat.sqrt() + eps);
        }
    }
    x
}

pub use crate::ascent::algebra::lambdas::l014_1::scalar_opt::golden_section;

pub use crate::ascent::algebra::lambdas::l014_2::constrained::lagrange_residual;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_golden_x2() {
        let min = golden_section(|x| x * x, -1.0, 2.0, 1e-8);
        assert!(min.abs() < 1e-6);
    }

    #[test]
    fn test_gradient_descent_quadratic() {
        let result = gradient_descent(
            |x| (x[0] - 3.0).powi(2),
            |x| vec![2.0 * (x[0] - 3.0)],
            vec![0.0],
            0.1,
            1e-8,
            1000,
        );
        assert!((result[0] - 3.0).abs() < 1e-4);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__opt.rs
