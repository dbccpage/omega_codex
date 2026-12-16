// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l005_1__vec_calc.rs bytes=3108 sha256=8cc191ac843d299c68718bce7a30c89971901efcfcd565194ca3a328ff910a44
//! --- yaml
//! title: vec_calc
//! file_name: vec_calc.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Vector Calculus
//! substrate: Rust
//! version: 1
//! ---
//! # L005_1 — Vector Calculus (Gradient, Jacobian, Directional Derivative)
//!
//! **Extracted from L005** to maintain primitive purity.
//! L005 is scalar differentiation (d/dx). This module is the
//! multivariate extension: ∇f, Df, ∂ᵥf.
//!
//! Tower bridges:
//!   down → l005 (scalar central difference)
//!   up   → l022 (Fisher metric = Hessian of log-likelihood)
//!   up   → l172 (holonomy from curvatures via Jacobian)

/// Gradient of f: ℝⁿ → ℝ at point x (finite difference, central).
pub fn gradient<F: Fn(&[f64]) -> f64>(f: F, x: &[f64], h: f64) -> Vec<f64> {
    let n = x.len();
    let mut grad = vec![0.0; n];
    let mut xp = x.to_vec();
    let mut xm = x.to_vec();
    for i in 0..n {
        xp[i] += h;
        xm[i] -= h;
        grad[i] = (f(&xp) - f(&xm)) / (2.0 * h);
        xp[i] = x[i];
        xm[i] = x[i];
    }
    grad
}

/// Jacobian of f: ℝⁿ → ℝᵐ at point x. Returns m×n matrix (row-major).
pub fn jacobian<F: Fn(&[f64]) -> Vec<f64>>(f: F, x: &[f64], h: f64) -> Vec<Vec<f64>> {
    let fx = f(x);
    let m = fx.len();
    let n = x.len();
    let mut j = vec![vec![0.0; n]; m];
    let mut xp = x.to_vec();
    let mut xm = x.to_vec();
    for col in 0..n {
        xp[col] += h;
        xm[col] -= h;
        let fp = f(&xp);
        let fm = f(&xm);
        for row in 0..m {
            j[row][col] = (fp[row] - fm[row]) / (2.0 * h);
        }
        xp[col] = x[col];
        xm[col] = x[col];
    }
    j
}

/// Directional derivative of f at x in direction v (unit vector).
pub fn directional_deriv<F: Fn(&[f64]) -> f64>(f: F, x: &[f64], v: &[f64], h: f64) -> f64 {
    let xp: Vec<f64> = x.iter().zip(v).map(|(xi, vi)| xi + h * vi).collect();
    let xm: Vec<f64> = x.iter().zip(v).map(|(xi, vi)| xi - h * vi).collect();
    (f(&xp) - f(&xm)) / (2.0 * h)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gradient() {
        // ∇(x² + y²) at (1,1) = [2, 2]
        let grad = gradient(|x| x[0] * x[0] + x[1] * x[1], &[1.0, 1.0], 1e-5);
        assert!((grad[0] - 2.0).abs() < 1e-8);
        assert!((grad[1] - 2.0).abs() < 1e-8);
    }

    #[test]
    fn test_jacobian_linear() {
        // f(x,y) = [2x+y, x-y] → J = [[2,1],[1,-1]]
        let j = jacobian(|x| vec![2.0 * x[0] + x[1], x[0] - x[1]], &[1.0, 1.0], 1e-5);
        assert!((j[0][0] - 2.0).abs() < 1e-8);
        assert!((j[0][1] - 1.0).abs() < 1e-8);
        assert!((j[1][0] - 1.0).abs() < 1e-8);
        assert!((j[1][1] + 1.0).abs() < 1e-8);
    }

    #[test]
    fn test_directional_deriv() {
        // D_v(x²+y²) at (1,0) in dir (1,0) = 2
        let d = directional_deriv(
            |x| x[0] * x[0] + x[1] * x[1],
            &[1.0, 0.0],
            &[1.0, 0.0],
            1e-5,
        );
        assert!((d - 2.0).abs() < 1e-8);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l005_1__vec_calc.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__vec_calc.rs bytes=2083 sha256=31d3291c18933c9313ac4ef3dab1fcc5a103f79abed9f7cdb0b91d72780b3149

pub fn gradient<F: Fn(&[f64]) -> f64>(f: F, x: &[f64], h: f64) -> Vec<f64> {
    let n = x.len();
    let mut grad = vec![0.0; n];
    let mut xp = x.to_vec();
    let mut xm = x.to_vec();
    for i in 0..n {
        xp[i] += h;
        xm[i] -= h;
        grad[i] = (f(&xp) - f(&xm)) / (2.0 * h);
        xp[i] = x[i];
        xm[i] = x[i];
    }
    grad
}

pub fn jacobian<F: Fn(&[f64]) -> Vec<f64>>(f: F, x: &[f64], h: f64) -> Vec<Vec<f64>> {
    let fx = f(x);
    let m = fx.len();
    let n = x.len();
    let mut j = vec![vec![0.0; n]; m];
    let mut xp = x.to_vec();
    let mut xm = x.to_vec();
    for col in 0..n {
        xp[col] += h;
        xm[col] -= h;
        let fp = f(&xp);
        let fm = f(&xm);
        for row in 0..m {
            j[row][col] = (fp[row] - fm[row]) / (2.0 * h);
        }
        xp[col] = x[col];
        xm[col] = x[col];
    }
    j
}

pub fn directional_deriv<F: Fn(&[f64]) -> f64>(f: F, x: &[f64], v: &[f64], h: f64) -> f64 {
    let xp: Vec<f64> = x.iter().zip(v).map(|(xi, vi)| xi + h * vi).collect();
    let xm: Vec<f64> = x.iter().zip(v).map(|(xi, vi)| xi - h * vi).collect();
    (f(&xp) - f(&xm)) / (2.0 * h)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gradient() {
        let grad = gradient(|x| x[0] * x[0] + x[1] * x[1], &[1.0, 1.0], 1e-5);
        assert!((grad[0] - 2.0).abs() < 1e-8);
        assert!((grad[1] - 2.0).abs() < 1e-8);
    }

    #[test]
    fn test_jacobian_linear() {
        let j = jacobian(|x| vec![2.0 * x[0] + x[1], x[0] - x[1]], &[1.0, 1.0], 1e-5);
        assert!((j[0][0] - 2.0).abs() < 1e-8);
        assert!((j[0][1] - 1.0).abs() < 1e-8);
        assert!((j[1][0] - 1.0).abs() < 1e-8);
        assert!((j[1][1] + 1.0).abs() < 1e-8);
    }

    #[test]
    fn test_directional_deriv() {
        let d = directional_deriv(
            |x| x[0] * x[0] + x[1] * x[1],
            &[1.0, 0.0],
            &[1.0, 0.0],
            1e-5,
        );
        assert!((d - 2.0).abs() < 1e-8);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__vec_calc.rs
