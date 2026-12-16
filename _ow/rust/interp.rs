// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l017_1__interp.rs bytes=3620 sha256=9a64e263f2b18101d9e0060d7443bc95ab1d578024add3405773b4d5e760b345
//! --- yaml
//! title: interp
//! file_name: interp.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Polynomial Interpolation
//! substrate: Rust
//! version: 1
//! ---
//! # L017_1 — Polynomial Interpolation (Interim Lambda)
//!
//! **Interim Lambda extracted from L017 (numer.rs) — audit repair.**
//!
//! Interpolation is a distinct mathematical primitive from root-finding
//! and numerical linear algebra. It is the operator:
//!
//!   F: (node points, values) → (polynomial agreeing at nodes)
//!
//! This is fundamentally different from Newton's method (minimizing f)
//! or LU solve (inverting a linear system).
//!
//! Tower bridges:
//!   down → l001_0 (polynomial evaluation = Horner)
//!   up   → l022 (geodesic = interpolation on a manifold)
//!   up   → l008 (Fourier = interpolation at roots of unity)

/// Linear interpolation: value at x linearly between (x0,y0) and (x1,y1).
///
/// Simplest non-trivial interpolation: the 1-point polynomial agreeing
/// with f at two sites. Connects to l001_0 (degree-1 polynomial eval).
pub fn lerp(x0: f64, y0: f64, x1: f64, y1: f64, x: f64) -> f64 {
    y0 + (y1 - y0) * (x - x0) / (x1 - x0)
}

/// Lagrange interpolation at x from sample points (xs, ys).
///
/// Constructs the unique polynomial of degree ≤ n-1 through n data points.
/// O(n²) evaluation. The canonical interpolation primitive.
pub fn lagrange(xs: &[f64], ys: &[f64], x: f64) -> f64 {
    let n = xs.len();
    (0..n)
        .map(|i| {
            let li: f64 = (0..n)
                .filter(|&j| j != i)
                .map(|j| (x - xs[j]) / (xs[i] - xs[j]))
                .product();
            ys[i] * li
        })
        .sum()
}

/// Barycentric weights for Lagrange interpolation (O(n²) precompute, O(n) eval).
///
/// More numerically stable than naive Lagrange for repeated evaluation
/// at many x values with the same nodes.
pub fn barycentric_weights(xs: &[f64]) -> Vec<f64> {
    let n = xs.len();
    let mut w = vec![1.0f64; n];
    for i in 0..n {
        for j in 0..n {
            if i != j {
                w[i] /= xs[i] - xs[j];
            }
        }
    }
    w
}

/// Barycentric Lagrange evaluation at x (requires precomputed weights).
pub fn barycentric_eval(xs: &[f64], ys: &[f64], ws: &[f64], x: f64) -> f64 {
    let n = xs.len();
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..n {
        let d = x - xs[i];
        if d.abs() < 1e-15 {
            return ys[i];
        } // exactly at a node
        let t = ws[i] / d;
        num += t * ys[i];
        den += t;
    }
    num / den
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lerp_midpoint() {
        assert!((lerp(0.0, 0.0, 1.0, 1.0, 0.5) - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_lagrange_quadratic() {
        // Through (0,1), (1,0), (2,1): parabola x²-2x+1 = (x-1)²
        let xs = [0.0, 1.0, 2.0];
        let ys = [1.0, 0.0, 1.0];
        let y = lagrange(&xs, &ys, 1.5);
        // (1.5-1)² = 0.25
        assert!((y - 0.25).abs() < 1e-10);
    }

    #[test]
    fn test_barycentric_matches_lagrange() {
        let xs = [0.0, 1.0, 2.0, 3.0];
        let ys = [1.0, 4.0, 9.0, 16.0]; // x² + 1 shifted?  actually just f(x)=(x+1)²
        let ws = barycentric_weights(&xs);
        for &xi in &[0.5, 1.5, 2.5] {
            let lag = lagrange(&xs, &ys, xi);
            let bary = barycentric_eval(&xs, &ys, &ws, xi);
            assert!((lag - bary).abs() < 1e-8);
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l017_1__interp.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__interp.rs bytes=1934 sha256=4c9cc712b2e2fb83bdf8d7a82be52f9b60a80afa97a31eb043a52b9c059b6853

pub fn lerp(x0: f64, y0: f64, x1: f64, y1: f64, x: f64) -> f64 {
    y0 + (y1 - y0) * (x - x0) / (x1 - x0)
}

pub fn lagrange(xs: &[f64], ys: &[f64], x: f64) -> f64 {
    let n = xs.len();
    (0..n)
        .map(|i| {
            let li: f64 = (0..n)
                .filter(|&j| j != i)
                .map(|j| (x - xs[j]) / (xs[i] - xs[j]))
                .product();
            ys[i] * li
        })
        .sum()
}

pub fn barycentric_weights(xs: &[f64]) -> Vec<f64> {
    let n = xs.len();
    let mut w = vec![1.0f64; n];
    for i in 0..n {
        for j in 0..n {
            if i != j {
                w[i] /= xs[i] - xs[j];
            }
        }
    }
    w
}

pub fn barycentric_eval(xs: &[f64], ys: &[f64], ws: &[f64], x: f64) -> f64 {
    let n = xs.len();
    let mut num = 0.0;
    let mut den = 0.0;
    for i in 0..n {
        let d = x - xs[i];
        if d.abs() < 1e-15 {
            return ys[i];
        } // exactly at a node
        let t = ws[i] / d;
        num += t * ys[i];
        den += t;
    }
    num / den
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lerp_midpoint() {
        assert!((lerp(0.0, 0.0, 1.0, 1.0, 0.5) - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_lagrange_quadratic() {
        let xs = [0.0, 1.0, 2.0];
        let ys = [1.0, 0.0, 1.0];
        let y = lagrange(&xs, &ys, 1.5);
        assert!((y - 0.25).abs() < 1e-10);
    }

    #[test]
    fn test_barycentric_matches_lagrange() {
        let xs = [0.0, 1.0, 2.0, 3.0];
        let ys = [1.0, 4.0, 9.0, 16.0]; // x² + 1 shifted?  actually just f(x)=(x+1)²
        let ws = barycentric_weights(&xs);
        for &xi in &[0.5, 1.5, 2.5] {
            let lag = lagrange(&xs, &ys, xi);
            let bary = barycentric_eval(&xs, &ys, &ws, xi);
            assert!((lag - bary).abs() < 1e-8);
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__interp.rs
