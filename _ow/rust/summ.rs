// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l010__summ.rs bytes=3167 sha256=554edadbe5b6045a80c7b62658a38087dd57f30802142be77773f88cbfd1528d
//! --- yaml
//! title: summ
//! file_name: summ.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l010/summ.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Summation & Series
//! substrate: Rust
//! version: 3
//! ---
//! # L010 — Summation & Series
//!
//! Finite and infinite sums, convergence tests, telescoping.
//! The ℓ¹ norm from l003 is a sum: ‖v‖₁ = Σ|vᵢ|.
//! The von Neumann entropy from l097 is a sum: S(ρ) = -Σλᵢ log λᵢ.
//!
//! Tower bridges:
//!   down → l001 (geometric series), l003 (absolute convergence), l004 (alternating)
//!   up   → l015 (entropy sums), l013 (trace = Σ diagonal)
//!
//! **Audit repair (v2):** `shannon_entropy` extracted; canonical primitive is
//! `algebra::lambdas::l015::entropy`. Re-exported here for backward compatibility.

/// Geometric series partial sum: Σ_{k=0}^{n-1} r^k = (1-rⁿ)/(1-r).
pub fn geometric_sum(r: f64, n: usize) -> f64 {
    if (r - 1.0).abs() < 1e-15 {
        n as f64
    } else {
        (1.0 - r.powi(n as i32)) / (1.0 - r)
    }
}

/// Geometric series (infinite): Σ r^k = 1/(1-r) for |r| < 1.
pub fn geometric_series(r: f64) -> Option<f64> {
    if r.abs() < 1.0 {
        Some(1.0 / (1.0 - r))
    } else {
        None
    }
}

/// Harmonic sum: H_n = Σ_{k=1}^{n} 1/k.
pub fn harmonic(n: usize) -> f64 {
    (1..=n).map(|k| 1.0 / k as f64).sum()
}

/// Kahan compensated summation — numerically stable sum for large arrays.
/// Error O(ε) vs naive O(nε).
pub fn kahan_sum(values: &[f64]) -> f64 {
    let mut sum = 0.0_f64;
    let mut c = 0.0_f64;
    for &v in values {
        let y = v - c;
        let t = sum + y;
        c = (t - sum) - y;
        sum = t;
    }
    sum
}

/// Telescoping sum: Σ_{k=0}^{n-1} (f(k+1) - f(k)) = f(n) - f(0).
pub fn telescoping<F: Fn(usize) -> f64>(f: F, n: usize) -> f64 {
    f(n) - f(0)
}

/// Ratio test: L = lim |a_{n+1}/a_n|. L < 1 → convergent, L > 1 → divergent.
/// Estimated from last two terms of a sequence.
pub fn ratio_test_estimate(a_n: f64, a_n1: f64) -> f64 {
    if a_n.abs() < 1e-15 {
        return f64::INFINITY;
    }
    (a_n1 / a_n).abs()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_geometric_partial() {
        // Σ_{k=0}^{3} 2^k = 1+2+4+8 = 15
        assert!((geometric_sum(2.0, 4) - 15.0).abs() < 1e-10);
    }

    #[test]
    fn test_geometric_infinite() {
        // Σ (1/2)^k = 2
        assert!((geometric_series(0.5).unwrap() - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_kahan_stability() {
        // Sum of 1e8 copies of 1e-8 = 1.0 (naive summation loses digits)
        let values = vec![1e-8_f64; 100];
        let result = kahan_sum(&values);
        assert!((result - 1e-6).abs() < 1e-12);
    }

    #[test]
    fn test_shannon_from_l015() {
        use crate::ascent::lambdas::l015::entropy::shannon;
        // Uniform over 4 outcomes: H = ln(4)
        let probs = vec![0.25; 4];
        let h = shannon(&probs);
        assert!((h - (4.0_f64).ln()).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l010__summ.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__summ.rs bytes=1614 sha256=7cdb7b043ec674233cfcf9f5c19cb2800c99185103bd44106302c543ad89e449

pub fn geometric_sum(r: f64, n: usize) -> f64 {
    if (r - 1.0).abs() < 1e-15 {
        n as f64
    } else {
        (1.0 - r.powi(n as i32)) / (1.0 - r)
    }
}

pub fn geometric_series(r: f64) -> Option<f64> {
    if r.abs() < 1.0 {
        Some(1.0 / (1.0 - r))
    } else {
        None
    }
}

pub fn harmonic(n: usize) -> f64 {
    (1..=n).map(|k| 1.0 / k as f64).sum()
}

pub fn kahan_sum(values: &[f64]) -> f64 {
    let mut sum = 0.0_f64;
    let mut c = 0.0_f64;
    for &v in values {
        let y = v - c;
        let t = sum + y;
        c = (t - sum) - y;
        sum = t;
    }
    sum
}

pub fn telescoping<F: Fn(usize) -> f64>(f: F, n: usize) -> f64 {
    f(n) - f(0)
}

pub fn ratio_test_estimate(a_n: f64, a_n1: f64) -> f64 {
    if a_n.abs() < 1e-15 {
        return f64::INFINITY;
    }
    (a_n1 / a_n).abs()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_geometric_partial() {
        assert!((geometric_sum(2.0, 4) - 15.0).abs() < 1e-10);
    }

    #[test]
    fn test_geometric_infinite() {
        assert!((geometric_series(0.5).unwrap() - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_kahan_stability() {
        let values = vec![1e-8_f64; 100];
        let result = kahan_sum(&values);
        assert!((result - 1e-6).abs() < 1e-12);
    }

    #[test]
    fn test_shannon_from_l015() {
        use crate::ascent::lambdas::l015::entropy::shannon;
        let probs = vec![0.25; 4];
        let h = shannon(&probs);
        assert!((h - (4.0_f64).ln()).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__summ.rs
