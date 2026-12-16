// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001_0__limits.rs bytes=3478 sha256=8f6d6ba2e8eabe6300c71f3f3c2c4e5b1bbdf2b520462c2fd4a79311ff1b1dc4
//! --- yaml
//! title: limits
//! file_name: limits.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Limits — The Approximation Primitive
//! substrate: Rust
//! version: 1
//! ---
//! # Limits — The Approximation Primitive
//!
//! A limit is a value that a sequence or function approaches.
//! The formal definition: L = lim f means for all ε > 0,
//! there exists δ such that |x - a| < δ ⟹ |f(x) - L| < ε.
//!
//! Generates: calculus, analysis, topology (continuity), PDE (weak solutions).
//! In the Tower: the fixed point of MERA/RG flow is a limit.
//! The Bekenstein bound is a limit on information density.

/// Abstract limit: a sequence converging to something.
pub trait Convergent {
    type Value: Clone;
    /// Next iterate. Returns None when exhausted.
    fn step(&mut self) -> Option<Self::Value>;
    /// Distance between two values (for convergence test).
    fn dist(a: &Self::Value, b: &Self::Value) -> f64;

    /// Run until convergence: |x_{n+1} - x_n| < tol, or max_iter steps.
    fn converge(&mut self, tol: f64, max_iter: u32) -> Option<Self::Value> {
        let mut prev = self.step()?;
        for _ in 0..max_iter {
            let curr = self.step()?;
            if Self::dist(&prev, &curr) < tol {
                return Some(curr);
            }
            prev = curr;
        }
        None
    }
}

/// Sequence limit: given a function f(n: u64) → f64, estimate lim_{n→∞} f(n).
/// Uses Richardson extrapolation on two large values.
pub fn sequence_limit<F: Fn(u64) -> f64>(f: F, n1: u64, n2: u64) -> f64 {
    // Richardson: if f(n) = L + c/n, then L ≈ (n2·f(n2) - n1·f(n1))/(n2 - n1)
    let f1 = f(n1);
    let f2 = f(n2);
    let (r1, r2) = (n1 as f64, n2 as f64);
    (r2 * f2 - r1 * f1) / (r2 - r1)
}

/// Function limit: lim_{x → a} f(x) via two-sided approach.
pub fn function_limit<F: Fn(f64) -> f64>(f: F, a: f64, h: f64) -> f64 {
    // Average of left and right limits at step h
    (f(a + h) + f(a - h)) / 2.0
}

/// Fixed-point limit of an iteration x_{n+1} = g(x_n).
/// This is the RG fixed point — the attractor of the flow.
pub fn fixed_point_limit<F: Fn(f64) -> f64>(g: F, x0: f64, tol: f64, max: u32) -> Option<f64> {
    let mut x = x0;
    for _ in 0..max {
        let xn = g(x);
        if (xn - x).abs() < tol {
            return Some(xn);
        }
        x = xn;
    }
    None
}

/// Supremum of a bounded sequence (running max).
pub fn sup(seq: impl Iterator<Item = f64>) -> f64 {
    seq.fold(f64::NEG_INFINITY, f64::max)
}

/// Infimum of a bounded sequence (running min).
pub fn inf(seq: impl Iterator<Item = f64>) -> f64 {
    seq.fold(f64::INFINITY, f64::min)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sequence_limit_harmonic() {
        // H_n = Σ 1/k grows without bound, but partial sums are approximated
        // Test: n·(H_n - ln n) → γ (Euler-Mascheroni ≈ 0.5772)
        // Instead test simpler: lim_{n→∞} 1/n = 0
        let result = sequence_limit(|n| 1.0 / n as f64, 1_000_000, 2_000_000);
        assert!(result.abs() < 1e-6);
    }

    #[test]
    fn test_fixed_point_sqrt2() {
        // g(x) = (x + 2/x)/2 converges to √2 (Newton's method)
        let fp = fixed_point_limit(|x| (x + 2.0 / x) / 2.0, 1.0, 1e-12, 100);
        assert!((fp.unwrap() - std::f64::consts::SQRT_2).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l001_0__limits.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__limits.rs bytes=1737 sha256=89647b49346ede6972c628a7ee4f021dd38413a969d54980d12ba88828b99af2

pub trait Convergent {
    type Value: Clone;
    fn step(&mut self) -> Option<Self::Value>;
    fn dist(a: &Self::Value, b: &Self::Value) -> f64;

    fn converge(&mut self, tol: f64, max_iter: u32) -> Option<Self::Value> {
        let mut prev = self.step()?;
        for _ in 0..max_iter {
            let curr = self.step()?;
            if Self::dist(&prev, &curr) < tol {
                return Some(curr);
            }
            prev = curr;
        }
        None
    }
}

pub fn sequence_limit<F: Fn(u64) -> f64>(f: F, n1: u64, n2: u64) -> f64 {
    let f1 = f(n1);
    let f2 = f(n2);
    let (r1, r2) = (n1 as f64, n2 as f64);
    (r2 * f2 - r1 * f1) / (r2 - r1)
}

pub fn function_limit<F: Fn(f64) -> f64>(f: F, a: f64, h: f64) -> f64 {
    (f(a + h) + f(a - h)) / 2.0
}

pub fn fixed_point_limit<F: Fn(f64) -> f64>(g: F, x0: f64, tol: f64, max: u32) -> Option<f64> {
    let mut x = x0;
    for _ in 0..max {
        let xn = g(x);
        if (xn - x).abs() < tol {
            return Some(xn);
        }
        x = xn;
    }
    None
}

pub fn sup(seq: impl Iterator<Item = f64>) -> f64 {
    seq.fold(f64::NEG_INFINITY, f64::max)
}

pub fn inf(seq: impl Iterator<Item = f64>) -> f64 {
    seq.fold(f64::INFINITY, f64::min)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sequence_limit_harmonic() {
        let result = sequence_limit(|n| 1.0 / n as f64, 1_000_000, 2_000_000);
        assert!(result.abs() < 1e-6);
    }

    #[test]
    fn test_fixed_point_sqrt2() {
        let fp = fixed_point_limit(|x| (x + 2.0 / x) / 2.0, 1.0, 1e-12, 100);
        assert!((fp.unwrap() - std::f64::consts::SQRT_2).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__limits.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__limits.rs bytes=25 sha256=31761c6981ecdf565c916eafc172e8031c3f454888a6b42722fd806dd3884adf
// Stub file: limits.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__limits.rs
