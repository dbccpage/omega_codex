// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016_1__expectation.rs bytes=4689 sha256=af2c735771676b3ed81391e9bb8903b0b5e75400ed8e41e510b607e54b0bc21e
//! # L016_1 — Measure-Theoretic Expectation
//!
//! E_μ[g] = ∫ g(x) dμ(x) = ∫ g(x) f(x) dx
//!
//! The expectation functional on L¹(μ). This is the probabilistic
//! analogue of L002_1's Hilbert inner product, but with fundamentally
//! different invariants:
//!
//! | Structure        | Space  | Constraint     | Lambda |
//! |------------------|--------|----------------|--------|
//! | Inner product    | L²(ℝ)  | ∫|ψ|² = 1     | L002_1 |
//! | Expectation      | L¹(μ)  | f ≥ 0, ∫f = 1 | L016_1 |
//!
//! Tower bridges:
//!   down → l002 (integration: E is an integral)
//!          l006_2 (gamma: moments of exponential/gamma-family distributions)
//!   up   → l015 (measure theory), l016 (probability/special functions)

/// A probability density: f ≥ 0, ∫f = 1.
/// The invariant is carried by the type, not verified at runtime.
pub struct Density<F> {
    /// The density function f: ℝ → ℝ≥0 with ∫f = 1.
    pub f: F,
    /// Support bounds [a, b]. Use (-∞, ∞) = (f64::NEG_INFINITY, f64::INFINITY)
    /// for unbounded support — semi-infinite integrals routed to L006_2.
    pub support: (f64, f64),
}

impl<F: Fn(f64) -> f64> Density<F> {
    /// Construct a density on [a, b]. Caller asserts f ≥ 0 and ∫f = 1.
    pub fn new(f: F, a: f64, b: f64) -> Self {
        Self { f, support: (a, b) }
    }
}

/// Expectation E_μ[g] = ∫ g(x) f(x) dx.
///
/// For finite support: numerical quadrature.
/// For semi-infinite support [0, ∞): if the integrand is of the form
/// x^n e^{-αx}, use gamma_integral from L006_2 instead.
pub fn expectation<F, G>(density: &Density<F>, g: G, n: usize) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    let (a, b) = density.support;

    // Finite support: trapezoid rule
    if a.is_finite() && b.is_finite() {
        let h = (b - a) / n as f64;
        let integrand = |x: f64| g(x) * (density.f)(x);
        let mut sum = 0.5 * (integrand(a) + integrand(b));
        for i in 1..n {
            let x = a + i as f64 * h;
            sum += integrand(x);
        }
        return sum * h;
    }

    // Semi-infinite [0, ∞): change of variables t = x/(1+x), dx = 1/(1-t)²
    if a == 0.0 && b.is_infinite() {
        let h = 1.0 / n as f64;
        let mut sum = 0.0;
        for i in 1..n {
            let t = i as f64 * h;
            let x = t / (1.0 - t);
            let dx_dt = 1.0 / ((1.0 - t) * (1.0 - t));
            sum += g(x) * (density.f)(x) * dx_dt;
        }
        return sum * h;
    }

    // Fallback: truncated at a large value
    let effective_b = if b.is_infinite() { 50.0 } else { b };
    let effective_a = if a.is_infinite() { -50.0 } else { a };
    let h = (effective_b - effective_a) / n as f64;
    let integrand = |x: f64| g(x) * (density.f)(x);
    let mut sum = 0.5 * (integrand(effective_a) + integrand(effective_b));
    for i in 1..n {
        let x = effective_a + i as f64 * h;
        sum += integrand(x);
    }
    sum * h
}

/// Mean: E[X].
pub fn mean<F: Fn(f64) -> f64>(density: &Density<F>, n: usize) -> f64 {
    expectation(density, |x| x, n)
}

/// Second moment: E[X²].
pub fn second_moment<F: Fn(f64) -> f64>(density: &Density<F>, n: usize) -> f64 {
    expectation(density, |x| x * x, n)
}

/// Variance: Var(X) = E[X²] − (E[X])².
pub fn variance<F: Fn(f64) -> f64>(density: &Density<F>, n: usize) -> f64 {
    let m1 = mean(density, n);
    let m2 = second_moment(density, n);
    m2 - m1 * m1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_uniform_mean() {
        // U[0,1]: E[X] = 1/2
        let d = Density::new(|_x| 1.0, 0.0, 1.0);
        let m = mean(&d, 10000);
        assert!((m - 0.5).abs() < 1e-4, "E[X] = {}", m);
    }

    #[test]
    fn test_triangular_density() {
        // f(x) = 2x on [0,1]: E[X] = 2/3, Var(X) = 1/18
        let d = Density::new(|x| 2.0 * x, 0.0, 1.0);
        let m = mean(&d, 10000);
        let v = variance(&d, 10000);
        assert!((m - 2.0 / 3.0).abs() < 1e-4, "E[X] = {}", m);
        assert!((v - 1.0 / 18.0).abs() < 1e-3, "Var = {}", v);
    }

    #[test]
    fn test_exponential_mean() {
        // Exp(λ=2): E[X] = 1/2, Var(X) = 1/4
        let lambda = 2.0;
        let d = Density::new(
            move |x: f64| lambda * (-lambda * x).exp(),
            0.0,
            f64::INFINITY,
        );
        let m = mean(&d, 50000);
        let v = variance(&d, 50000);
        assert!((m - 0.5).abs() < 0.01, "E[X] = {}", m);
        assert!((v - 0.25).abs() < 0.02, "Var = {}", v);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016_1__expectation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__expectation.rs bytes=2880 sha256=473f3792f3ebb4a7c91b8b462002fcbf1e6e16df201a28bd8be7b3d210206fc6

pub struct Density<F> {
    pub f: F,
    pub support: (f64, f64),
}

impl<F: Fn(f64) -> f64> Density<F> {
    pub fn new(f: F, a: f64, b: f64) -> Self {
        Self { f, support: (a, b) }
    }
}

pub fn expectation<F, G>(density: &Density<F>, g: G, n: usize) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    let (a, b) = density.support;

    if a.is_finite() && b.is_finite() {
        let h = (b - a) / n as f64;
        let integrand = |x: f64| g(x) * (density.f)(x);
        let mut sum = 0.5 * (integrand(a) + integrand(b));
        for i in 1..n {
            let x = a + i as f64 * h;
            sum += integrand(x);
        }
        return sum * h;
    }

    if a == 0.0 && b.is_infinite() {
        let h = 1.0 / n as f64;
        let mut sum = 0.0;
        for i in 1..n {
            let t = i as f64 * h;
            let x = t / (1.0 - t);
            let dx_dt = 1.0 / ((1.0 - t) * (1.0 - t));
            sum += g(x) * (density.f)(x) * dx_dt;
        }
        return sum * h;
    }

    let effective_b = if b.is_infinite() { 50.0 } else { b };
    let effective_a = if a.is_infinite() { -50.0 } else { a };
    let h = (effective_b - effective_a) / n as f64;
    let integrand = |x: f64| g(x) * (density.f)(x);
    let mut sum = 0.5 * (integrand(effective_a) + integrand(effective_b));
    for i in 1..n {
        let x = effective_a + i as f64 * h;
        sum += integrand(x);
    }
    sum * h
}

pub fn mean<F: Fn(f64) -> f64>(density: &Density<F>, n: usize) -> f64 {
    expectation(density, |x| x, n)
}

pub fn second_moment<F: Fn(f64) -> f64>(density: &Density<F>, n: usize) -> f64 {
    expectation(density, |x| x * x, n)
}

pub fn variance<F: Fn(f64) -> f64>(density: &Density<F>, n: usize) -> f64 {
    let m1 = mean(density, n);
    let m2 = second_moment(density, n);
    m2 - m1 * m1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_uniform_mean() {
        let d = Density::new(|_x| 1.0, 0.0, 1.0);
        let m = mean(&d, 10000);
        assert!((m - 0.5).abs() < 1e-4, "E[X] = {}", m);
    }

    #[test]
    fn test_triangular_density() {
        let d = Density::new(|x| 2.0 * x, 0.0, 1.0);
        let m = mean(&d, 10000);
        let v = variance(&d, 10000);
        assert!((m - 2.0 / 3.0).abs() < 1e-4, "E[X] = {}", m);
        assert!((v - 1.0 / 18.0).abs() < 1e-3, "Var = {}", v);
    }

    #[test]
    fn test_exponential_mean() {
        let lambda = 2.0;
        let d = Density::new(
            move |x: f64| lambda * (-lambda * x).exp(),
            0.0,
            f64::INFINITY,
        );
        let m = mean(&d, 50000);
        let v = variance(&d, 50000);
        assert!((m - 0.5).abs() < 0.01, "E[X] = {}", m);
        assert!((v - 0.25).abs() < 0.02, "Var = {}", v);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__expectation.rs
