// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l002_2__gelfand.rs bytes=9237 sha256=877b85bcaa155069bab4358601f12c1e95370f71e5110e6cff6b335b42f89d9c
//! --- yaml
//! title: gelfand
//! file_name: gelfand.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Gelfand Triple (Rigged Hilbert Space)
//! substrate: Rust
//! version: 1
//! ---
//! # L002_2 — Gelfand Triple (Rigged Hilbert Space)
//!
//! Φ ⊂ H ⊂ Φ'
//!
//! The three-layer tower of function spaces:
//!
//! | Layer | Space              | Norm    | Contains           |
//! |-------|--------------------|---------|--------------------|
//! | Φ     | Schwartz S(ℝ)     | ℓ^∞(k)  | smooth, fast decay |
//! | H     | Hilbert L²(ℝ)     | ℓ²      | square-integrable  |
//! | Φ'    | Distributions S'(ℝ)| —       | Dirac delta, etc.  |
//!
//! Why this structure exists: certain objects (Dirac delta, plane waves,
//! position eigenstates |x⟩) are NOT in L². They live in Φ'. But they
//! ACT on test functions in Φ via the pairing ⟨T, φ⟩ = T(φ).
//!
//! This Lambda provides:
//!   - Test functions (Gaussians as prototypical Schwartz functions)
//!   - Distributions (functionals on test functions)
//!   - The pairing ⟨T, φ⟩ that connects Φ' to Φ
//!   - Dirac delta as the canonical distribution
//!
//! Tower bridges:
//!   down → l002_1 (inner product lives in the H layer)
//!          l009 (complex: wavefunctions are complex-valued)
//!   up   → quantum mechanics (position eigenstates are distributions)
//!          l028 (cohomology: distributions appear in de Rham theory)
//!   lateral → l016_1 (expectation: E_μ is a distribution acting on observables)

use std::f64::consts::PI;

// ─── Layer Φ: Test Functions ───

/// A Schwartz test function: smooth, rapidly decreasing at infinity.
/// Represented as a callable + its L² norm for normalization.
pub struct TestFunction<F> {
    /// The test function φ: ℝ → ℝ.
    pub phi: F,
}

impl<F: Fn(f64) -> f64> TestFunction<F> {
    pub fn new(phi: F) -> Self {
        Self { phi }
    }

    /// Evaluate φ(x).
    pub fn eval(&self, x: f64) -> f64 {
        (self.phi)(x)
    }
}

/// Gaussian test function: φ(x) = exp(-αx²).
/// The prototypical Schwartz function. Every Schwartz function can be
/// approximated by linear combinations of these.
pub fn gaussian_test(alpha: f64) -> TestFunction<impl Fn(f64) -> f64> {
    TestFunction::new(move |x: f64| (-alpha * x * x).exp())
}

/// Normalized Gaussian: (α/π)^{1/4} exp(-αx²/2).
/// This IS a wavefunction (lives in H ∩ Φ).
pub fn gaussian_wavefunction(alpha: f64) -> TestFunction<impl Fn(f64) -> f64> {
    let norm = (alpha / PI).powf(0.25);
    TestFunction::new(move |x: f64| norm * (-alpha * x * x / 2.0).exp())
}

// ─── Layer Φ': Distributions ───

/// A distribution T ∈ Φ': a continuous linear functional on test functions.
///
/// T: Φ → ℝ (or ℂ), defined by the pairing ⟨T, φ⟩.
///
/// Regular distributions come from L¹_loc functions:
///   ⟨T_f, φ⟩ = ∫ f(x) φ(x) dx
///
/// Singular distributions (Dirac delta) have no representing function.
pub enum Distribution {
    /// Regular distribution: defined by an L¹_loc function.
    /// ⟨T_f, φ⟩ = ∫ f(x) φ(x) dx
    Regular {
        /// Truncated integration bounds for numerical evaluation.
        bounds: (f64, f64),
        /// Number of quadrature points.
        n_quad: usize,
    },

    /// Dirac delta centered at x₀.
    /// ⟨δ_{x₀}, φ⟩ = φ(x₀)
    DiracDelta { center: f64 },

    /// Derivative of Dirac delta: ⟨δ'_{x₀}, φ⟩ = -φ'(x₀).
    DiracDerivative { center: f64 },
}

/// The pairing ⟨T, φ⟩: distribution T acting on test function φ.
///
/// This is the fundamental operation of the Gelfand triple.
/// It generalizes both the inner product and the expectation.
pub fn pairing<F, G>(dist: &Distribution, phi: &TestFunction<F>, f: Option<G>) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    match dist {
        Distribution::DiracDelta { center } => {
            // ⟨δ_{x₀}, φ⟩ = φ(x₀)
            phi.eval(*center)
        }
        Distribution::DiracDerivative { center } => {
            // ⟨δ'_{x₀}, φ⟩ = -φ'(x₀) via finite difference
            let h = 1e-8;
            let x0 = *center;
            -(phi.eval(x0 + h) - phi.eval(x0 - h)) / (2.0 * h)
        }
        Distribution::Regular { bounds, n_quad } => {
            // ⟨T_f, φ⟩ = ∫ f(x) φ(x) dx
            let f = f.expect("Regular distribution requires an L¹_loc function f");
            let (a, b) = *bounds;
            let n = *n_quad;
            let step = (b - a) / n as f64;
            let integrand = |x: f64| f(x) * phi.eval(x);
            let mut sum = 0.5 * (integrand(a) + integrand(b));
            for i in 1..n {
                let x = a + i as f64 * step;
                sum += integrand(x);
            }
            sum * step
        }
    }
}

/// Convenience: Dirac delta at x₀.
pub fn dirac_delta(x0: f64) -> Distribution {
    Distribution::DiracDelta { center: x0 }
}

/// Convenience: derivative of Dirac delta at x₀.
pub fn dirac_derivative(x0: f64) -> Distribution {
    Distribution::DiracDerivative { center: x0 }
}

/// Convenience: regular distribution from function f on [a,b].
pub fn regular_distribution(a: f64, b: f64, n: usize) -> Distribution {
    Distribution::Regular {
        bounds: (a, b),
        n_quad: n,
    }
}

// ─── The Triple Itself ───

/// The three norms that characterize the Gelfand triple layers.
///
/// Φ functions satisfy ALL three (they're the "nicest" functions).
/// H functions satisfy ℓ² only.
/// Φ' elements may satisfy none — they're defined by their action on Φ.
pub fn l1_norm<F: Fn(f64) -> f64>(f: &F, a: f64, b: f64, n: usize) -> f64 {
    let h = (b - a) / n as f64;
    let mut sum = 0.5 * (f(a).abs() + f(b).abs());
    for i in 1..n {
        sum += f(a + i as f64 * h).abs();
    }
    sum * h
}

pub fn l2_norm<F: Fn(f64) -> f64>(f: &F, a: f64, b: f64, n: usize) -> f64 {
    let h = (b - a) / n as f64;
    let mut sum = 0.5 * (f(a).powi(2) + f(b).powi(2));
    for i in 1..n {
        let x = a + i as f64 * h;
        sum += f(x).powi(2);
    }
    (sum * h).sqrt()
}

/// Check if a function is "Schwartz-like": decays faster than any polynomial.
/// Tests |f(x)| < C/|x|^k at the bounds for increasing k.
pub fn is_rapidly_decreasing<F: Fn(f64) -> f64>(f: &F, test_point: f64, k_max: u32) -> bool {
    let fx = f(test_point).abs();
    if fx < 1e-15 {
        return true;
    }
    for k in 1..=k_max {
        let poly_bound = test_point.abs().powi(-(k as i32));
        if fx > poly_bound {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dirac_delta_sifting() {
        // ⟨δ₀, φ⟩ = φ(0) = 1 for φ = exp(-x²)
        let phi = gaussian_test(1.0);
        let delta = dirac_delta(0.0);
        assert!((pairing::<_, fn(f64) -> f64>(&delta, &phi, None) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_dirac_at_point() {
        // ⟨δ₃, φ⟩ = φ(3) = exp(-9)
        let phi = gaussian_test(1.0);
        let delta = dirac_delta(3.0);
        let expected = (-9.0_f64).exp();
        assert!((pairing::<_, fn(f64) -> f64>(&delta, &phi, None) - expected).abs() < 1e-10);
    }

    #[test]
    fn test_dirac_derivative() {
        // ⟨δ'₀, φ⟩ = -φ'(0) = 0 for φ = exp(-x²) (symmetric → φ'(0) = 0)
        let phi = gaussian_test(1.0);
        let delta_prime = dirac_derivative(0.0);
        assert!(pairing::<_, fn(f64) -> f64>(&delta_prime, &phi, None).abs() < 1e-6);
    }

    #[test]
    fn test_regular_distribution() {
        // Regular dist f(x)=1 on [0,1]: ⟨T_1, φ⟩ = ∫₀¹ φ(x) dx
        let phi = TestFunction::new(|x: f64| x * x); // φ = x²
        let dist = regular_distribution(0.0, 1.0, 10000);
        let result = pairing(&dist, &phi, Some(|_x: f64| 1.0));
        // ∫₀¹ x² dx = 1/3
        assert!((result - 1.0 / 3.0).abs() < 1e-4, "got {}", result);
    }

    #[test]
    fn test_gaussian_is_rapidly_decreasing() {
        let phi = |x: f64| (-x * x).exp();
        assert!(is_rapidly_decreasing(&phi, 10.0, 5));
        assert!(is_rapidly_decreasing(&phi, 20.0, 10));
    }

    #[test]
    fn test_polynomial_is_not_rapidly_decreasing() {
        let p = |x: f64| 1.0 / (1.0 + x * x); // 1/(1+x²) — rational, not Schwartz
                                              // At x=100: 1/10001 ≈ 1e-4, but 100^{-3} = 1e-6
                                              // So it decays, but not faster than ALL polynomials
        assert!(!is_rapidly_decreasing(&p, 100.0, 5));
    }

    #[test]
    fn test_l2_norm_of_gaussian() {
        // ‖exp(-x²)‖₂ = (π/2)^{1/4} ≈ 1.0540
        let phi = |x: f64| (-x * x).exp();
        let norm = l2_norm(&phi, -10.0, 10.0, 10000);
        let expected = (PI / 2.0).powf(0.25);
        assert!((norm - expected).abs() < 1e-3, "got {}", norm);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l002_2__gelfand.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__gelfand.rs bytes=4851 sha256=138968fcc782511979b5fe3433b1de89bc6891a8c39ce83bdf0aa6771973ae50

use std::f64::consts::PI;

pub struct TestFunction<F> {
    pub phi: F,
}

impl<F: Fn(f64) -> f64> TestFunction<F> {
    pub fn new(phi: F) -> Self {
        Self { phi }
    }

    pub fn eval(&self, x: f64) -> f64 {
        (self.phi)(x)
    }
}

pub fn gaussian_test(alpha: f64) -> TestFunction<impl Fn(f64) -> f64> {
    TestFunction::new(move |x: f64| (-alpha * x * x).exp())
}

pub fn gaussian_wavefunction(alpha: f64) -> TestFunction<impl Fn(f64) -> f64> {
    let norm = (alpha / PI).powf(0.25);
    TestFunction::new(move |x: f64| norm * (-alpha * x * x / 2.0).exp())
}

pub enum Distribution {
    Regular {
        bounds: (f64, f64),
        n_quad: usize,
    },

    DiracDelta { center: f64 },

    DiracDerivative { center: f64 },
}

pub fn pairing<F, G>(dist: &Distribution, phi: &TestFunction<F>, f: Option<G>) -> f64
where
    F: Fn(f64) -> f64,
    G: Fn(f64) -> f64,
{
    match dist {
        Distribution::DiracDelta { center } => {
            phi.eval(*center)
        }
        Distribution::DiracDerivative { center } => {
            let h = 1e-8;
            let x0 = *center;
            -(phi.eval(x0 + h) - phi.eval(x0 - h)) / (2.0 * h)
        }
        Distribution::Regular { bounds, n_quad } => {
            let f = f.expect("Regular distribution requires an L¹_loc function f");
            let (a, b) = *bounds;
            let n = *n_quad;
            let step = (b - a) / n as f64;
            let integrand = |x: f64| f(x) * phi.eval(x);
            let mut sum = 0.5 * (integrand(a) + integrand(b));
            for i in 1..n {
                let x = a + i as f64 * step;
                sum += integrand(x);
            }
            sum * step
        }
    }
}

pub fn dirac_delta(x0: f64) -> Distribution {
    Distribution::DiracDelta { center: x0 }
}

pub fn dirac_derivative(x0: f64) -> Distribution {
    Distribution::DiracDerivative { center: x0 }
}

pub fn regular_distribution(a: f64, b: f64, n: usize) -> Distribution {
    Distribution::Regular {
        bounds: (a, b),
        n_quad: n,
    }
}

pub fn l1_norm<F: Fn(f64) -> f64>(f: &F, a: f64, b: f64, n: usize) -> f64 {
    let h = (b - a) / n as f64;
    let mut sum = 0.5 * (f(a).abs() + f(b).abs());
    for i in 1..n {
        sum += f(a + i as f64 * h).abs();
    }
    sum * h
}

pub fn l2_norm<F: Fn(f64) -> f64>(f: &F, a: f64, b: f64, n: usize) -> f64 {
    let h = (b - a) / n as f64;
    let mut sum = 0.5 * (f(a).powi(2) + f(b).powi(2));
    for i in 1..n {
        let x = a + i as f64 * h;
        sum += f(x).powi(2);
    }
    (sum * h).sqrt()
}

pub fn is_rapidly_decreasing<F: Fn(f64) -> f64>(f: &F, test_point: f64, k_max: u32) -> bool {
    let fx = f(test_point).abs();
    if fx < 1e-15 {
        return true;
    }
    for k in 1..=k_max {
        let poly_bound = test_point.abs().powi(-(k as i32));
        if fx > poly_bound {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dirac_delta_sifting() {
        let phi = gaussian_test(1.0);
        let delta = dirac_delta(0.0);
        assert!((pairing::<_, fn(f64) -> f64>(&delta, &phi, None) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_dirac_at_point() {
        let phi = gaussian_test(1.0);
        let delta = dirac_delta(3.0);
        let expected = (-9.0_f64).exp();
        assert!((pairing::<_, fn(f64) -> f64>(&delta, &phi, None) - expected).abs() < 1e-10);
    }

    #[test]
    fn test_dirac_derivative() {
        let phi = gaussian_test(1.0);
        let delta_prime = dirac_derivative(0.0);
        assert!(pairing::<_, fn(f64) -> f64>(&delta_prime, &phi, None).abs() < 1e-6);
    }

    #[test]
    fn test_regular_distribution() {
        let phi = TestFunction::new(|x: f64| x * x); // φ = x²
        let dist = regular_distribution(0.0, 1.0, 10000);
        let result = pairing(&dist, &phi, Some(|_x: f64| 1.0));
        assert!((result - 1.0 / 3.0).abs() < 1e-4, "got {}", result);
    }

    #[test]
    fn test_gaussian_is_rapidly_decreasing() {
        let phi = |x: f64| (-x * x).exp();
        assert!(is_rapidly_decreasing(&phi, 10.0, 5));
        assert!(is_rapidly_decreasing(&phi, 20.0, 10));
    }

    #[test]
    fn test_polynomial_is_not_rapidly_decreasing() {
        let p = |x: f64| 1.0 / (1.0 + x * x); // 1/(1+x²) — rational, not Schwartz
        assert!(!is_rapidly_decreasing(&p, 100.0, 5));
    }

    #[test]
    fn test_l2_norm_of_gaussian() {
        let phi = |x: f64| (-x * x).exp();
        let norm = l2_norm(&phi, -10.0, 10.0, 10000);
        let expected = (PI / 2.0).powf(0.25);
        assert!((norm - expected).abs() < 1e-3, "got {}", norm);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__gelfand.rs
