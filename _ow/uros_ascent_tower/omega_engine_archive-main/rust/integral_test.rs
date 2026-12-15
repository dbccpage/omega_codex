// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__integral_test.rs bytes=11247 sha256=bbb97e4297c2f5ecb810e95fd1b2eb1d2e6b985040dfa7cb3e3ed577a2c16a23
// ═══════════════════════════════════════════════════════════════════
// Integral Test Certificate — Convergence Certifier for Series
// ═══════════════════════════════════════════════════════════════════
//
// Compiled from: L002 (l002_integral_test.atp)
//
// Certifies convergence of a series Σ f(n) by the integral test:
//   - f is eventually monotone decreasing on [n0, ∞)
//   - f is eventually non-negative on [n0, ∞)
//   - ∫_{n0}^{∞} f(x) dx is finite
//
// This is a CERTIFICATE MODULE, not a symbolic category engine.
// Rust certifies instances and known closed-form families.
// Lean owns the universal theorem.
//
// BOUNDARY:
//   proof:   integral test theorem (Lean-side)
//   certify: finite sampled monotonicity / nonnegativity, closed-form
//            integral bound for known families (this module)
//   observe: numerical partial sums (diagnostic only)

// ============================================================================
// Core types
// ============================================================================

/// Certificate emitted by the integral test checker.
///
/// Documents the specific evidence that a series converges or diverges
/// under the integral test conditions.
#[derive(Debug, Clone, PartialEq)]
pub struct IntegralTestCertificate {
    /// Start index of the tail where conditions were checked.
    pub n0: usize,
    /// Upper bound on ∫_{n0}^{∞} f(x) dx, if finite.
    pub integral_bound: f64,
    /// Whether f(n+1) ≤ f(n) + eps held for all sampled n ≥ n0.
    pub monotone_tail_checked: bool,
    /// Whether f(n) ≥ -eps held for all sampled n ≥ n0.
    pub nonnegative_tail_checked: bool,
    /// Final verdict: converges iff all conditions are met.
    pub converges: bool,
}

/// A real-valued function that can be evaluated at any point.
///
/// Implementors represent continuous functions f: ℝ → ℝ.
/// The integral test requires f to be continuous on [n0, ∞),
/// but continuity is not enforced at the type level.
pub trait RealFunction {
    fn eval(&self, x: f64) -> f64;
}

// ============================================================================
// Integral test checker
// ============================================================================

/// Check the integral test conditions by finite sampling.
///
/// Samples `f` at integer points from `n0` to `n0 + sample_count - 1` and
/// verifies:
///   1. Monotone tail: f(n+1) ≤ f(n) + eps for all sampled n
///   2. Non-negative tail: f(n) ≥ -eps for all sampled n
///   3. Integral bound: `integral_bound` is finite
///
/// `eps`: tolerance for floating-point comparisons.
///
/// Returns a certificate. The `converges` field is `true` only if
/// ALL three conditions are satisfied.
pub fn check_integral_test<F: RealFunction>(
    f: &F,
    n0: usize,
    sample_count: usize,
    integral_bound: f64,
    eps: f64,
) -> IntegralTestCertificate {
    let mut mono = true;
    let mut nonneg = true;

    for k in n0..(n0 + sample_count) {
        let x = k as f64;
        let fx = f.eval(x);
        let fx1 = f.eval(x + 1.0);

        if fx < -eps {
            nonneg = false;
        }
        if fx1 > fx + eps {
            mono = false;
        }
    }

    IntegralTestCertificate {
        n0,
        integral_bound,
        monotone_tail_checked: mono,
        nonnegative_tail_checked: nonneg,
        converges: mono && nonneg && integral_bound.is_finite(),
    }
}

// ============================================================================
// Known families: p-series
// ============================================================================

/// The p-series f(x) = x^{-p}.
///
/// Convergence: Σ n^{-p} converges iff p > 1.
/// This is the prototypical integral test example.
#[derive(Debug, Clone)]
pub struct PSeries {
    pub p: f64,
}

impl RealFunction for PSeries {
    fn eval(&self, x: f64) -> f64 {
        if x <= 0.0 {
            f64::INFINITY // undefined for x ≤ 0
        } else {
            x.powf(-self.p)
        }
    }
}

/// Closed-form integral bound for the p-series starting at n0.
///
/// ∫_{n0}^{∞} x^{-p} dx = n0^{1-p} / (p-1)  when p > 1.
///
/// Returns `None` when p ≤ 1 (integral diverges).
pub fn p_series_integral_bound(p: f64, n0: usize) -> Option<f64> {
    if p <= 1.0 || n0 == 0 {
        None
    } else {
        let n = n0 as f64;
        Some(n.powf(1.0 - p) / (p - 1.0))
    }
}

/// Convenience: check convergence of a p-series via integral test.
pub fn certify_p_series(p: f64, n0: usize, sample_count: usize) -> IntegralTestCertificate {
    let f = PSeries { p };
    let bound = p_series_integral_bound(p, n0).unwrap_or(f64::INFINITY);
    check_integral_test(&f, n0, sample_count, bound, 1e-12)
}

// ============================================================================
// Known families: exponential decay
// ============================================================================

/// Exponential decay: f(x) = e^{-αx} for α > 0.
///
/// Always converges for α > 0.
/// ∫_{n0}^{∞} e^{-αx} dx = e^{-αn0} / α.
#[derive(Debug, Clone)]
pub struct ExponentialDecay {
    pub alpha: f64,
}

impl RealFunction for ExponentialDecay {
    fn eval(&self, x: f64) -> f64 {
        (-self.alpha * x).exp()
    }
}

/// Closed-form integral bound for exponential decay.
pub fn exponential_integral_bound(alpha: f64, n0: usize) -> Option<f64> {
    if alpha <= 0.0 {
        None
    } else {
        Some((-alpha * n0 as f64).exp() / alpha)
    }
}

// ============================================================================
// Observational partial sum diagnostic
// ============================================================================

/// Compute the partial sum Σ_{n=n0}^{n0+count-1} f(n).
///
/// This is diagnostic only — it does NOT certify convergence.
/// Use `check_integral_test` for certification.
pub fn partial_sum<F: RealFunction>(f: &F, n0: usize, count: usize) -> f64 {
    (n0..(n0 + count)).map(|k| f.eval(k as f64)).sum()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // ── p-series convergence ──

    #[test]
    fn p_series_converges_for_p_gt_1() {
        let cert = certify_p_series(2.0, 1, 100);

        assert!(cert.converges);
        assert!(cert.monotone_tail_checked);
        assert!(cert.nonnegative_tail_checked);
        assert!(cert.integral_bound.is_finite());
    }

    #[test]
    fn p_series_diverges_for_p_eq_1() {
        let cert = certify_p_series(1.0, 1, 100);

        assert!(!cert.converges, "harmonic series diverges");
        assert!(cert.integral_bound.is_infinite());
    }

    #[test]
    fn p_series_diverges_for_p_lt_1() {
        let cert = certify_p_series(0.5, 1, 100);

        assert!(!cert.converges);
    }

    #[test]
    fn p_series_integral_bound_p2_n1() {
        let bound = p_series_integral_bound(2.0, 1).unwrap();
        // ∫_1^∞ x^{-2} dx = 1
        assert!((bound - 1.0).abs() < 1e-12);
    }

    #[test]
    fn p_series_integral_bound_p3_n1() {
        let bound = p_series_integral_bound(3.0, 1).unwrap();
        // ∫_1^∞ x^{-3} dx = 1/2
        assert!((bound - 0.5).abs() < 1e-12);
    }

    #[test]
    fn p_series_integral_bound_returns_none_for_p_le_1() {
        assert!(p_series_integral_bound(1.0, 1).is_none());
        assert!(p_series_integral_bound(0.5, 1).is_none());
        assert!(p_series_integral_bound(-1.0, 1).is_none());
    }

    // ── Exponential decay ──

    #[test]
    fn exponential_decay_converges() {
        let f = ExponentialDecay { alpha: 1.0 };
        let bound = exponential_integral_bound(1.0, 1).unwrap();
        let cert = check_integral_test(&f, 1, 100, bound, 1e-12);

        assert!(cert.converges);
        assert!(cert.monotone_tail_checked);
        assert!(cert.nonnegative_tail_checked);
    }

    #[test]
    fn exponential_integral_bound_alpha_negative_returns_none() {
        assert!(exponential_integral_bound(-1.0, 1).is_none());
    }

    // ── Custom function ──

    struct OscillatingFunction;

    impl RealFunction for OscillatingFunction {
        fn eval(&self, x: f64) -> f64 {
            (-x).exp() * (x * 10.0).sin() // e^{-x} sin(10x)
        }
    }

    #[test]
    fn oscillating_function_fails_nonnegativity() {
        let f = OscillatingFunction;
        let cert = check_integral_test(&f, 1, 100, 1.0, 1e-12);

        // sin oscillates → goes negative → nonneg check fails
        assert!(!cert.nonnegative_tail_checked);
        assert!(
            !cert.converges,
            "oscillating function doesn't pass integral test"
        );
    }

    struct IncreasingFunction;

    impl RealFunction for IncreasingFunction {
        fn eval(&self, x: f64) -> f64 {
            x // f(x) = x, increasing
        }
    }

    #[test]
    fn increasing_function_fails_monotonicity() {
        let f = IncreasingFunction;
        let cert = check_integral_test(&f, 1, 100, f64::INFINITY, 1e-12);

        assert!(!cert.monotone_tail_checked);
        assert!(!cert.converges);
    }

    // ── Partial sum diagnostic ──

    #[test]
    fn partial_sum_of_p2_approaches_pi_squared_over_6() {
        let f = PSeries { p: 2.0 };
        let s = partial_sum(&f, 1, 10_000);

        // ζ(2) = π²/6 ≈ 1.6449340668
        let zeta2 = std::f64::consts::PI.powi(2) / 6.0;
        assert!((s - zeta2).abs() < 0.001, "s={s}, ζ(2)={zeta2}");
    }

    #[test]
    fn partial_sum_of_harmonic_exceeds_ln_n() {
        let f = PSeries { p: 1.0 };
        let n = 1000;
        let s = partial_sum(&f, 1, n);
        let ln_n = (n as f64).ln();

        assert!(s > ln_n, "H_n > ln(n): s={s}, ln(n)={ln_n}");
    }

    // ── Edge cases ──

    #[test]
    fn zero_sample_count_produces_trivially_passing_cert() {
        let f = PSeries { p: 2.0 };
        let cert = check_integral_test(&f, 1, 0, 1.0, 1e-12);

        // No samples checked → both checks trivially true
        assert!(cert.monotone_tail_checked);
        assert!(cert.nonnegative_tail_checked);
        assert!(cert.converges);
    }

    #[test]
    fn certificate_is_not_a_proof() {
        // Structural test: the certificate documents sampled evidence.
        // It does NOT constitute a proof of convergence.
        // Lean owns the universal theorem.
        let cert = certify_p_series(2.0, 1, 10);
        assert!(cert.converges);
        assert_eq!(cert.n0, 1);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__homological__integral_test.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__integral_test.rs bytes=2505 sha256=0b13201674d477609cc8c2066bfe5dab7dd2ea52061783c50f4328e7631dbe00
use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

/// An input sequence for the integral test, representing sampled function
/// values or coefficients of a series `{a_0, a_1, a_2, ...}`.
///
/// ## BaseType contract
/// Pure data — no computation, no conversion logic.
#[derive(Debug, Clone, PartialEq)]
pub struct IntegralTestInput {
    pub values: Vec<f64>,
}
impl Sealed for IntegralTestInput {}
impl BaseType for IntegralTestInput {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

/// The bounding result of an integral-based convergence test.
///
/// ## BaseType contract
/// Pure data — carries the integral approximation and computed
/// bounding box `[lower_bound, upper_bound]`.
#[derive(Debug, Clone, PartialEq)]
pub struct IntegralTestResult {
    /// The finite window integral approximation
    pub integral_approx: f64,
    /// Absolute lower bound on the partial sums (if provable)
    pub lower_bound: Option<f64>,
    /// Absolute upper bound on the partial sums (if provable)
    pub upper_bound: Option<f64>,
}
impl Sealed for IntegralTestResult {}
impl BaseType for IntegralTestResult {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__integral_test.rs
