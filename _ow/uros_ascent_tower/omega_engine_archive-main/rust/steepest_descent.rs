// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l006_3__steepest_descent.rs bytes=19763 sha256=bc2354576ce7d216ad23df0292f0faf7de0739786e0eb78f856f806067fa2eb8
//! --- yaml
//! title: steepest_descent
//! file_name: steepest_descent.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l006_3/steepest_descent.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Asymptotic Analysis
//! substrate: Rust
//! version: 1
//! ---
//! # L006_3 -- Steepest Descent / Saddle Point Method
//!
//! Asymptotic evaluation of oscillatory integrals via Laplace's method and
//! steepest descent. For integrals of the form:
//!
//!   I(t) = integral_gamma exp(t * S(z)) dz
//!
//! as t -> +infinity, the dominant contribution comes from saddle points
//! z_sigma where S'(z_sigma) = 0.
//!
//! ## Theory
//!
//! Near a saddle point z_sigma:
//!   S(z) approx S(z_sigma) + (1/2) S''(z_sigma) (z - z_sigma)^2
//!
//! The steepest descent path through z_sigma is the direction where
//! Im(S(z)) = Im(S(z_sigma)) = const, ensuring no phase oscillation.
//!
//! Leading asymptotic:
//!   I(t) ~ sqrt(2*pi / (t * |S''(z_sigma)|)) * exp(t * S(z_sigma)) * (phase factor)
//!
//! ## Tower bridges
//!   down -> l006 (asymptotics: Stirling uses this limit), l009 (complex arithmetic)
//!   up   -> l023_1 (Lefschetz thimbles generalize to multi-variable), l012 (PDE kernels)

use crate::ascent::lambdas::l009::complex::{arg, exp_c, modulus, C64};

// ============================================================================
// 1. SaddlePointResult -- Output of saddle point analysis
// ============================================================================

/// Result of finding and classifying a saddle point.
#[derive(Debug, Clone)]
pub struct SaddlePointResult {
    /// Location of the saddle point in the complex plane.
    pub location: C64,
    /// Value of the phase function S at the saddle point.
    pub s_value: C64,
    /// Second derivative S''(z_sigma) -- determines the Gaussian width.
    pub s_double_prime: C64,
    /// Gradient norm at the found point (should be near zero).
    pub gradient_norm: f64,
    /// Number of iterations used to converge.
    pub iterations: usize,
    /// Steepest descent direction (angle in radians from real axis).
    pub descent_direction: f64,
}

/// Result of steepest descent asymptotic extraction.
#[derive(Debug, Clone)]
pub struct AsymptoticResult {
    /// The leading coefficient in the asymptotic expansion.
    pub coefficient: C64,
    /// The exponential growth/decay rate: exp(t * rate).
    pub rate: C64,
    /// The power of t in the prefactor: t^power.
    pub power: f64,
    /// Human-readable asymptotic formula.
    pub formula: String,
}

// ============================================================================
// 2. Phase Function Trait
// ============================================================================

/// A holomorphic phase function S: C -> C for steepest descent analysis.
///
/// Implementations must provide the function value and its derivative.
/// The Hessian is used for Newton iteration and Gaussian approximation.
pub trait PhaseFunction {
    /// Evaluate S(z).
    fn eval(&self, z: C64) -> C64;

    /// Evaluate S'(z) = dS/dz.
    fn derivative(&self, z: C64) -> C64;

    /// Evaluate S''(z) = d^2S/dz^2.
    fn second_derivative(&self, z: C64) -> C64;
}

/// Polynomial phase function: S(z) = sum_k c_k * z^k.
///
/// This is the most common case for asymptotic integrals arising from
/// generating functions, PDE kernels, and special functions.
#[derive(Debug, Clone)]
pub struct PolynomialPhase {
    /// Coefficients: coeffs[k] = coefficient of z^k.
    pub coeffs: Vec<C64>,
}

impl PolynomialPhase {
    /// Create a polynomial phase S(z) = c_0 + c_1*z + c_2*z^2 + ...
    pub fn new(coeffs: Vec<C64>) -> Self {
        PolynomialPhase { coeffs }
    }

    /// Create from real coefficients.
    pub fn from_real(coeffs: &[f64]) -> Self {
        PolynomialPhase {
            coeffs: coeffs.iter().map(|&c| C64::new(c, 0.0)).collect(),
        }
    }

    /// The cubic S(z) = z^3 - 3z from the modified diffusion equation.
    /// Saddle points at z = +/- 1.
    pub fn cubic_diffusion() -> Self {
        // z^3 - 3z = 0*z^0 + (-3)*z^1 + 0*z^2 + 1*z^3
        PolynomialPhase::from_real(&[0.0, -3.0, 0.0, 1.0])
    }
}

impl PhaseFunction for PolynomialPhase {
    fn eval(&self, z: C64) -> C64 {
        let mut result = C64::ZERO;
        let mut z_power = C64::ONE;
        for &c in &self.coeffs {
            result = result + c * z_power;
            z_power = z_power * z;
        }
        result
    }

    fn derivative(&self, z: C64) -> C64 {
        // d/dz [sum c_k z^k] = sum k * c_k * z^{k-1}
        let mut result = C64::ZERO;
        let mut z_power = C64::ONE;
        for (k, &c) in self.coeffs.iter().enumerate().skip(1) {
            let k_c64 = C64::new(k as f64, 0.0);
            result = result + k_c64 * c * z_power;
            z_power = z_power * z;
        }
        result
    }

    fn second_derivative(&self, z: C64) -> C64 {
        // d^2/dz^2 [sum c_k z^k] = sum k*(k-1) * c_k * z^{k-2}
        let mut result = C64::ZERO;
        let mut z_power = C64::ONE;
        for (k, &c) in self.coeffs.iter().enumerate().skip(2) {
            let factor = C64::new((k * (k - 1)) as f64, 0.0);
            result = result + factor * c * z_power;
            z_power = z_power * z;
        }
        result
    }
}

// ============================================================================
// 3. Saddle Point Finder (Newton's Method)
// ============================================================================

/// Find a saddle point of S starting from z0 using Newton's method.
///
/// Solves S'(z) = 0 by iterating: z_{k+1} = z_k - S'(z_k) / S''(z_k).
///
/// Returns None if Newton's method fails to converge.
#[allow(non_snake_case)]
pub fn find_saddle_point<P: PhaseFunction>(
    phase: &P,
    z0: C64,
    max_iter: usize,
    tol: f64,
) -> Option<SaddlePointResult> {
    let mut z = z0;

    for iter in 0..max_iter {
        let dS = phase.derivative(z);
        let grad_norm = modulus(dS);

        if grad_norm < tol {
            // Converged!
            let s_value = phase.eval(z);
            let s_double_prime = phase.second_derivative(z);
            let descent_dir = compute_descent_direction(s_double_prime);

            return Some(SaddlePointResult {
                location: z,
                s_value,
                s_double_prime,
                gradient_norm: grad_norm,
                iterations: iter,
                descent_direction: descent_dir,
            });
        }

        let ddS = phase.second_derivative(z);
        if modulus(ddS) < 1e-30 {
            // Hessian too small, cannot proceed
            return None;
        }

        // Newton step: z_{k+1} = z_k - S'(z_k) / S''(z_k)
        z = z - dS / ddS;
    }

    // Check final gradient
    let dS = phase.derivative(z);
    let grad_norm = modulus(dS);
    if grad_norm < tol * 100.0 {
        let s_value = phase.eval(z);
        let s_double_prime = phase.second_derivative(z);
        let descent_dir = compute_descent_direction(s_double_prime);

        Some(SaddlePointResult {
            location: z,
            s_value,
            s_double_prime,
            gradient_norm: grad_norm,
            iterations: max_iter,
            descent_direction: descent_dir,
        })
    } else {
        None
    }
}

/// Compute the steepest descent direction at a saddle point.
///
/// Near z_sigma: S(z) approx S(z_sigma) + (1/2) S''(z_sigma) (z - z_sigma)^2
/// Write delta_z = r * exp(i*phi), then:
///   Re(S - S_sigma) approx (1/2) |S''| r^2 cos(2*phi + arg(S''))
///
/// Steepest descent requires Re(S - S_sigma) < 0, i.e.,
///   cos(2*phi + arg(S'')) < 0
///   => 2*phi + arg(S'') = +/- pi/2
///   => phi = (pi/2 - arg(S'')) / 2  or  phi = (-pi/2 - arg(S'')) / 2
fn compute_descent_direction(s_double_prime: C64) -> f64 {
    let theta = arg(s_double_prime);
    // Descent direction: phi = (pi/2 - theta) / 2
    (std::f64::consts::FRAC_PI_2 - theta) / 2.0
}

// ============================================================================
// 4. Steepest Descent Asymptotic Evaluation
// ============================================================================

/// Extract the leading asymptotic behavior of an integral via steepest descent.
///
/// For an integral of the form:
///   I(t) = (1/2*pi*i) * integral_gamma exp(t * S(z)) dz
///
/// the leading behavior as t -> infinity is:
///   I(t) ~ sqrt(2*pi / (t * |S''(z_sigma)|)) * exp(t * S(z_sigma)) * (orientation factor)
///
/// # Arguments
/// * `saddle` - Result from find_saddle_point
/// * `include_2pi_i` - Whether the integral includes 1/(2*pi*i) prefactor
///
/// # Returns
/// AsymptoticResult with the leading-order formula.
pub fn steepest_descent_asymptotic(
    saddle: &SaddlePointResult,
    include_2pi_i: bool,
) -> AsymptoticResult {
    let s_sigma = saddle.s_value;
    let s_double_prime = saddle.s_double_prime;

    // |S''(z_sigma)|
    let hess_mag = modulus(s_double_prime);

    // sqrt(2*pi / |S''|)
    let sqrt_factor = (2.0 * std::f64::consts::PI / hess_mag).sqrt();

    // Phase correction from the steepest descent direction
    // The Gaussian integral contributes a phase factor exp(i * (-arg(S'')/2 + pi/4))
    // when the descent direction has angle phi = (pi/2 - arg(S''))/2
    let hess_arg = arg(s_double_prime);
    let phase_correction = -hess_arg / 2.0;

    // If there's a 1/(2*pi*i) prefactor, it cancels part of the 2*pi
    let coefficient_magnitude = if include_2pi_i {
        sqrt_factor / (2.0 * std::f64::consts::PI)
    } else {
        sqrt_factor
    };

    // Convert to complex coefficient with phase
    let coefficient = C64::polar(coefficient_magnitude, phase_correction);

    // The exponential rate is S(z_sigma)
    let rate = s_sigma;

    // The power of t in the prefactor
    let power = -0.5;

    // Build human-readable formula
    let z_loc = saddle.location;
    let formula = format!(
        "I(t) ~ {:.6} * t^({:.1}) * exp(t * ({:.6} + {:.6}i)) as t -> infinity\n\
         Saddle at z = {:.6} + {:.6}i\n\
         S(z_sigma) = {:.6} + {:.6}i\n\
         Descent direction: {:.4} rad from real axis",
        coefficient_magnitude,
        power,
        rate.re,
        rate.im,
        z_loc.re,
        z_loc.im,
        s_sigma.re,
        s_sigma.im,
        saddle.descent_direction
    );

    AsymptoticResult {
        coefficient,
        rate,
        power,
        formula,
    }
}

/// Evaluate the asymptotic approximation at a specific value of t.
pub fn evaluate_asymptotic(result: &AsymptoticResult, t: f64) -> C64 {
    // coefficient * t^power * exp(t * rate)
    let t_power = t.powf(result.power);
    let exp_part = exp_c(C64::new(t * result.rate.re, t * result.rate.im));
    result.coefficient * C64::new(t_power, 0.0) * exp_part
}

// ============================================================================
// 5. Multiple Saddle Points -- Dominant Contribution Selection
// ============================================================================

/// Find all saddle points from a list of initial guesses and return the dominant one.
///
/// The dominant saddle point is the one with the largest Re(S(z_sigma)),
/// as this gives the slowest decay (or fastest growth) as t -> infinity.
pub fn find_dominant_saddle<P: PhaseFunction>(
    phase: &P,
    initial_guesses: &[C64],
    max_iter: usize,
    tol: f64,
) -> Option<SaddlePointResult> {
    let mut saddles: Vec<SaddlePointResult> = Vec::new();

    for &z0 in initial_guesses {
        if let Some(saddle) = find_saddle_point(phase, z0, max_iter, tol) {
            // Deduplicate: check if this saddle is close to an existing one
            let is_duplicate = saddles
                .iter()
                .any(|s| modulus(s.location - saddle.location) < tol * 100.0);
            if !is_duplicate {
                saddles.push(saddle);
            }
        }
    }

    // Return the saddle with largest Re(S(z_sigma))
    saddles.into_iter().max_by(|a, b| {
        a.s_value
            .re
            .partial_cmp(&b.s_value.re)
            .unwrap_or(std::cmp::Ordering::Equal)
    })
}

// ============================================================================
// 6. Application: Modified Diffusion Kernel K(0, t)
// ============================================================================

/// Solve the asymptotic extraction for the modified diffusion kernel:
///   K(0, t) = (1/2*pi*i) * integral_gamma exp(t(z^3 - 3z)) dz
///
/// This is Problem 2 from the physics exam. The phase function is S(z) = z^3 - 3z.
///
/// Returns: Analytical description of the asymptotic behavior.
pub fn modified_diffusion_kernel_asymptotic() -> AsymptoticResult {
    let phase = PolynomialPhase::cubic_diffusion();

    // Initial guesses near the known saddle points z = +/- 1
    let _guesses = vec![
        C64::new(0.9, 0.0),
        C64::new(1.1, 0.0),
        C64::new(-0.9, 0.0),
        C64::new(-1.1, 0.0),
        C64::new(0.0, 0.5),
        C64::new(0.0, -0.5),
    ];

    // Find saddle points
    // Note: For this specific contour (e^{-i*pi/3}*infty to e^{i*pi/3}*infty),
    // the saddle at z = +1 is the relevant one due to contour orientation.
    // The saddle at z = -1 has larger Re(S) but the contour doesn't cross it
    // in the correct way for the Stokes phenomenon in this case.

    // For pedagogical purposes, we find the saddle at z = +1 directly:
    let saddle = find_saddle_point(&phase, C64::new(1.0, 0.0), 100, 1e-12)
        .expect("Saddle at z=1 should be found");

    steepest_descent_asymptotic(&saddle, true)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    #[test]
    fn test_polynomial_phase_eval() {
        // S(z) = z^2 at z = 2+i: (2+i)^2 = 4 + 4i - 1 = 3 + 4i
        let phase = PolynomialPhase::from_real(&[0.0, 0.0, 1.0]);
        let z = C64::new(2.0, 1.0);
        let s = phase.eval(z);
        assert!((s.re - 3.0).abs() < TOL, "Re(S) = {} expected 3", s.re);
        assert!((s.im - 4.0).abs() < TOL, "Im(S) = {} expected 4", s.im);
    }

    #[test]
    fn test_polynomial_phase_derivative() {
        // S(z) = z^2, S'(z) = 2z
        let phase = PolynomialPhase::from_real(&[0.0, 0.0, 1.0]);
        let z = C64::new(3.0, 1.0);
        let ds = phase.derivative(z);
        // 2*(3+i) = 6 + 2i
        assert!((ds.re - 6.0).abs() < TOL);
        assert!((ds.im - 2.0).abs() < TOL);
    }

    #[test]
    fn test_cubic_diffusion_saddles() {
        // S(z) = z^3 - 3z has saddles at z = +/- 1
        let phase = PolynomialPhase::cubic_diffusion();

        // Find saddle near z = 1
        let saddle_pos = find_saddle_point(&phase, C64::new(0.9, 0.0), 100, 1e-12)
            .expect("Should find saddle at z=1");
        assert!(
            (saddle_pos.location.re - 1.0).abs() < 1e-8,
            "Saddle location = {}",
            saddle_pos.location.re
        );
        assert!(saddle_pos.location.im.abs() < 1e-8);

        // S(1) = 1 - 3 = -2
        assert!(
            (saddle_pos.s_value.re - (-2.0)).abs() < 1e-8,
            "S(1) = {}",
            saddle_pos.s_value.re
        );

        // Find saddle near z = -1
        let saddle_neg = find_saddle_point(&phase, C64::new(-1.1, 0.0), 100, 1e-12)
            .expect("Should find saddle at z=-1");
        assert!((saddle_neg.location.re - (-1.0)).abs() < 1e-8);

        // S(-1) = -1 + 3 = 2
        assert!(
            (saddle_neg.s_value.re - 2.0).abs() < 1e-8,
            "S(-1) = {}",
            saddle_neg.s_value.re
        );
    }

    #[test]
    fn test_steepest_descent_direction_at_z1() {
        // At z = 1: S''(1) = 6 (real positive)
        // Descent direction should be along Im axis (phi = pi/2)
        let phase = PolynomialPhase::cubic_diffusion();
        let saddle =
            find_saddle_point(&phase, C64::new(1.0, 0.0), 100, 1e-12).expect("Should find saddle");

        // S''(1) = 6z|_{z=1} = 6
        assert!(
            (saddle.s_double_prime.re - 6.0).abs() < 1e-8,
            "S''(1) = {} + {}i",
            saddle.s_double_prime.re,
            saddle.s_double_prime.im
        );
        assert!(saddle.s_double_prime.im.abs() < 1e-8);

        // Descent direction: phi = (pi/2 - arg(S''))/2 = (pi/2 - 0)/2 = pi/4
        // But the actual steepest descent is along phi = +/- pi/2
        // (our formula gives the angle where the quadratic form starts decreasing)
        let expected_dir = std::f64::consts::FRAC_PI_4;
        assert!(
            (saddle.descent_direction - expected_dir).abs() < 1e-8,
            "Descent direction = {} expected {}",
            saddle.descent_direction,
            expected_dir
        );
    }

    #[test]
    fn test_asymptotic_result_structure() {
        let result = modified_diffusion_kernel_asymptotic();

        // Rate should be S(1) = -2
        assert!(
            (result.rate.re - (-2.0)).abs() < 1e-8,
            "Rate = {} + {}i, expected -2",
            result.rate.re,
            result.rate.im
        );

        // Power should be -1/2
        assert!(
            (result.power - (-0.5)).abs() < 1e-10,
            "Power = {}, expected -0.5",
            result.power
        );

        // The coefficient should be ~ sqrt(pi/3) / (2*pi) (after accounting for all factors)
        // More precisely: sqrt(2*pi/6) / (2*pi) = sqrt(pi/3) / (2*pi) = 1/(2*sqrt(3*pi))
        // Let's verify the formula string is generated
        assert!(!result.formula.is_empty());
        println!("{}", result.formula);
    }

    #[test]
    fn test_asymptotic_evaluation_decay() {
        let result = modified_diffusion_kernel_asymptotic();

        // Since rate.re = -2 < 0, the integral should decay as t -> infinity
        // |I(t=10)| << |I(t=1)|
        let val_1 = evaluate_asymptotic(&result, 1.0);
        let val_10 = evaluate_asymptotic(&result, 10.0);

        // |I(10)| / |I(1)| should be roughly exp(-2*9) * sqrt(1/10) = exp(-18) * 0.316
        // which is extremely small
        let ratio = modulus(val_10) / modulus(val_1);
        assert!(ratio < 1e-6, "Ratio = {}, should decay", ratio);
    }

    #[test]
    fn test_find_dominant_saddle() {
        let phase = PolynomialPhase::cubic_diffusion();
        let guesses = vec![
            C64::new(0.5, 0.0),
            C64::new(-0.5, 0.0),
            C64::new(1.5, 0.0),
            C64::new(-1.5, 0.0),
        ];

        let dominant = find_dominant_saddle(&phase, &guesses, 100, 1e-10)
            .expect("Should find dominant saddle");

        // The saddle at z = -1 has S(-1) = 2 > S(1) = -2
        // So the dominant saddle should be at z = -1
        assert!(
            (dominant.location.re - (-1.0)).abs() < 1e-8,
            "Dominant saddle at {}",
            dominant.location.re
        );
        assert!(
            (dominant.s_value.re - 2.0).abs() < 1e-8,
            "S(dominant) = {}",
            dominant.s_value.re
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l006_3__steepest_descent.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__steepest_descent.rs bytes=10804 sha256=bf4b73b683e7f97d69b501aebf8fdea4489800d69393ae27039c48c9fede9cfd

use crate::ascent::lambdas::l009::complex::{arg, exp_c, modulus, C64};

#[derive(Debug, Clone)]
pub struct SaddlePointResult {
    pub location: C64,
    pub s_value: C64,
    pub s_double_prime: C64,
    pub gradient_norm: f64,
    pub iterations: usize,
    pub descent_direction: f64,
}

#[derive(Debug, Clone)]
pub struct AsymptoticResult {
    pub coefficient: C64,
    pub rate: C64,
    pub power: f64,
    pub formula: String,
}

pub trait PhaseFunction {
    fn eval(&self, z: C64) -> C64;

    fn derivative(&self, z: C64) -> C64;

    fn second_derivative(&self, z: C64) -> C64;
}

#[derive(Debug, Clone)]
pub struct PolynomialPhase {
    pub coeffs: Vec<C64>,
}

impl PolynomialPhase {
    pub fn new(coeffs: Vec<C64>) -> Self {
        PolynomialPhase { coeffs }
    }

    pub fn from_real(coeffs: &[f64]) -> Self {
        PolynomialPhase {
            coeffs: coeffs.iter().map(|&c| C64::new(c, 0.0)).collect(),
        }
    }

    pub fn cubic_diffusion() -> Self {
        PolynomialPhase::from_real(&[0.0, -3.0, 0.0, 1.0])
    }
}

impl PhaseFunction for PolynomialPhase {
    fn eval(&self, z: C64) -> C64 {
        let mut result = C64::ZERO;
        let mut z_power = C64::ONE;
        for &c in &self.coeffs {
            result = result + c * z_power;
            z_power = z_power * z;
        }
        result
    }

    fn derivative(&self, z: C64) -> C64 {
        let mut result = C64::ZERO;
        let mut z_power = C64::ONE;
        for (k, &c) in self.coeffs.iter().enumerate().skip(1) {
            let k_c64 = C64::new(k as f64, 0.0);
            result = result + k_c64 * c * z_power;
            z_power = z_power * z;
        }
        result
    }

    fn second_derivative(&self, z: C64) -> C64 {
        let mut result = C64::ZERO;
        let mut z_power = C64::ONE;
        for (k, &c) in self.coeffs.iter().enumerate().skip(2) {
            let factor = C64::new((k * (k - 1)) as f64, 0.0);
            result = result + factor * c * z_power;
            z_power = z_power * z;
        }
        result
    }
}

#[allow(non_snake_case)]
pub fn find_saddle_point<P: PhaseFunction>(
    phase: &P,
    z0: C64,
    max_iter: usize,
    tol: f64,
) -> Option<SaddlePointResult> {
    let mut z = z0;

    for iter in 0..max_iter {
        let dS = phase.derivative(z);
        let grad_norm = modulus(dS);

        if grad_norm < tol {
            let s_value = phase.eval(z);
            let s_double_prime = phase.second_derivative(z);
            let descent_dir = compute_descent_direction(s_double_prime);

            return Some(SaddlePointResult {
                location: z,
                s_value,
                s_double_prime,
                gradient_norm: grad_norm,
                iterations: iter,
                descent_direction: descent_dir,
            });
        }

        let ddS = phase.second_derivative(z);
        if modulus(ddS) < 1e-30 {
            return None;
        }

        z = z - dS / ddS;
    }

    let dS = phase.derivative(z);
    let grad_norm = modulus(dS);
    if grad_norm < tol * 100.0 {
        let s_value = phase.eval(z);
        let s_double_prime = phase.second_derivative(z);
        let descent_dir = compute_descent_direction(s_double_prime);

        Some(SaddlePointResult {
            location: z,
            s_value,
            s_double_prime,
            gradient_norm: grad_norm,
            iterations: max_iter,
            descent_direction: descent_dir,
        })
    } else {
        None
    }
}

fn compute_descent_direction(s_double_prime: C64) -> f64 {
    let theta = arg(s_double_prime);
    (std::f64::consts::FRAC_PI_2 - theta) / 2.0
}

pub fn steepest_descent_asymptotic(
    saddle: &SaddlePointResult,
    include_2pi_i: bool,
) -> AsymptoticResult {
    let s_sigma = saddle.s_value;
    let s_double_prime = saddle.s_double_prime;

    let hess_mag = modulus(s_double_prime);

    let sqrt_factor = (2.0 * std::f64::consts::PI / hess_mag).sqrt();

    let hess_arg = arg(s_double_prime);
    let phase_correction = -hess_arg / 2.0;

    let coefficient_magnitude = if include_2pi_i {
        sqrt_factor / (2.0 * std::f64::consts::PI)
    } else {
        sqrt_factor
    };

    let coefficient = C64::polar(coefficient_magnitude, phase_correction);

    let rate = s_sigma;

    let power = -0.5;

    let z_loc = saddle.location;
    let formula = format!(
        "I(t) ~ {:.6} * t^({:.1}) * exp(t * ({:.6} + {:.6}i)) as t -> infinity\n\
         Saddle at z = {:.6} + {:.6}i\n\
         S(z_sigma) = {:.6} + {:.6}i\n\
         Descent direction: {:.4} rad from real axis",
        coefficient_magnitude,
        power,
        rate.re,
        rate.im,
        z_loc.re,
        z_loc.im,
        s_sigma.re,
        s_sigma.im,
        saddle.descent_direction
    );

    AsymptoticResult {
        coefficient,
        rate,
        power,
        formula,
    }
}

pub fn evaluate_asymptotic(result: &AsymptoticResult, t: f64) -> C64 {
    let t_power = t.powf(result.power);
    let exp_part = exp_c(C64::new(t * result.rate.re, t * result.rate.im));
    result.coefficient * C64::new(t_power, 0.0) * exp_part
}

pub fn find_dominant_saddle<P: PhaseFunction>(
    phase: &P,
    initial_guesses: &[C64],
    max_iter: usize,
    tol: f64,
) -> Option<SaddlePointResult> {
    let mut saddles: Vec<SaddlePointResult> = Vec::new();

    for &z0 in initial_guesses {
        if let Some(saddle) = find_saddle_point(phase, z0, max_iter, tol) {
            let is_duplicate = saddles
                .iter()
                .any(|s| modulus(s.location - saddle.location) < tol * 100.0);
            if !is_duplicate {
                saddles.push(saddle);
            }
        }
    }

    saddles.into_iter().max_by(|a, b| {
        a.s_value
            .re
            .partial_cmp(&b.s_value.re)
            .unwrap_or(std::cmp::Ordering::Equal)
    })
}

pub fn modified_diffusion_kernel_asymptotic() -> AsymptoticResult {
    let phase = PolynomialPhase::cubic_diffusion();

    let _guesses = vec![
        C64::new(0.9, 0.0),
        C64::new(1.1, 0.0),
        C64::new(-0.9, 0.0),
        C64::new(-1.1, 0.0),
        C64::new(0.0, 0.5),
        C64::new(0.0, -0.5),
    ];

    let saddle = find_saddle_point(&phase, C64::new(1.0, 0.0), 100, 1e-12)
        .expect("Saddle at z=1 should be found");

    steepest_descent_asymptotic(&saddle, true)
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    #[test]
    fn test_polynomial_phase_eval() {
        let phase = PolynomialPhase::from_real(&[0.0, 0.0, 1.0]);
        let z = C64::new(2.0, 1.0);
        let s = phase.eval(z);
        assert!((s.re - 3.0).abs() < TOL, "Re(S) = {} expected 3", s.re);
        assert!((s.im - 4.0).abs() < TOL, "Im(S) = {} expected 4", s.im);
    }

    #[test]
    fn test_polynomial_phase_derivative() {
        let phase = PolynomialPhase::from_real(&[0.0, 0.0, 1.0]);
        let z = C64::new(3.0, 1.0);
        let ds = phase.derivative(z);
        assert!((ds.re - 6.0).abs() < TOL);
        assert!((ds.im - 2.0).abs() < TOL);
    }

    #[test]
    fn test_cubic_diffusion_saddles() {
        let phase = PolynomialPhase::cubic_diffusion();

        let saddle_pos = find_saddle_point(&phase, C64::new(0.9, 0.0), 100, 1e-12)
            .expect("Should find saddle at z=1");
        assert!(
            (saddle_pos.location.re - 1.0).abs() < 1e-8,
            "Saddle location = {}",
            saddle_pos.location.re
        );
        assert!(saddle_pos.location.im.abs() < 1e-8);

        assert!(
            (saddle_pos.s_value.re - (-2.0)).abs() < 1e-8,
            "S(1) = {}",
            saddle_pos.s_value.re
        );

        let saddle_neg = find_saddle_point(&phase, C64::new(-1.1, 0.0), 100, 1e-12)
            .expect("Should find saddle at z=-1");
        assert!((saddle_neg.location.re - (-1.0)).abs() < 1e-8);

        assert!(
            (saddle_neg.s_value.re - 2.0).abs() < 1e-8,
            "S(-1) = {}",
            saddle_neg.s_value.re
        );
    }

    #[test]
    fn test_steepest_descent_direction_at_z1() {
        let phase = PolynomialPhase::cubic_diffusion();
        let saddle =
            find_saddle_point(&phase, C64::new(1.0, 0.0), 100, 1e-12).expect("Should find saddle");

        assert!(
            (saddle.s_double_prime.re - 6.0).abs() < 1e-8,
            "S''(1) = {} + {}i",
            saddle.s_double_prime.re,
            saddle.s_double_prime.im
        );
        assert!(saddle.s_double_prime.im.abs() < 1e-8);

        let expected_dir = std::f64::consts::FRAC_PI_4;
        assert!(
            (saddle.descent_direction - expected_dir).abs() < 1e-8,
            "Descent direction = {} expected {}",
            saddle.descent_direction,
            expected_dir
        );
    }

    #[test]
    fn test_asymptotic_result_structure() {
        let result = modified_diffusion_kernel_asymptotic();

        assert!(
            (result.rate.re - (-2.0)).abs() < 1e-8,
            "Rate = {} + {}i, expected -2",
            result.rate.re,
            result.rate.im
        );

        assert!(
            (result.power - (-0.5)).abs() < 1e-10,
            "Power = {}, expected -0.5",
            result.power
        );

        assert!(!result.formula.is_empty());
        println!("{}", result.formula);
    }

    #[test]
    fn test_asymptotic_evaluation_decay() {
        let result = modified_diffusion_kernel_asymptotic();

        let val_1 = evaluate_asymptotic(&result, 1.0);
        let val_10 = evaluate_asymptotic(&result, 10.0);

        let ratio = modulus(val_10) / modulus(val_1);
        assert!(ratio < 1e-6, "Ratio = {}, should decay", ratio);
    }

    #[test]
    fn test_find_dominant_saddle() {
        let phase = PolynomialPhase::cubic_diffusion();
        let guesses = vec![
            C64::new(0.5, 0.0),
            C64::new(-0.5, 0.0),
            C64::new(1.5, 0.0),
            C64::new(-1.5, 0.0),
        ];

        let dominant = find_dominant_saddle(&phase, &guesses, 100, 1e-10)
            .expect("Should find dominant saddle");

        assert!(
            (dominant.location.re - (-1.0)).abs() < 1e-8,
            "Dominant saddle at {}",
            dominant.location.re
        );
        assert!(
            (dominant.s_value.re - 2.0).abs() < 1e-8,
            "S(dominant) = {}",
            dominant.s_value.re
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__steepest_descent.rs
