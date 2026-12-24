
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
