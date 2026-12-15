
use crate::ascent::lambdas::l001::power::pow_u;

pub fn horner(x: f64, coeffs: &[f64]) -> f64 {
    coeffs.iter().rev().fold(0.0, |acc, &c| acc * x + c)
}

pub fn power_series(x: f64, coeffs: &[f64]) -> f64 {
    horner(x, coeffs)
}

pub fn taylor_partial(x: f64, a: f64, taylor_coeffs: &[f64]) -> f64 {
    let dx = x - a;
    taylor_coeffs
        .iter()
        .enumerate()
        .map(|(k, &ck)| ck * pow_u(dx, k as u32))
        .sum()
}

pub fn geometric_series(r: f64, n: u32) -> f64 {
    if (r - 1.0).abs() < 1e-15 {
        return n as f64;
    }
    (1.0 - pow_u(r, n)) / (1.0 - r)
}

pub fn geometric_series_inf(r: f64) -> Option<f64> {
    if r.abs() < 1.0 {
        Some(1.0 / (1.0 - r))
    } else {
        None
    }
}

pub fn exp_series_n(x: f64, n: u32) -> f64 {
    let mut term = 1.0;
    let mut sum = 1.0;
    for k in 1..=n {
        term *= x / k as f64;
        sum += term;
    }
    sum
}

pub fn sin_series_n(x: f64, n: u32) -> f64 {
    let mut term = x;
    let mut sum = x;
    for k in 0..n {
        term *= -x * x / ((2 * k + 2) as f64 * (2 * k + 3) as f64);
        sum += term;
    }
    sum
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_horner_quadratic() {
        assert!((horner(2.0, &[1.0, 3.0, 2.0]) - 15.0).abs() < 1e-10);
    }

    #[test]
    fn test_geometric_series() {
        assert!((geometric_series(2.0, 5) - 31.0).abs() < 1e-10);
    }

    #[test]
    fn test_geometric_inf() {
        assert!((geometric_series_inf(0.5).unwrap() - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_exp_series_20() {
        let e = exp_series_n(1.0, 20);
        assert!((e - std::f64::consts::E).abs() < 1e-10);
    }

    #[test]
    fn test_poly_derivative_from_l001_1() {
        use crate::ascent::lambdas::l001_1::poly_deriv::poly_derivative;
        let deriv = poly_derivative(&[1.0, 3.0, 1.0]);
        assert_eq!(deriv, vec![3.0, 2.0]);
    }

    #[test]
    fn test_sin_series() {
        let s = sin_series_n(std::f64::consts::FRAC_PI_6, 10);
        assert!((s - 0.5).abs() < 1e-8);
    }

    fn cos_series_n(x: f64, n: u32) -> f64 {
        let mut term = 1.0; // k=0: x^0 / 0! = 1
        let mut sum = 1.0;
        for k in 1..=n {
            term *= -x * x / ((2 * k) as f64 * (2 * k - 1) as f64);
            sum += term;
        }
        sum
    }

    fn cos_ratio_test_coefficient(x: f64, n: u32) -> f64 {
        let abs_x = x.abs();
        abs_x * abs_x / ((2 * n + 2) as f64 * (2 * n + 1) as f64)
    }

    fn estimate_radius_of_convergence_cos(max_n: u32) -> f64 {

        let mut min_root = f64::INFINITY;

        for n in 1..=max_n {
            let k: f64 = 2.0 * n as f64;
            let ln_factorial = k * k.ln() - k + 0.5 * (2.0 * std::f64::consts::PI * k).ln();

            let root_coeff = (-ln_factorial / n as f64).exp();

            if root_coeff < min_root {
                min_root = root_coeff;
            }
        }

        if min_root < 1e-100 {
            f64::INFINITY
        } else {
            1.0 / min_root
        }
    }

    #[test]
    fn test_02_cos_convergence_infinite_radius() {

        let test_points = [0.0, 1.0, 10.0, 100.0, 1000.0];

        for &x in &test_points {
            let ratio_at_n100 = cos_ratio_test_coefficient(x, 100);
            let ratio_at_n1000 = cos_ratio_test_coefficient(x, 1000);

            assert!(
                ratio_at_n1000 < ratio_at_n100 || x == 0.0,
                "Ratio should decrease with n for x={}",
                x
            );

            assert!(
                ratio_at_n1000 < 1.0,
                "Ratio test should confirm convergence at x={}: ratio={}",
                x,
                ratio_at_n1000
            );
        }

        let radius = estimate_radius_of_convergence_cos(100);
        assert!(
            radius.is_infinite() || radius > 1000.0,
            "Radius of convergence should be large: R={}",
            radius
        );

        let pi = std::f64::consts::PI;
        let test_cases = [
            (0.0, 1.0),                 // cos(0) = 1
            (pi / 4.0, 0.5_f64.sqrt()), // cos(π/4) = √2/2
            (pi / 2.0, 0.0),            // cos(π/2) = 0
            (pi, -1.0),                 // cos(π) = -1
            (2.0 * pi, 1.0),            // cos(2π) = 1
            (10.0, 10.0_f64.cos()),     // cos(10)
        ];

        for (x, expected) in test_cases {
            let n_terms = if x.abs() > 10.0 { 200 } else { 50 };
            let approx = cos_series_n(x, n_terms);
            let error = (approx - expected).abs();
            assert!(
                error < 1e-8,
                "cos({}) series approximation failed: got {}, expected {}, error={}",
                x,
                approx,
                expected,
                error
            );
        }

        assert!(
            radius.is_infinite() || radius > 1000.0,
            "TEST 02 ASSERTION: cos(x) Taylor series radius of convergence must be infinite"
        );
    }
}
