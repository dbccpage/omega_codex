
pub fn deriv_forward<F: Fn(f64) -> f64>(f: F, x: f64, h: f64) -> f64 {
    (f(x + h) - f(x)) / h
}

pub fn deriv_backward<F: Fn(f64) -> f64>(f: F, x: f64, h: f64) -> f64 {
    (f(x) - f(x - h)) / h
}

pub fn deriv_central<F: Fn(f64) -> f64>(f: F, x: f64, h: f64) -> f64 {
    (f(x + h) - f(x - h)) / (2.0 * h)
}

pub fn deriv2<F: Fn(f64) -> f64>(f: F, x: f64, h: f64) -> f64 {
    (f(x + h) - 2.0 * f(x) + f(x - h)) / (h * h)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_deriv_central_sin() {
        let d = deriv_central(f64::sin, 0.0, 1e-5);
        assert!((d - 1.0).abs() < 1e-9);
    }

    #[test]
    fn test_deriv2_quadratic() {
        let d2 = deriv2(|x| x * x, 1.0, 1e-4);
        assert!((d2 - 2.0).abs() < 1e-6);
    }

    fn arctan_x_squared(x: f64) -> f64 {
        (x * x).atan()
    }

    fn arctan_x_squared_deriv1_exact(x: f64) -> f64 {
        let x4 = x * x * x * x;
        2.0 * x / (1.0 + x4)
    }

    fn arctan_x_squared_deriv2_exact(x: f64) -> f64 {
        let x4 = x * x * x * x;
        let denom = 1.0 + x4;
        2.0 * (1.0 - 3.0 * x4) / (denom * denom)
    }

    fn numerical_stability_analysis(x: f64) -> (f64, f64) {

        let epsilon = f64::EPSILON;
        let h_opt = epsilon.powf(1.0 / 3.0);

        let numerical = deriv2(arctan_x_squared, x, h_opt);
        let exact = arctan_x_squared_deriv2_exact(x);
        let error = (numerical - exact).abs();

        (error, h_opt)
    }

    #[test]
    fn test_06_second_derivative_arctan_x_squared() {

        let x = 0.5;

        let f_exact = arctan_x_squared(x);
        let f1_exact = arctan_x_squared_deriv1_exact(x);
        let f2_exact = arctan_x_squared_deriv2_exact(x);

        println!("f(x) = arctan(x^2) at x = {}:", x);
        println!("  f({}) = {:.10}", x, f_exact);
        println!("  f'({}) = {:.10}", x, f1_exact);
        println!("  f''({}) = {:.10}", x, f2_exact);

        let expected_f = (0.25_f64).atan();
        assert!(
            (f_exact - expected_f).abs() < 1e-12,
            "f(0.5) should equal arctan(0.25)"
        );

        let expected_f1 = 1.0 / (1.0 + 0.0625);
        assert!(
            (f1_exact - expected_f1).abs() < 1e-12,
            "f'(0.5) should equal 1/1.0625"
        );

        let x4: f64 = 0.0625;
        let expected_f2 = 2.0 * (1.0 - 3.0 * x4) / ((1.0 + x4).powi(2));
        assert!(
            (f2_exact - expected_f2).abs() < 1e-12,
            "f''(0.5) exact formula check"
        );

        let h_values = [1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8];

        println!("\nNumerical second derivative comparison:");
        println!("  h         | f''_num      | error");
        println!("  -----------------------------------------------");

        let mut best_error = f64::INFINITY;
        let mut best_h = 0.0;

        for &h in &h_values {
            let f2_num = deriv2(arctan_x_squared, x, h);
            let error = (f2_num - f2_exact).abs();

            println!("  {:.0e} | {:.10} | {:.2e}", h, f2_num, error);

            if error < best_error {
                best_error = error;
                best_h = h;
            }
        }

        println!("  Best h = {:.0e}, best error = {:.2e}", best_h, best_error);

        let (optimal_error, h_opt) = numerical_stability_analysis(x);

        println!("\nOptimal step size analysis:");
        println!("  Theoretical h_opt = {:.2e}", h_opt);
        println!("  Error at h_opt = {:.2e}", optimal_error);

        assert!(
            (f2_exact - 1.4394463668).abs() < 1e-8,
            "TEST 06 ASSERTION: f''(0.5) symbolic must equal 2(1-3x^4)/(1+x^4)^2 ≈ 1.4394"
        );

        let f2_num_at_1e5 = deriv2(arctan_x_squared, x, 1e-5);
        let numerical_error = (f2_num_at_1e5 - f2_exact).abs();
        assert!(
            numerical_error < 1e-5,
            "TEST 06 ASSERTION: Central difference at h=1e-5 must have error < 1e-5"
        );

        assert!(
            best_h >= 1e-7 && best_h <= 1e-3,
            "Optimal h should be in [1e-7, 1e-3] range, got {}",
            best_h
        );

        println!("\nFINAL RESULTS:");
        println!("  Exact f''({}) = {:.10}", x, f2_exact);
        println!("  Numerical (h=1e-5) = {:.10}", f2_num_at_1e5);
        println!(
            "  Numerical stability: PASS (error = {:.2e})",
            numerical_error
        );
    }
}
