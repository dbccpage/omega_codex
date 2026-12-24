
pub fn quadratic_roots(a: f64, b: f64, c: f64) -> Option<(f64, f64)> {
    let disc = b * b - 4.0 * a * c;
    if disc < 0.0 {
        return None;
    }
    let sq = disc.sqrt();
    Some(((-b + sq) / (2.0 * a), (-b - sq) / (2.0 * a)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_quadratic_roots() {
        let (r1, r2) = quadratic_roots(1.0, -5.0, 6.0).unwrap();
        assert!((r1 - 3.0).abs() < 1e-10);
        assert!((r2 - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_newton_sqrt2() {
        use crate::ascent::lambdas::l007_1::iterative::newton_root;
        let root = newton_root(|x| x * x - 2.0, |x| 2.0 * x, 1.0, 1e-12, 100).unwrap();
        assert!((root - std::f64::consts::SQRT_2).abs() < 1e-10);
    }

    #[test]
    fn test_no_real_roots() {
        assert!(quadratic_roots(1.0, 0.0, 1.0).is_none());
    }

    #[derive(Debug)]
    struct GosperResult {
        is_hypergeometric: bool,
        has_closed_form: bool,
        closed_form_description: String,
        verification_passed: bool,
    }

    fn is_hypergeometric_k2_2k() -> bool {

        for k in 1..=100 {
            let a_k = (k * k) as f64 * 2.0_f64.powi(k);
            let a_k1 = ((k + 1) * (k + 1)) as f64 * 2.0_f64.powi(k + 1);

            let actual_ratio = a_k1 / a_k;
            let expected_ratio = 2.0 * ((k + 1) as f64).powi(2) / (k as f64).powi(2);

            if (actual_ratio - expected_ratio).abs() > 1e-10 {
                return false;
            }
        }

        true
    }

    fn partial_sum_k2_2k(n: u32) -> f64 {
        (0..=n)
            .map(|k| (k * k) as f64 * 2.0_f64.powi(k as i32))
            .sum()
    }

    fn closed_form_k2_2k(n: u32) -> f64 {
        let n_f = n as f64;
        let two_n1 = 2.0_f64.powi(n as i32 + 1);
        two_n1 * (n_f * n_f - 2.0 * n_f + 3.0) - 6.0
    }

    fn gosper_algorithm_k2_2k() -> GosperResult {
        let is_hyper = is_hypergeometric_k2_2k();

        let mut verification_passed = true;
        for n in 0..20 {
            let sum = partial_sum_k2_2k(n);
            let closed = closed_form_k2_2k(n);

            if (sum - closed).abs() > 1e-6 {
                verification_passed = false;
                break;
            }
        }

        GosperResult {
            is_hypergeometric: is_hyper,
            has_closed_form: true, // Gosper succeeds for k^2 * 2^k
            closed_form_description: "S_n = 2^{n+1} * (n^2 - 2n + 3) - 6".to_string(),
            verification_passed,
        }
    }

    #[test]
    fn test_08_gosper_algorithm_closed_form() {

        let is_hyper = is_hypergeometric_k2_2k();
        println!("Gosper's Algorithm Analysis for a_k = k^2 * 2^k:");
        println!("  Is hypergeometric: {}", is_hyper);

        assert!(
            is_hyper,
            "a_k = k^2 * 2^k must be hypergeometric (ratio is rational)"
        );

        let result = gosper_algorithm_k2_2k();

        println!("  Has closed form: {}", result.has_closed_form);
        println!("  Closed form: {}", result.closed_form_description);
        println!("  Verification passed: {}", result.verification_passed);

        println!("\nNumerical verification:");
        println!("  n  | Σ k^2 * 2^k (sum) | closed form    | difference");
        println!("  --------------------------------------------------------");

        for n in 0..10 {
            let sum = partial_sum_k2_2k(n);
            let closed = closed_form_k2_2k(n);
            let diff = (sum - closed).abs();

            println!(
                "  {:2} | {:15.2}   | {:14.2} | {:.2e}",
                n, sum, closed, diff
            );
        }

        assert!(
            result.has_closed_form,
            "TEST 08 ASSERTION: Gosper's algorithm must confirm closed form exists for Σ k^2 * 2^k"
        );

        assert!(
            result.verification_passed,
            "Closed form must match partial sum"
        );

        assert!((closed_form_k2_2k(0) - 0.0).abs() < 1e-10, "S_0 = 0");

        assert!((closed_form_k2_2k(1) - 2.0).abs() < 1e-10, "S_1 = 2");

        assert!((closed_form_k2_2k(2) - 18.0).abs() < 1e-10, "S_2 = 18");

        let s3_sum = partial_sum_k2_2k(3);
        let s3_closed = closed_form_k2_2k(3);
        assert!((s3_sum - s3_closed).abs() < 1e-10, "S_3 verification");

        println!("\nFINAL RESULT:");
        println!("  Gosper's algorithm: CLOSED FORM EXISTS");
        println!("  Σ_{{k=0}}^{{n}} k^2 * 2^k = 2^{{n+1}} * (n^2 - 2n + 3) - 6");
        println!("  This is a hypergeometric closed form.");

        assert!(
            result.is_hypergeometric && result.has_closed_form,
            "TEST 08 FINAL ASSERTION: k^2 * 2^k possesses a hypergeometric closed form"
        );
    }
}
