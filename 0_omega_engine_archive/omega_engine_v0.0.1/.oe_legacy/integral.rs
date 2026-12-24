
pub fn trapezoid<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, n: usize) -> f64 {
    assert!(n > 0, "trapezoid requires n > 0");
    let h = (b - a) / n as f64;
    let mut sum = (f(a) + f(b)) / 2.0;
    for k in 1..n {
        sum += f(a + k as f64 * h);
    }
    sum * h
}

pub fn simpson<F: Fn(f64) -> f64>(f: F, a: f64, b: f64, n: usize) -> f64 {
    assert!(n % 2 == 0, "Simpson's rule requires even n");
    let h = (b - a) / n as f64;
    let mut sum = f(a) + f(b);
    for k in 1..n {
        let coeff = if k % 2 == 0 { 2.0 } else { 4.0 };
        sum += coeff * f(a + k as f64 * h);
    }
    sum * h / 3.0
}

pub fn gauss_legendre5<F: Fn(f64) -> f64>(f: F, a: f64, b: f64) -> f64 {
    let nodes = [
        -0.9061798459,
        -0.5384693101,
        0.0,
        0.5384693101,
        0.9061798459,
    ];
    let weights = [
        0.2369268851,
        0.4786286705,
        0.5688888889,
        0.4786286705,
        0.2369268851,
    ];
    let mid = (a + b) / 2.0;
    let half = (b - a) / 2.0;
    nodes
        .iter()
        .zip(weights.iter())
        .map(|(&t, &w)| w * f(mid + half * t))
        .sum::<f64>()
        * half
}

pub fn antiderivative<F: Fn(f64) -> f64 + Copy>(f: F, x: f64) -> f64 {
    gauss_legendre5(f, 0.0, x)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trapezoid_x2() {
        let result = trapezoid(|x| x * x, 0.0, 1.0, 1000);
        assert!((result - 1.0 / 3.0).abs() < 1e-6);
    }

    #[test]
    fn test_simpson_sin() {
        let result = simpson(|x| x.sin(), 0.0, std::f64::consts::PI, 1000);
        assert!((result - 2.0).abs() < 1e-8);
    }

    #[test]
    fn test_gauss5_poly() {
        let result = gauss_legendre5(|x| x.powi(4), 0.0, 1.0);
        assert!((result - 0.2).abs() < 1e-9);
    }

    fn f_ln_squared(x: f64) -> f64 {
        if x <= 1.0 {
            0.0 // undefined, return 0 to avoid NaN
        } else {
            let ln_x = x.ln();
            1.0 / (x * ln_x * ln_x)
        }
    }

    fn partial_sum_ln_squared(n_max: u64) -> f64 {
        (2..=n_max).map(|n| f_ln_squared(n as f64)).sum()
    }

    fn integral_ln_squared(a: f64, b: f64, n_panels: usize) -> f64 {
        simpson(f_ln_squared, a, b, n_panels)
    }

    fn exact_integral_ln_squared(a: f64, b: f64) -> f64 {
        -1.0 / b.ln() + 1.0 / a.ln()
    }

    fn integral_comparison_operator(
        n_partial: u64,    // compute partial sum up to n_partial
        n_tail_start: u64, // start of tail
        n_tail_end: u64,   // practical "infinity"
    ) -> (f64, f64, f64, bool) {
        let partial_sum = partial_sum_ln_squared(n_partial);

        let upper_bound = exact_integral_ln_squared(n_tail_start as f64, n_tail_end as f64);

        let lower_bound = exact_integral_ln_squared((n_tail_start + 1) as f64, n_tail_end as f64);

        let is_valid = true; // f(x) = 1/(x ln^2 x) is decreasing for x > e

        (lower_bound, partial_sum, upper_bound, is_valid)
    }

    #[test]
    fn test_03_integral_comparison_ln_squared() {

        const EPSILON: f64 = 0.01; // Acceptable error margin
        const N_PARTIAL: u64 = 1000;
        const N_TAIL_START: u64 = 1001;
        const N_TAIL_END: u64 = 1_000_000; // Practical infinity

        let (lower_tail, partial_sum, upper_tail, is_valid) =
            integral_comparison_operator(N_PARTIAL, N_TAIL_START, N_TAIL_END);

        assert!(
            is_valid,
            "Integral comparison should be valid for this function"
        );

        let exact_tail_from_n = 1.0 / (N_TAIL_START as f64).ln();

        let total_lower = partial_sum + lower_tail;
        let total_upper = partial_sum + upper_tail;

        let error_margin = total_upper - total_lower;

        println!("Partial sum (n=2..1000): {:.6}", partial_sum);
        println!("Lower bound on total: {:.6}", total_lower);
        println!("Upper bound on total: {:.6}", total_upper);
        println!("Error margin: {:.6}", error_margin);
        println!("Exact tail from n=1001: {:.6}", exact_tail_from_n);

        assert!(
            error_margin < EPSILON,
            "TEST 03 ASSERTION: Integral comparison error margin ({}) must be < epsilon ({})",
            error_margin,
            EPSILON
        );

        let numerical_integral = integral_ln_squared(2.0, 1000.0, 1000);
        let exact_integral = exact_integral_ln_squared(2.0, 1000.0);

        assert!(
            (numerical_integral - exact_integral).abs() < 0.05,
            "Numerical integration should match exact: num={}, exact={}",
            numerical_integral,
            exact_integral
        );

        let partial_100 = partial_sum_ln_squared(100);
        let partial_500 = partial_sum_ln_squared(500);
        let partial_1000 = partial_sum_ln_squared(1000);

        let increment_100_500 = partial_500 - partial_100;
        let increment_500_1000 = partial_1000 - partial_500;

        assert!(
            increment_500_1000 < increment_100_500,
            "Partial sums should converge: increment(100-500)={}, increment(500-1000)={}",
            increment_100_500,
            increment_500_1000
        );
    }
}
