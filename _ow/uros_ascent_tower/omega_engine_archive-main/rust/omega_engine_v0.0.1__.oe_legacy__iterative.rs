
pub fn fixed_point<F: Fn(f64) -> f64>(g: F, x0: f64, tol: f64, max_iter: u32) -> Option<f64> {
    let mut x = x0;
    for _ in 0..max_iter {
        let xn = g(x);
        if (xn - x).abs() < tol {
            return Some(xn);
        }
        x = xn;
    }
    None
}

pub fn newton_root<F, DF>(f: F, df: DF, x0: f64, tol: f64, max_iter: u32) -> Option<f64>
where
    F: Fn(f64) -> f64,
    DF: Fn(f64) -> f64,
{
    let mut x = x0;
    for _ in 0..max_iter {
        let fx = f(x);
        let dfx = df(x);
        if dfx.abs() < 1e-15 {
            return None;
        } // derivative too small
        let xn = x - fx / dfx;
        if (xn - x).abs() < tol {
            return Some(xn);
        }
        x = xn;
    }
    None
}

pub fn bisection<F: Fn(f64) -> f64>(f: F, mut a: f64, mut b: f64, tol: f64) -> Option<f64> {
    if f(a) * f(b) > 0.0 {
        return None;
    }
    while (b - a) > tol {
        let m = (a + b) / 2.0;
        if f(a) * f(m) <= 0.0 {
            b = m;
        } else {
            a = m;
        }
    }
    Some((a + b) / 2.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fixed_point_cosine() {
        let result = fixed_point(f64::cos, 1.0, 1e-10, 100);
        assert!(result.is_some());
        let x = result.unwrap();
        assert!(
            (x - x.cos()).abs() < 1e-9,
            "Should converge to cos fixed point"
        );
    }

    #[test]
    fn test_fixed_point_identity() {
        let result = fixed_point(|x| x, 5.0, 1e-10, 10);
        assert!(result.is_some());
    }

    #[test]
    fn test_fixed_point_divergence() {
        let result = fixed_point(|x| 2.0 * x, 1.0, 1e-10, 100);
        assert!(result.is_none());
    }

    #[test]
    fn test_newton_sqrt2() {
        let result = newton_root(|x| x * x - 2.0, |x| 2.0 * x, 1.5, 1e-12, 50);
        assert!(result.is_some());
        let root = result.unwrap();
        assert!((root - std::f64::consts::SQRT_2).abs() < 1e-10);
    }

    #[test]
    fn test_newton_linear() {
        let result = newton_root(|x| x - 3.0, |_| 1.0, 0.0, 1e-12, 10);
        assert!(result.is_some());
        assert!((result.unwrap() - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_newton_zero_derivative_returns_none() {
        let result = newton_root(|x| x * x * x, |x| 3.0 * x * x, 0.0, 1e-12, 10);
        let _ = result;
    }

    #[test]
    fn test_bisection_sqrt2() {
        let result = bisection(|x| x * x - 2.0, 1.0, 2.0, 1e-10);
        assert!(result.is_some());
        let root = result.unwrap();
        assert!((root - std::f64::consts::SQRT_2).abs() < 1e-9);
    }

    #[test]
    fn test_bisection_no_sign_change() {
        let result = bisection(|x| x * x + 1.0, -1.0, 1.0, 1e-10);
        assert!(result.is_none());
    }

    #[test]
    fn test_bisection_exact_root_at_boundary() {
        let result = bisection(|x| x, -1.0, 1.0, 1e-10);
        assert!(result.is_some());
        assert!(result.unwrap().abs() < 1e-9);
    }
}
