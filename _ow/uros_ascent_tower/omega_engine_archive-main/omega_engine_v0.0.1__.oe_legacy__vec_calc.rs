
pub fn gradient<F: Fn(&[f64]) -> f64>(f: F, x: &[f64], h: f64) -> Vec<f64> {
    let n = x.len();
    let mut grad = vec![0.0; n];
    let mut xp = x.to_vec();
    let mut xm = x.to_vec();
    for i in 0..n {
        xp[i] += h;
        xm[i] -= h;
        grad[i] = (f(&xp) - f(&xm)) / (2.0 * h);
        xp[i] = x[i];
        xm[i] = x[i];
    }
    grad
}

pub fn jacobian<F: Fn(&[f64]) -> Vec<f64>>(f: F, x: &[f64], h: f64) -> Vec<Vec<f64>> {
    let fx = f(x);
    let m = fx.len();
    let n = x.len();
    let mut j = vec![vec![0.0; n]; m];
    let mut xp = x.to_vec();
    let mut xm = x.to_vec();
    for col in 0..n {
        xp[col] += h;
        xm[col] -= h;
        let fp = f(&xp);
        let fm = f(&xm);
        for row in 0..m {
            j[row][col] = (fp[row] - fm[row]) / (2.0 * h);
        }
        xp[col] = x[col];
        xm[col] = x[col];
    }
    j
}

pub fn directional_deriv<F: Fn(&[f64]) -> f64>(f: F, x: &[f64], v: &[f64], h: f64) -> f64 {
    let xp: Vec<f64> = x.iter().zip(v).map(|(xi, vi)| xi + h * vi).collect();
    let xm: Vec<f64> = x.iter().zip(v).map(|(xi, vi)| xi - h * vi).collect();
    (f(&xp) - f(&xm)) / (2.0 * h)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gradient() {
        let grad = gradient(|x| x[0] * x[0] + x[1] * x[1], &[1.0, 1.0], 1e-5);
        assert!((grad[0] - 2.0).abs() < 1e-8);
        assert!((grad[1] - 2.0).abs() < 1e-8);
    }

    #[test]
    fn test_jacobian_linear() {
        let j = jacobian(|x| vec![2.0 * x[0] + x[1], x[0] - x[1]], &[1.0, 1.0], 1e-5);
        assert!((j[0][0] - 2.0).abs() < 1e-8);
        assert!((j[0][1] - 1.0).abs() < 1e-8);
        assert!((j[1][0] - 1.0).abs() < 1e-8);
        assert!((j[1][1] + 1.0).abs() < 1e-8);
    }

    #[test]
    fn test_directional_deriv() {
        let d = directional_deriv(
            |x| x[0] * x[0] + x[1] * x[1],
            &[1.0, 0.0],
            &[1.0, 0.0],
            1e-5,
        );
        assert!((d - 2.0).abs() < 1e-8);
    }
}
