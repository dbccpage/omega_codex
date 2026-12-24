
pub fn geometric_sum(r: f64, n: usize) -> f64 {
    if (r - 1.0).abs() < 1e-15 {
        n as f64
    } else {
        (1.0 - r.powi(n as i32)) / (1.0 - r)
    }
}

pub fn geometric_series(r: f64) -> Option<f64> {
    if r.abs() < 1.0 {
        Some(1.0 / (1.0 - r))
    } else {
        None
    }
}

pub fn harmonic(n: usize) -> f64 {
    (1..=n).map(|k| 1.0 / k as f64).sum()
}

pub fn kahan_sum(values: &[f64]) -> f64 {
    let mut sum = 0.0_f64;
    let mut c = 0.0_f64;
    for &v in values {
        let y = v - c;
        let t = sum + y;
        c = (t - sum) - y;
        sum = t;
    }
    sum
}

pub fn telescoping<F: Fn(usize) -> f64>(f: F, n: usize) -> f64 {
    f(n) - f(0)
}

pub fn ratio_test_estimate(a_n: f64, a_n1: f64) -> f64 {
    if a_n.abs() < 1e-15 {
        return f64::INFINITY;
    }
    (a_n1 / a_n).abs()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_geometric_partial() {
        assert!((geometric_sum(2.0, 4) - 15.0).abs() < 1e-10);
    }

    #[test]
    fn test_geometric_infinite() {
        assert!((geometric_series(0.5).unwrap() - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_kahan_stability() {
        let values = vec![1e-8_f64; 100];
        let result = kahan_sum(&values);
        assert!((result - 1e-6).abs() < 1e-12);
    }

    #[test]
    fn test_shannon_from_l015() {
        use crate::ascent::lambdas::l015::entropy::shannon;
        let probs = vec![0.25; 4];
        let h = shannon(&probs);
        assert!((h - (4.0_f64).ln()).abs() < 1e-10);
    }
}
