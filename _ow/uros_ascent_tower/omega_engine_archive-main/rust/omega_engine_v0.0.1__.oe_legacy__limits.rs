
pub trait Convergent {
    type Value: Clone;
    fn step(&mut self) -> Option<Self::Value>;
    fn dist(a: &Self::Value, b: &Self::Value) -> f64;

    fn converge(&mut self, tol: f64, max_iter: u32) -> Option<Self::Value> {
        let mut prev = self.step()?;
        for _ in 0..max_iter {
            let curr = self.step()?;
            if Self::dist(&prev, &curr) < tol {
                return Some(curr);
            }
            prev = curr;
        }
        None
    }
}

pub fn sequence_limit<F: Fn(u64) -> f64>(f: F, n1: u64, n2: u64) -> f64 {
    let f1 = f(n1);
    let f2 = f(n2);
    let (r1, r2) = (n1 as f64, n2 as f64);
    (r2 * f2 - r1 * f1) / (r2 - r1)
}

pub fn function_limit<F: Fn(f64) -> f64>(f: F, a: f64, h: f64) -> f64 {
    (f(a + h) + f(a - h)) / 2.0
}

pub fn fixed_point_limit<F: Fn(f64) -> f64>(g: F, x0: f64, tol: f64, max: u32) -> Option<f64> {
    let mut x = x0;
    for _ in 0..max {
        let xn = g(x);
        if (xn - x).abs() < tol {
            return Some(xn);
        }
        x = xn;
    }
    None
}

pub fn sup(seq: impl Iterator<Item = f64>) -> f64 {
    seq.fold(f64::NEG_INFINITY, f64::max)
}

pub fn inf(seq: impl Iterator<Item = f64>) -> f64 {
    seq.fold(f64::INFINITY, f64::min)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sequence_limit_harmonic() {
        let result = sequence_limit(|n| 1.0 / n as f64, 1_000_000, 2_000_000);
        assert!(result.abs() < 1e-6);
    }

    #[test]
    fn test_fixed_point_sqrt2() {
        let fp = fixed_point_limit(|x| (x + 2.0 / x) / 2.0, 1.0, 1e-12, 100);
        assert!((fp.unwrap() - std::f64::consts::SQRT_2).abs() < 1e-10);
    }
}
