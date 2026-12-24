
pub fn is_convex_check<F: Fn(f64) -> f64>(f: &F, a: f64, b: f64, lambda: f64) -> bool {
    let mid = lambda * a + (1.0 - lambda) * b;
    f(mid) <= lambda * f(a) + (1.0 - lambda) * f(b) + 1e-8
}

pub fn conjugate<F: Fn(f64) -> f64>(f: &F, y: f64, search: (f64, f64), steps: u32) -> f64 {
    let (a, b) = search;
    let h = (b - a) / steps as f64;
    (0..=steps)
        .map(|i| {
            let x = a + i as f64 * h;
            x * y - f(x)
        })
        .fold(f64::NEG_INFINITY, f64::max)
}

pub fn project_box(x: f64, lo: f64, hi: f64) -> f64 {
    x.clamp(lo, hi)
}

pub fn prox_l1(v: f64, alpha: f64) -> f64 {
    if v > alpha {
        v - alpha
    } else if v < -alpha {
        v + alpha
    } else {
        0.0
    }
}

pub fn moreau_check<F: Fn(f64) -> f64>(f: &F, v: f64, alpha: f64) -> f64 {
    let p = prox_l1(v, alpha); // Using L1 as example
    let _ = f;
    v - p // = α · prox_{f*/α}(v/α)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_convex_square() {
        assert!(is_convex_check(&|x: f64| x * x, 0.0, 2.0, 0.5));
    }
    #[test]
    fn test_prox_l1() {
        assert!((prox_l1(3.0, 1.0) - 2.0).abs() < 1e-10);
        assert!(prox_l1(0.5, 1.0).abs() < 1e-10); // soft threshold to 0
    }
}
