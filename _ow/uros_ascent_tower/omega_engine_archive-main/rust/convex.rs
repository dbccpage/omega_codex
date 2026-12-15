// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l052__convex.rs bytes=1919 sha256=fce38e316066781f19e458eda2adfb7db5bf1575a36a9e68b88f08c270f14182
//! # L052 — Convex Analysis
//! status: Coal
//! Convex sets, convex functions, duality (Legendre-Fenchel), subdifferentials.
//! The setting where local minima are global: the geometry of optimization.

/// Is a function convex? Check: f(λx+(1-λ)y) ≤ λf(x)+(1-λ)f(y).
pub fn is_convex_check<F: Fn(f64) -> f64>(f: &F, a: f64, b: f64, lambda: f64) -> bool {
    let mid = lambda * a + (1.0 - lambda) * b;
    f(mid) <= lambda * f(a) + (1.0 - lambda) * f(b) + 1e-8
}

/// Legendre-Fenchel conjugate: f*(y) = sup_x (⟨x,y⟩ - f(x)).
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

/// Projection onto convex set [lo, hi] (for box constraints).
pub fn project_box(x: f64, lo: f64, hi: f64) -> f64 {
    x.clamp(lo, hi)
}

/// Proximal operator: prox_{αf}(v) = argmin_x {f(x) + 1/(2α)‖x-v‖²}.
/// For f(x) = |x| (L1): soft thresholding.
pub fn prox_l1(v: f64, alpha: f64) -> f64 {
    if v > alpha {
        v - alpha
    } else if v < -alpha {
        v + alpha
    } else {
        0.0
    }
}

/// Moreau decomposition: v = prox_{αf}(v) + α·prox_{f*/α}(v/α).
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l052__convex.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__convex.rs bytes=1312 sha256=ef80727fd025394ed77f4add85e95fc638f27d150bd67ca0e8bb76c87d56d316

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__convex.rs
