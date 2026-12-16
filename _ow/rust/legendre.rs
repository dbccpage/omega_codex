// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016_2__legendre.rs bytes=2280 sha256=98fddcb99a39a5af4eaeb031538a2866f695f8170fb69f14b93b09203351680f
//! # L016_2 — Legendre Polynomials
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Orthogonal Polynomials
//! substrate: Rust
//!
//! Extracted from L016 to maintain primitive purity.
//! Orthogonal polynomials arising as solutions to Legendre's differential equation.
//!
//! Tower bridges:
//!   down → l001_0 (polynomial evaluation)

/// Legendre polynomial Pₙ(x) via recurrence: (n+1)P_{n+1} = (2n+1)xPₙ - nP_{n-1}.
pub fn legendre(n: u32, x: f64) -> f64 {
    if n == 0 {
        return 1.0;
    }
    if n == 1 {
        return x;
    }
    let mut p0 = 1.0;
    let mut p1 = x;
    for k in 1..n {
        let p2 = ((2 * k + 1) as f64 * x * p1 - k as f64 * p0) / (k + 1) as f64;
        p0 = p1;
        p1 = p2;
    }
    p1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_p0_is_one() {
        for x in [-1.0_f64, 0.0, 0.5, 1.0] {
            assert_eq!(legendre(0, x), 1.0);
        }
    }

    #[test]
    fn test_p1_is_x() {
        for x in [-1.0_f64, -0.5, 0.0, 0.7, 1.0] {
            assert!(
                (legendre(1, x) - x).abs() < 1e-14,
                "P1({})={}",
                x,
                legendre(1, x)
            );
        }
    }

    #[test]
    fn test_p2_formula() {
        // P2(x) = (3x² - 1) / 2
        for x in [-1.0_f64, -0.5, 0.0, 0.5, 1.0] {
            let expected = (3.0 * x * x - 1.0) / 2.0;
            assert!(
                (legendre(2, x) - expected).abs() < 1e-12,
                "P2({}) expected {} got {}",
                x,
                expected,
                legendre(2, x)
            );
        }
    }

    #[test]
    fn test_p3_known_values() {
        // P3(0) = 0, P3(1) = 1, P3(-1) = -1
        assert!((legendre(3, 0.0)).abs() < 1e-14);
        assert!((legendre(3, 1.0) - 1.0).abs() < 1e-12);
        assert!((legendre(3, -1.0) + 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_pn_at_one_is_one() {
        // Pn(1) = 1 for all n
        for n in 0u32..=8 {
            assert!(
                (legendre(n, 1.0) - 1.0).abs() < 1e-10,
                "P{}(1) = {}",
                n,
                legendre(n, 1.0)
            );
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l016_2__legendre.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__legendre.rs bytes=1711 sha256=45a82a3e648c3d04cb3feda494cc7dffbc561f548438700006e850c411802b71

pub fn legendre(n: u32, x: f64) -> f64 {
    if n == 0 {
        return 1.0;
    }
    if n == 1 {
        return x;
    }
    let mut p0 = 1.0;
    let mut p1 = x;
    for k in 1..n {
        let p2 = ((2 * k + 1) as f64 * x * p1 - k as f64 * p0) / (k + 1) as f64;
        p0 = p1;
        p1 = p2;
    }
    p1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_p0_is_one() {
        for x in [-1.0_f64, 0.0, 0.5, 1.0] {
            assert_eq!(legendre(0, x), 1.0);
        }
    }

    #[test]
    fn test_p1_is_x() {
        for x in [-1.0_f64, -0.5, 0.0, 0.7, 1.0] {
            assert!(
                (legendre(1, x) - x).abs() < 1e-14,
                "P1({})={}",
                x,
                legendre(1, x)
            );
        }
    }

    #[test]
    fn test_p2_formula() {
        for x in [-1.0_f64, -0.5, 0.0, 0.5, 1.0] {
            let expected = (3.0 * x * x - 1.0) / 2.0;
            assert!(
                (legendre(2, x) - expected).abs() < 1e-12,
                "P2({}) expected {} got {}",
                x,
                expected,
                legendre(2, x)
            );
        }
    }

    #[test]
    fn test_p3_known_values() {
        assert!((legendre(3, 0.0)).abs() < 1e-14);
        assert!((legendre(3, 1.0) - 1.0).abs() < 1e-12);
        assert!((legendre(3, -1.0) + 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_pn_at_one_is_one() {
        for n in 0u32..=8 {
            assert!(
                (legendre(n, 1.0) - 1.0).abs() < 1e-10,
                "P{}(1) = {}",
                n,
                legendre(n, 1.0)
            );
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__legendre.rs
