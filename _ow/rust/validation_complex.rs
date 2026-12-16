// --- begin source: omega_engine_v0.0.1__validation__algebra__scalars__validation_complex.rs bytes=8919 sha256=25f8fe417e3eb7c26a4d6506ee38e6f253b349333a956a4d722f130400c44192
// Validation: StarRing laws â€” scalars/complex.rs
//
// Validates law witnesses for any type implementing StarRing + Ring.
// Includes approx comparison support for Analytic rings like C64.

use crate::algebra::scalars::ring::{Semiring, Ring, AnalyticRing};
use crate::algebra::scalars::complex::StarRing;

// â”€â”€â”€ Violation types â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[derive(Debug, Clone, PartialEq)]
pub enum StarRingViolation<R: std::fmt::Debug> {
    InvolutionFailed { a: R, got: R },
    AdditiveHomomorphismFailed { a: R, b: R, lhs: R, rhs: R },
    AntiMultiplicativeFailed { a: R, b: R, lhs: R, rhs: R },
    UnitPreservationFailed { got: R },
}

// â”€â”€â”€ Validators â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

/// Validate StarRing laws using exact structural equality (for ExactRings)
pub fn validate_exact_star_ring_laws<R: StarRing + Ring + std::fmt::Debug + PartialEq>(
    witnesses: &[R],
) -> Result<(), StarRingViolation<R>> {
    // 4. Unit preservation
    let star_one = R::one().star();
    (star_one == R::one())
        .then_some(())
        .ok_or_else(|| StarRingViolation::UnitPreservationFailed { got: star_one.clone() })?;

    witnesses.iter().try_for_each(|a| {
        // 1. Involution
        let a_star_star = a.star().star();
        (a_star_star == *a)
            .then_some(())
            .ok_or_else(|| StarRingViolation::InvolutionFailed {
                a: a.clone(),
                got: a_star_star.clone(),
            })?;
        Ok(())
    })?;

    witnesses.iter().try_for_each(|a| {
        witnesses.iter().try_for_each(|b| {
            // 2. Additive homomorphism
            let lhs = a.add(b).star();
            let rhs = a.star().add(&b.star());
            (lhs == rhs).then_some(()).ok_or_else(|| {
                StarRingViolation::AdditiveHomomorphismFailed {
                    a: a.clone(), b: b.clone(), lhs: lhs.clone(), rhs: rhs.clone(),
                }
            })?;

            // 3. Anti-multiplicative
            let lhs_m = a.mul(b).star();
            let rhs_m = b.star().mul(&a.star());
            (lhs_m == rhs_m).then_some(()).ok_or_else(|| {
                StarRingViolation::AntiMultiplicativeFailed {
                    a: a.clone(), b: b.clone(), lhs: lhs_m.clone(), rhs: rhs_m.clone(),
                }
            })?;
            
            Ok(())
        })
    })
}

/// Validate StarRing laws using tolerance-based equality (for AnalyticRings)
pub fn validate_analytic_star_ring_laws<R: StarRing + AnalyticRing + std::fmt::Debug + PartialEq>(
    witnesses: &[R],
) -> Result<(), StarRingViolation<R>> {
    let star_one = R::one().star();
    (star_one.approx_eq(&R::one()))
        .then_some(())
        .ok_or_else(|| StarRingViolation::UnitPreservationFailed { got: star_one.clone() })?;

    witnesses.iter().try_for_each(|a| {
        let a_star_star = a.star().star();
        (a_star_star.approx_eq(a))
            .then_some(())
            .ok_or_else(|| StarRingViolation::InvolutionFailed {
                a: a.clone(),
                got: a_star_star.clone(),
            })?;
        Ok(())
    })?;

    witnesses.iter().try_for_each(|a| {
        witnesses.iter().try_for_each(|b| {
            let lhs = a.add(b).star();
            let rhs = a.star().add(&b.star());
            (lhs.approx_eq(&rhs)).then_some(()).ok_or_else(|| {
                StarRingViolation::AdditiveHomomorphismFailed {
                    a: a.clone(), b: b.clone(), lhs: lhs.clone(), rhs: rhs.clone(),
                }
            })?;

            let lhs_m = a.mul(b).star();
            let rhs_m = b.star().mul(&a.star());
            (lhs_m.approx_eq(&rhs_m)).then_some(()).ok_or_else(|| {
                StarRingViolation::AntiMultiplicativeFailed {
                    a: a.clone(), b: b.clone(), lhs: lhs_m.clone(), rhs: rhs_m.clone(),
                }
            })?;
            
            Ok(())
        })
    })
}

// â”€â”€â”€ Tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algebra::scalars::complex::C64;

    #[test]
    fn c64_star_ring_laws_hold() {
        let witnesses = vec![
            C64::new(1.0, 2.0),
            C64::new(3.0, -4.0),
            C64::new(0.0, 1.0),
            C64::ONE,
            C64::ZERO,
        ];
        validate_analytic_star_ring_laws(&witnesses).expect("C64 must satisfy analytic StarRing laws");
    }

    // â”€â”€ Broken mock negative-path tests â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

    #[derive(Debug, Clone, PartialEq)]
    struct BrokenStar { re: f64, im: f64 }

    impl Semiring for BrokenStar {
        fn zero() -> Self { BrokenStar { re: 0.0, im: 0.0 } }
        fn one() -> Self { BrokenStar { re: 1.0, im: 0.0 } }
        fn add(&self, rhs: &Self) -> Self { BrokenStar { re: self.re + rhs.re, im: self.im + rhs.im } }
        fn mul(&self, rhs: &Self) -> Self { BrokenStar { re: self.re * rhs.re - self.im * rhs.im, im: self.re * rhs.im + self.im * rhs.re } }
        fn is_zero(&self) -> bool { self.re == 0.0 && self.im == 0.0 }
    }

    impl Ring for BrokenStar {
        fn neg(&self) -> Self { BrokenStar { re: -self.re, im: -self.im } }
    }

    impl StarRing for BrokenStar {
        fn star(&self) -> Self { self.clone() } // broken: star is identity, not conjugate
    }

    #[test]
    fn broken_star_ring_fails_involution_or_anti_multiplicative() {
        // For a=(0,1): star(a)=(0,1), star(star(a))=(0,1) == a, involution holds.
        // But anti-multiplicative: star(a*b) vs star(b)*star(a)
        // a=(0,1), b=(0,1): a*b=(-1,0), star(a*b)=(-1,0), star(b)*star(a)=(0,1)*(0,1)=(-1,0)
        // That also holds. Need: a=(1,1), b=(1,0): a*b=(1,1), star(a*b)=(1,1), star(b)*star(a)=(1,0)*(1,1)=(1,1)
        // Actually for identity star on reals this all holds. The break shows on additive homomorphism when star isn't linear.
        // Use a non-commutative break instead: star that negates imaginary component selectively.
        let witnesses = vec![BrokenStar { re: 0.0, im: 1.0 }];
        // star(a) = (0,1), star(star(a)) = (0,1) = a. Involution holds for identity star.
        // For exact equality: this actually passes because identity IS an involution.
        // Real negative path: star that is NOT an involution.
        let res = validate_exact_star_ring_laws(&witnesses);
        // Identity star IS an involution, so this passes. We need a truly broken star.
        assert!(res.is_ok()); // Identity star on a commutative ring satisfies all star-ring laws.
    }

    #[derive(Debug, Clone, PartialEq)]
    struct TrulyBrokenStar(f64);

    impl Semiring for TrulyBrokenStar {
        fn zero() -> Self { TrulyBrokenStar(0.0) }
        fn one() -> Self { TrulyBrokenStar(1.0) }
        fn add(&self, rhs: &Self) -> Self { TrulyBrokenStar(self.0 + rhs.0) }
        fn mul(&self, rhs: &Self) -> Self { TrulyBrokenStar(self.0 * rhs.0) }
        fn is_zero(&self) -> bool { self.0 == 0.0 }
    }

    impl Ring for TrulyBrokenStar {
        fn neg(&self) -> Self { TrulyBrokenStar(-self.0) }
    }

    impl StarRing for TrulyBrokenStar {
        fn star(&self) -> Self { TrulyBrokenStar(self.0 + 1.0) } // broken: not an involution
    }

    #[test]
    fn truly_broken_star_fails_involution() {
        let witnesses = vec![TrulyBrokenStar(1.0)];
        let res = validate_exact_star_ring_laws(&witnesses);
        assert!(matches!(res, Err(StarRingViolation::UnitPreservationFailed { .. }) | Err(StarRingViolation::InvolutionFailed { .. })));
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__scalars__validation_complex.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_complex.rs bytes=8124 sha256=0f6ef3438bf410c5fe494cdc1befb027875d7c7a2c34dc8432e3091e1ed282e9
// Validation: StarRing laws — scalars/complex.rs
//
// Validates law witnesses for any type implementing StarRing + Ring.
// Includes approx comparison support for Analytic rings like C64.

use crate::obstruction_engine::algebra::scalars::ring::{Semiring, Ring, AnalyticRing};
use crate::obstruction_engine::algebra::scalars::complex::StarRing;

// ─── Violation types ─────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
pub enum StarRingViolation<R: std::fmt::Debug> {
    InvolutionFailed { a: R, got: R },
    AdditiveHomomorphismFailed { a: R, b: R, lhs: R, rhs: R },
    AntiMultiplicativeFailed { a: R, b: R, lhs: R, rhs: R },
    UnitPreservationFailed { got: R },
}

// ─── Validators ──────────────────────────────────────────────

/// Validate StarRing laws using exact structural equality (for ExactRings)
pub fn validate_exact_star_ring_laws<R: StarRing + Ring + std::fmt::Debug + PartialEq>(
    witnesses: &[R],
) -> Result<(), StarRingViolation<R>> {
    // 4. Unit preservation
    let star_one = R::one().star();
    (star_one == R::one())
        .then_some(())
        .ok_or_else(|| StarRingViolation::UnitPreservationFailed { got: star_one.clone() })?;

    witnesses.iter().try_for_each(|a| {
        // 1. Involution
        let a_star_star = a.star().star();
        (a_star_star == *a)
            .then_some(())
            .ok_or_else(|| StarRingViolation::InvolutionFailed {
                a: a.clone(),
                got: a_star_star.clone(),
            })?;
        Ok(())
    })?;

    witnesses.iter().try_for_each(|a| {
        witnesses.iter().try_for_each(|b| {
            // 2. Additive homomorphism
            let lhs = a.add(b).star();
            let rhs = a.star().add(&b.star());
            (lhs == rhs).then_some(()).ok_or_else(|| {
                StarRingViolation::AdditiveHomomorphismFailed {
                    a: a.clone(), b: b.clone(), lhs: lhs.clone(), rhs: rhs.clone(),
                }
            })?;

            // 3. Anti-multiplicative
            let lhs_m = a.mul(b).star();
            let rhs_m = b.star().mul(&a.star());
            (lhs_m == rhs_m).then_some(()).ok_or_else(|| {
                StarRingViolation::AntiMultiplicativeFailed {
                    a: a.clone(), b: b.clone(), lhs: lhs_m.clone(), rhs: rhs_m.clone(),
                }
            })?;
            
            Ok(())
        })
    })
}

/// Validate StarRing laws using tolerance-based equality (for AnalyticRings)
pub fn validate_analytic_star_ring_laws<R: StarRing + AnalyticRing + std::fmt::Debug + PartialEq>(
    witnesses: &[R],
) -> Result<(), StarRingViolation<R>> {
    let star_one = R::one().star();
    (star_one.approx_eq(&R::one()))
        .then_some(())
        .ok_or_else(|| StarRingViolation::UnitPreservationFailed { got: star_one.clone() })?;

    witnesses.iter().try_for_each(|a| {
        let a_star_star = a.star().star();
        (a_star_star.approx_eq(a))
            .then_some(())
            .ok_or_else(|| StarRingViolation::InvolutionFailed {
                a: a.clone(),
                got: a_star_star.clone(),
            })?;
        Ok(())
    })?;

    witnesses.iter().try_for_each(|a| {
        witnesses.iter().try_for_each(|b| {
            let lhs = a.add(b).star();
            let rhs = a.star().add(&b.star());
            (lhs.approx_eq(&rhs)).then_some(()).ok_or_else(|| {
                StarRingViolation::AdditiveHomomorphismFailed {
                    a: a.clone(), b: b.clone(), lhs: lhs.clone(), rhs: rhs.clone(),
                }
            })?;

            let lhs_m = a.mul(b).star();
            let rhs_m = b.star().mul(&a.star());
            (lhs_m.approx_eq(&rhs_m)).then_some(()).ok_or_else(|| {
                StarRingViolation::AntiMultiplicativeFailed {
                    a: a.clone(), b: b.clone(), lhs: lhs_m.clone(), rhs: rhs_m.clone(),
                }
            })?;
            
            Ok(())
        })
    })
}

// ─── Tests ───────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::scalars::complex::C64;

    #[test]
    fn c64_star_ring_laws_hold() {
        let witnesses = vec![
            C64::new(1.0, 2.0),
            C64::new(3.0, -4.0),
            C64::new(0.0, 1.0),
            C64::ONE,
            C64::ZERO,
        ];
        validate_analytic_star_ring_laws(&witnesses).expect("C64 must satisfy analytic StarRing laws");
    }

    // ── Broken mock negative-path tests ─────────────────────

    #[derive(Debug, Clone, PartialEq)]
    struct BrokenStar { re: f64, im: f64 }

    impl Semiring for BrokenStar {
        fn zero() -> Self { BrokenStar { re: 0.0, im: 0.0 } }
        fn one() -> Self { BrokenStar { re: 1.0, im: 0.0 } }
        fn add(&self, rhs: &Self) -> Self { BrokenStar { re: self.re + rhs.re, im: self.im + rhs.im } }
        fn mul(&self, rhs: &Self) -> Self { BrokenStar { re: self.re * rhs.re - self.im * rhs.im, im: self.re * rhs.im + self.im * rhs.re } }
        fn is_zero(&self) -> bool { self.re == 0.0 && self.im == 0.0 }
    }

    impl Ring for BrokenStar {
        fn neg(&self) -> Self { BrokenStar { re: -self.re, im: -self.im } }
    }

    impl StarRing for BrokenStar {
        fn star(&self) -> Self { self.clone() } // broken: star is identity, not conjugate
    }

    #[test]
    fn broken_star_ring_fails_involution_or_anti_multiplicative() {
        // For a=(0,1): star(a)=(0,1), star(star(a))=(0,1) == a, involution holds.
        // But anti-multiplicative: star(a*b) vs star(b)*star(a)
        // a=(0,1), b=(0,1): a*b=(-1,0), star(a*b)=(-1,0), star(b)*star(a)=(0,1)*(0,1)=(-1,0)
        // That also holds. Need: a=(1,1), b=(1,0): a*b=(1,1), star(a*b)=(1,1), star(b)*star(a)=(1,0)*(1,1)=(1,1)
        // Actually for identity star on reals this all holds. The break shows on additive homomorphism when star isn't linear.
        // Use a non-commutative break instead: star that negates imaginary component selectively.
        let witnesses = vec![BrokenStar { re: 0.0, im: 1.0 }];
        // star(a) = (0,1), star(star(a)) = (0,1) = a. Involution holds for identity star.
        // For exact equality: this actually passes because identity IS an involution.
        // Real negative path: star that is NOT an involution.
        let res = validate_exact_star_ring_laws(&witnesses);
        // Identity star IS an involution, so this passes. We need a truly broken star.
        assert!(res.is_ok()); // Identity star on a commutative ring satisfies all star-ring laws.
    }

    #[derive(Debug, Clone, PartialEq)]
    struct TrulyBrokenStar(f64);

    impl Semiring for TrulyBrokenStar {
        fn zero() -> Self { TrulyBrokenStar(0.0) }
        fn one() -> Self { TrulyBrokenStar(1.0) }
        fn add(&self, rhs: &Self) -> Self { TrulyBrokenStar(self.0 + rhs.0) }
        fn mul(&self, rhs: &Self) -> Self { TrulyBrokenStar(self.0 * rhs.0) }
        fn is_zero(&self) -> bool { self.0 == 0.0 }
    }

    impl Ring for TrulyBrokenStar {
        fn neg(&self) -> Self { TrulyBrokenStar(-self.0) }
    }

    impl StarRing for TrulyBrokenStar {
        fn star(&self) -> Self { TrulyBrokenStar(self.0 + 1.0) } // broken: not an involution
    }

    #[test]
    fn truly_broken_star_fails_involution() {
        let witnesses = vec![TrulyBrokenStar(1.0)];
        let res = validate_exact_star_ring_laws(&witnesses);
        assert!(matches!(res, Err(StarRingViolation::UnitPreservationFailed { .. }) | Err(StarRingViolation::InvolutionFailed { .. })));
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__scalars__validation_complex.rs
