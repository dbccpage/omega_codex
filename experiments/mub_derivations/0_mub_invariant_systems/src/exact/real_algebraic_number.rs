// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Invariant Systems
// Ported to Rust from the Apache-2.0 Python `math/real_algebraic_number.py` (modified per Apache-2.0 License section 4(b)).
//! A real algebraic number as a minimal polynomial plus an isolating interval
//! (coefficients low-degree first). `refine` bisects the interval.

use num_rational::BigRational;
use num_traits::{Signed, Zero};

#[derive(Clone, Debug, PartialEq)]
pub struct RealAlgebraicNumber {
    /// Coefficients low-degree first: min_poly[k] multiplies x^k.
    pub min_poly: Vec<BigRational>,
    pub lo: BigRational,
    pub hi: BigRational,
}

#[derive(Debug, PartialEq, Eq)]
pub struct NotIsolating;

impl RealAlgebraicNumber {
    /// Construct, verifying the interval brackets a root: p(lo)*p(hi) <= 0.
    pub fn new(
        min_poly: Vec<BigRational>,
        lo: BigRational,
        hi: BigRational,
    ) -> Result<Self, NotIsolating> {
        let r = RealAlgebraicNumber { min_poly, lo, hi };
        let prod = r.eval_poly(&r.lo) * r.eval_poly(&r.hi);
        if prod.is_positive() {
            return Err(NotIsolating);
        }
        Ok(r)
    }

    /// Horner evaluation with coefficients low-degree first.
    pub fn eval_poly(&self, x: &BigRational) -> BigRational {
        let mut val = BigRational::zero();
        for c in self.min_poly.iter().rev() {
            val = val * x + c;
        }
        val
    }

    /// One bisection step of the isolating interval. If an endpoint is already an
    /// exact root, collapse to it (a rational root must not be bisected away).
    pub fn refine(&mut self) {
        let val_lo = self.eval_poly(&self.lo);
        if val_lo.is_zero() {
            self.hi = self.lo.clone();
            return;
        }
        let val_hi = self.eval_poly(&self.hi);
        if val_hi.is_zero() {
            self.lo = self.hi.clone();
            return;
        }
        let mid = (&self.lo + &self.hi) / BigRational::from_integer(2.into());
        let val_mid = self.eval_poly(&mid);
        if val_mid.is_zero() {
            self.lo = mid.clone();
            self.hi = mid;
            return;
        }
        if (val_lo * &val_mid).is_negative() {
            self.hi = mid;
        } else {
            self.lo = mid;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: i64) -> BigRational {
        BigRational::new(n.into(), d.into())
    }

    // sqrt(2): x^2 - 2, isolated in (1, 2).
    fn sqrt2() -> RealAlgebraicNumber {
        RealAlgebraicNumber::new(vec![q(-2, 1), q(0, 1), q(1, 1)], q(1, 1), q(2, 1)).unwrap()
    }

    #[test]
    fn rejects_non_isolating_interval() {
        // (2, 3) does not bracket a root of x^2 - 2.
        let r = RealAlgebraicNumber::new(vec![q(-2, 1), q(0, 1), q(1, 1)], q(2, 1), q(3, 1));
        assert_eq!(r, Err(NotIsolating));
    }

    #[test]
    fn refine_narrows_around_sqrt2() {
        let mut r = sqrt2();
        for _ in 0..20 {
            r.refine();
        }
        // lo^2 <= 2 <= hi^2, and the bracket is tight (< 1e-5 wide).
        assert!(&r.lo * &r.lo <= q(2, 1));
        assert!(&r.hi * &r.hi >= q(2, 1));
        assert!(&r.hi - &r.lo < q(1, 100000));
    }

    #[test]
    fn refine_collapses_on_exact_rational_root() {
        // Root exactly at the lower endpoint: min_poly x - 1 = [-1, 1], interval [1, 2].
        // P(1) = 0, so refine must collapse to [1, 1] — NOT bisect the root away to [3/2, 2].
        let mut r = RealAlgebraicNumber::new(vec![q(-1, 1), q(1, 1)], q(1, 1), q(2, 1)).unwrap();
        r.refine();
        assert_eq!(r.lo, q(1, 1));
        assert_eq!(r.hi, q(1, 1));
    }

    #[test]
    fn eval_poly_is_horner_low_first() {
        // p(x) = -2 + 0*x + 1*x^2; p(3) = 7.
        let r = sqrt2();
        assert_eq!(r.eval_poly(&q(3, 1)), q(7, 1));
    }
}
