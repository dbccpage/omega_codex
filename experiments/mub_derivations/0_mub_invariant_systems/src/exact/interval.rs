// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Invariant Systems
// Ported to Rust from the Apache-2.0 Python `math/interval.py` (modified per Apache-2.0 License section 4(b)).
//! Closed intervals [lo, hi] over exact rationals, with the standard
//! interval-arithmetic add/sub/mul.

use num_rational::BigRational;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lo: BigRational,
    pub hi: BigRational,
}

impl Interval {
    pub fn new(lo: BigRational, hi: BigRational) -> Self {
        Interval { lo, hi }
    }

    pub fn add(&self, other: &Interval) -> Interval {
        Interval::new(&self.lo + &other.lo, &self.hi + &other.hi)
    }

    pub fn sub(&self, other: &Interval) -> Interval {
        Interval::new(&self.lo - &other.hi, &self.hi - &other.lo)
    }

    pub fn mul(&self, other: &Interval) -> Interval {
        let products = [
            &self.lo * &other.lo,
            &self.lo * &other.hi,
            &self.hi * &other.lo,
            &self.hi * &other.hi,
        ];
        let lo = products.iter().min().cloned().unwrap();
        let hi = products.iter().max().cloned().unwrap();
        Interval::new(lo, hi)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: i64) -> BigRational {
        BigRational::new(n.into(), d.into())
    }

    #[test]
    fn mul_spans_extremes_across_zero() {
        // [-2, 3] * [-1, 4] = [min(2,-8,-3,12), max(2,-8,-3,12)] = [-8, 12]
        let a = Interval {
            lo: q(-2, 1),
            hi: q(3, 1),
        };
        let b = Interval {
            lo: q(-1, 1),
            hi: q(4, 1),
        };
        let p = a.mul(&b);
        assert_eq!(p.lo, q(-8, 1));
        assert_eq!(p.hi, q(12, 1));
    }

    #[test]
    fn sub_uses_crossed_bounds() {
        // [1, 2] - [3, 5] = [1-5, 2-3] = [-4, -1]
        let a = Interval {
            lo: q(1, 1),
            hi: q(2, 1),
        };
        let b = Interval {
            lo: q(3, 1),
            hi: q(5, 1),
        };
        let d = a.sub(&b);
        assert_eq!(d.lo, q(-4, 1));
        assert_eq!(d.hi, q(-1, 1));
    }

    #[test]
    fn add_is_componentwise() {
        let a = Interval {
            lo: q(1, 2),
            hi: q(3, 2),
        };
        let b = Interval {
            lo: q(1, 4),
            hi: q(1, 1),
        };
        let s = a.add(&b);
        assert_eq!(s.lo, q(3, 4));
        assert_eq!(s.hi, q(5, 2));
    }
}
