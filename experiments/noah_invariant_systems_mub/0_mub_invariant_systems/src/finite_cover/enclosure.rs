// SPDX-License-Identifier: Apache-2.0
//! Certified rational-interval enclosures for elements of `Q(zeta_24)`.
//!
//! `zeta = e^{i*pi/12}`, so `zeta^k = cos(pi k/12) + i sin(pi k/12)`. Every such
//! cosine and sine lies in the real subfield `Q(sqrt2, sqrt3, sqrt6)`: it is
//! `q0 + q2*sqrt2 + q3*sqrt3 + q6*sqrt6` with rational `q`. Substituting
//! certified rational interval enclosures of `sqrt2, sqrt3, sqrt6` turns any
//! field element into a pair of rational intervals bracketing its real and
//! imaginary parts. Every bound produced here is certified: endpoints are exact
//! rationals and all rounding is outward.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

use crate::exact::cyclotomic::Cyc;
use crate::exact::interval::Interval;

/// A degenerate interval `[x, x]`.
pub fn ival_point(x: BigRational) -> Interval {
    Interval::new(x.clone(), x)
}

/// Tight square of an interval. `Interval::mul(a, a)` is loose when the
/// interval straddles zero (it can return a negative lower bound); the square
/// of a real number is never negative, so we floor at zero.
pub fn ival_sq(a: &Interval) -> Interval {
    let zero = BigRational::zero();
    let lo2 = &a.lo * &a.lo;
    let hi2 = &a.hi * &a.hi;
    if a.lo > zero {
        Interval::new(lo2, hi2)
    } else if a.hi < zero {
        Interval::new(hi2, lo2)
    } else {
        let hi = if lo2 > hi2 { lo2 } else { hi2 };
        Interval::new(zero, hi)
    }
}

/// Multiply an interval by an exact rational scalar.
pub fn ival_scale(a: &Interval, r: &BigRational) -> Interval {
    let x = &a.lo * r;
    let y = &a.hi * r;
    if x <= y {
        Interval::new(x, y)
    } else {
        Interval::new(y, x)
    }
}

/// Round an interval OUTWARD onto the grid `k/den`. Keeps denominators bounded
/// during long accumulations; widening outward preserves soundness.
pub fn ival_round_out(a: &Interval, den: &BigInt) -> Interval {
    let lo = floor_grid(&a.lo, den);
    let hi = ceil_grid(&a.hi, den);
    Interval::new(lo, hi)
}

fn floor_grid(x: &BigRational, den: &BigInt) -> BigRational {
    let scaled = x * BigRational::from_integer(den.clone());
    BigRational::new(scaled.floor().to_integer(), den.clone())
}

fn ceil_grid(x: &BigRational, den: &BigInt) -> BigRational {
    let scaled = x * BigRational::from_integer(den.clone());
    BigRational::new(scaled.ceil().to_integer(), den.clone())
}

/// Certified enclosure of `sqrt(n)` with denominator `10^prec`:
/// `m/10^prec <= sqrt(n) <= (m+1)/10^prec` where `m = floor(sqrt(n) * 10^prec)`.
pub fn sqrt_enclosure(n: u32, prec: u32) -> Interval {
    let scale = BigInt::from(10u32).pow(prec);
    let target = BigInt::from(n) * &scale * &scale;
    let m = target.sqrt();
    let lo = BigRational::new(m.clone(), scale.clone());
    let hi = BigRational::new(m + BigInt::one(), scale);
    Interval::new(lo, hi)
}

/// Certified enclosures of the three real radicals that generate the subfield.
#[derive(Clone, Debug)]
pub struct Radicals {
    pub sqrt2: Interval,
    pub sqrt3: Interval,
    pub sqrt6: Interval,
}

impl Radicals {
    pub fn new(prec: u32) -> Self {
        Radicals {
            sqrt2: sqrt_enclosure(2, prec),
            sqrt3: sqrt_enclosure(3, prec),
            sqrt6: sqrt_enclosure(6, prec),
        }
    }
}

/// Rational coordinates `(q0, q2, q3, q6)` of `cos(pi k/12)` on the basis
/// `(1, sqrt2, sqrt3, sqrt6)`, as `(numerator, denominator)` pairs, `k = 0..7`.
const COS_TAB: [[(i64, i64); 4]; 8] = [
    [(1, 1), (0, 1), (0, 1), (0, 1)],  // cos 0    = 1
    [(0, 1), (1, 4), (0, 1), (1, 4)],  // cos 15   = (sqrt6+sqrt2)/4
    [(0, 1), (0, 1), (1, 2), (0, 1)],  // cos 30   = sqrt3/2
    [(0, 1), (1, 2), (0, 1), (0, 1)],  // cos 45   = sqrt2/2
    [(1, 2), (0, 1), (0, 1), (0, 1)],  // cos 60   = 1/2
    [(0, 1), (-1, 4), (0, 1), (1, 4)], // cos 75   = (sqrt6-sqrt2)/4
    [(0, 1), (0, 1), (0, 1), (0, 1)],  // cos 90   = 0
    [(0, 1), (1, 4), (0, 1), (-1, 4)], // cos 105  = (sqrt2-sqrt6)/4
];

/// Rational coordinates of `sin(pi k/12)` on the same basis, `k = 0..7`.
const SIN_TAB: [[(i64, i64); 4]; 8] = [
    [(0, 1), (0, 1), (0, 1), (0, 1)],  // sin 0    = 0
    [(0, 1), (-1, 4), (0, 1), (1, 4)], // sin 15   = (sqrt6-sqrt2)/4
    [(1, 2), (0, 1), (0, 1), (0, 1)],  // sin 30   = 1/2
    [(0, 1), (1, 2), (0, 1), (0, 1)],  // sin 45   = sqrt2/2
    [(0, 1), (0, 1), (1, 2), (0, 1)],  // sin 60   = sqrt3/2
    [(0, 1), (1, 4), (0, 1), (1, 4)],  // sin 75   = (sqrt6+sqrt2)/4
    [(1, 1), (0, 1), (0, 1), (0, 1)],  // sin 90   = 1
    [(0, 1), (1, 4), (0, 1), (1, 4)],  // sin 105  = (sqrt6+sqrt2)/4
];

fn combine(coords: &[(i64, i64); 4], rad: &Radicals) -> Interval {
    let q = |t: (i64, i64)| BigRational::new(t.0.into(), t.1.into());
    let mut acc = ival_point(q(coords[0]));
    acc = acc.add(&ival_scale(&rad.sqrt2, &q(coords[1])));
    acc = acc.add(&ival_scale(&rad.sqrt3, &q(coords[2])));
    acc = acc.add(&ival_scale(&rad.sqrt6, &q(coords[3])));
    acc
}

/// Certified `(real, imaginary)` interval enclosure of a field element.
pub fn cyc_re_im(c: &Cyc, rad: &Radicals) -> (Interval, Interval) {
    let zero = || ival_point(BigRational::zero());
    let mut re = zero();
    let mut im = zero();
    for (k, coeff) in c.a.iter().enumerate() {
        if coeff.is_zero() {
            continue;
        }
        re = re.add(&ival_scale(&combine(&COS_TAB[k], rad), coeff));
        im = im.add(&ival_scale(&combine(&SIN_TAB[k], rad), coeff));
    }
    (re, im)
}

/// Width `hi - lo` of an interval.
pub fn ival_width(a: &Interval) -> BigRational {
    &a.hi - &a.lo
}

/// True when the interval certainly excludes `x` (so a box can be pruned).
pub fn ival_excludes(a: &Interval, x: &BigRational) -> bool {
    a.lo > *x || a.hi < *x
}

/// Absolute value of a rational (helper for reporting).
pub fn rat_abs(x: &BigRational) -> BigRational {
    x.abs()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact::cyclotomic::{icyc, ri, sqrt2 as cyc_sqrt2, Cyc};

    fn rad() -> Radicals {
        Radicals::new(40)
    }

    #[test]
    fn sqrt_enclosure_brackets_the_root() {
        let s2 = sqrt_enclosure(2, 30);
        // lo^2 <= 2 <= hi^2, and the bracket is tight.
        assert!(&s2.lo * &s2.lo <= BigRational::from_integer(2.into()));
        assert!(&s2.hi * &s2.hi >= BigRational::from_integer(2.into()));
        assert!(ival_width(&s2) < BigRational::new(1.into(), 1_000_000_000u64.into()));
    }

    #[test]
    fn tight_square_is_nonnegative_across_zero() {
        let a = Interval::new(
            BigRational::from_integer((-2).into()),
            BigRational::from_integer(3.into()),
        );
        let s = ival_sq(&a);
        assert!(s.lo.is_zero(), "square must floor at zero");
        assert_eq!(s.hi, BigRational::from_integer(9.into()));
        // The generic product is loose here (it returns a negative lower bound).
        assert!(a.mul(&a).lo < BigRational::zero());
    }

    #[test]
    fn square_of_positive_interval_is_exact() {
        let a = Interval::new(
            BigRational::from_integer(2.into()),
            BigRational::from_integer(3.into()),
        );
        let s = ival_sq(&a);
        assert_eq!(s.lo, BigRational::from_integer(4.into()));
        assert_eq!(s.hi, BigRational::from_integer(9.into()));
    }

    #[test]
    fn enclosure_of_one_is_one() {
        let (re, im) = cyc_re_im(&Cyc::rat(ri(1)), &rad());
        assert!(re.lo <= BigRational::one() && re.hi >= BigRational::one());
        assert!(im.lo <= BigRational::zero() && im.hi >= BigRational::zero());
    }

    #[test]
    fn enclosure_of_i_is_imaginary() {
        let (re, im) = cyc_re_im(&icyc(), &rad());
        assert!(re.lo <= BigRational::zero() && re.hi >= BigRational::zero());
        assert!(im.lo <= BigRational::one() && im.hi >= BigRational::one());
    }

    #[test]
    fn enclosure_of_sqrt2_brackets_1_414() {
        let (re, _im) = cyc_re_im(&cyc_sqrt2(), &rad());
        let lo = BigRational::new(1414.into(), 1000.into());
        let hi = BigRational::new(1415.into(), 1000.into());
        assert!(re.lo >= lo && re.hi <= hi, "sqrt2 enclosure off: {re:?}");
    }

    #[test]
    fn round_out_widens_and_bounds_denominator() {
        let den = BigInt::from(1000);
        let a = Interval::new(
            BigRational::new(1.into(), 3.into()),
            BigRational::new(2.into(), 3.into()),
        );
        let r = ival_round_out(&a, &den);
        assert!(r.lo <= a.lo && r.hi >= a.hi, "rounding must widen outward");
        assert!(r.lo.denom() <= &den && r.hi.denom() <= &den);
    }
}
