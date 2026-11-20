//! Exact rationals and the text forms the receipts record for them.
//!
//! AuthorityEffect: None.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// An exact rational number.
pub type Q = BigRational;

/// The rational `n / d`. `d` is a nonzero literal at every call site.
pub fn q(n: i64, d: i64) -> Q {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// The integer `n` as a rational.
pub fn qi(n: i64) -> Q {
    BigRational::from_integer(BigInt::from(n))
}

/// Zero.
pub fn q0() -> Q {
    Q::zero()
}

/// One.
pub fn q1() -> Q {
    Q::one()
}

/// `|x|`.
pub fn qabs(x: &Q) -> Q {
    x.abs()
}

/// `2^k` as a rational.
pub fn pow2(k: u32) -> Q {
    BigRational::from_integer(BigInt::one() << k)
}

/// The sum of a sequence of rationals (zero when empty).
pub fn qsum<I: IntoIterator<Item = Q>>(it: I) -> Q {
    it.into_iter().fold(Q::zero(), |a, b| a + b)
}

/// The larger of two rationals.
pub fn qmax(a: Q, b: Q) -> Q {
    if b > a {
        b
    } else {
        a
    }
}

/// The smaller of two rationals.
pub fn qmin(a: Q, b: Q) -> Q {
    if b < a {
        b
    } else {
        a
    }
}

/// The maximum of a nonempty sequence; `None` when it is empty.
pub fn qmax_of<I: IntoIterator<Item = Q>>(it: I) -> Option<Q> {
    it.into_iter().reduce(qmax)
}

/// The minimum of a nonempty sequence; `None` when it is empty.
pub fn qmin_of<I: IntoIterator<Item = Q>>(it: I) -> Option<Q> {
    it.into_iter().reduce(qmin)
}

/// The reduced text `n/d`, or `n` when `d = 1`: the form the receipts store for a rational.
pub fn qs(x: &Q) -> String {
    if x.denom().is_one() {
        x.numer().to_string()
    } else {
        format!("{}/{}", x.numer(), x.denom())
    }
}

/// The text `Fraction(n, d)` with `d` always written: the form the finite-model receipt uses
/// inside a written vector.
pub fn q_repr(x: &Q) -> String {
    format!("Fraction({}, {})", x.numer(), x.denom())
}

/// `floor(x)` for a rational, as an integer.
pub fn qfloor(x: &Q) -> BigInt {
    x.floor().to_integer()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn text_forms() {
        assert_eq!(qs(&q(6, 4)), "3/2");
        assert_eq!(qs(&q(-6, 3)), "-2");
        assert_eq!(qs(&qi(0)), "0");
        assert_eq!(q_repr(&qi(1)), "Fraction(1, 1)");
        assert_eq!(q_repr(&q(-2, 4)), "Fraction(-1, 2)");
    }

    #[test]
    fn floor_and_extrema() {
        assert_eq!(qfloor(&q(41, 2)), BigInt::from(20));
        assert_eq!(qmax_of([q(1, 3), q(1, 2), q(1, 5)]), Some(q(1, 2)));
        assert_eq!(qmin_of(Vec::<Q>::new()), None);
        assert_eq!(pow2(10), qi(1024));
    }
}
