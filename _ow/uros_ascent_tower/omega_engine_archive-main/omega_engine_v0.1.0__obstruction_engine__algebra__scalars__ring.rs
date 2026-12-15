use std::fmt;

// ============================================================================
// Semiring: additive commutative monoid + multiplicative monoid + distributivity
// ============================================================================

pub trait Semiring: Clone + PartialEq + fmt::Debug {
    fn zero() -> Self;
    fn one() -> Self;
    fn add(&self, rhs: &Self) -> Self;
    fn mul(&self, rhs: &Self) -> Self;
    fn is_zero(&self) -> bool;
}

// ============================================================================
// Ring: Semiring + additive inverse
// ============================================================================

pub trait Ring: Semiring {
    fn neg(&self) -> Self;

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }
}

// ============================================================================
// Field: Ring + multiplicative inverse (for nonzero elements)
// ============================================================================

pub trait Field: Ring {
    /// Multiplicative inverse. Returns None if zero or non-invertible.
    fn try_inv(&self) -> Option<Self>;

    fn try_div(&self, other: &Self) -> Option<Self> {
        let inv = other.try_inv()?;
        Some(self.mul(&inv))
    }
}

// ============================================================================
// Epistemic/Safety Markers
// ============================================================================

/// Marker trait for mathematically exact rings (e.g. GF(2), Rationals, bounded integers).
/// Equality must mean mathematical equality. No floating point tolerance.
pub trait ExactRing: Ring {}

/// Marker trait for analytic rings (e.g. f64, C64).
/// Real-world physics, but mathematically unsafe for exact homological proofs.
pub trait AnalyticRing: Ring {
    fn tolerance() -> f64;
    fn approx_eq(&self, other: &Self) -> bool;
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A dummy exact field Z5 for testing the trait bounds and defaults.
    #[derive(Debug, Clone, PartialEq)]
    struct Z5(u8);

    impl Semiring for Z5 {
        fn zero() -> Self {
            Z5(0)
        }
        fn one() -> Self {
            Z5(1)
        }
        fn add(&self, rhs: &Self) -> Self {
            Z5((self.0 + rhs.0) % 5)
        }
        fn mul(&self, rhs: &Self) -> Self {
            Z5((self.0 * rhs.0) % 5)
        }
        fn is_zero(&self) -> bool {
            self.0 == 0
        }
    }

    impl Ring for Z5 {
        fn neg(&self) -> Self {
            Z5((5 - self.0) % 5)
        }
    }

    impl Field for Z5 {
        fn try_inv(&self) -> Option<Self> {
            match self.0 {
                1 => Some(Z5(1)),
                2 => Some(Z5(3)),
                3 => Some(Z5(2)),
                4 => Some(Z5(4)),
                _ => None,
            }
        }
    }

    impl ExactRing for Z5 {}

    #[test]
    fn z5_is_exact_field() {
        let a = Z5(2);
        let b = Z5(4);

        let sum = a.add(&b); // 2 + 4 = 1 mod 5
        assert_eq!(sum, Z5(1));

        let diff = a.sub(&b); // 2 - 4 = 3 mod 5
        assert_eq!(diff, Z5(3));

        let inv = a.try_inv().unwrap(); // 2^-1 = 3
        assert_eq!(inv, Z5(3));

        let div = a.try_div(&b).unwrap(); // 2 / 4 = 2 * 4 = 3
        assert_eq!(div, Z5(3));

        assert!(Z5::zero().try_inv().is_none());
    }
}
