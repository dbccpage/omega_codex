//! $\mathbb{Z}/2\mathbb{Z}$ grading parity and Koszul sign conventions.
//!
//! AuthorityEffect: None.

use core::fmt;
use core::ops::{Add, BitXor};

/// Element of $\mathbb{Z}/2\mathbb{Z}$ representing integer degree parity.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Parity {
    /// Even degree ($d \equiv 0 \pmod{2}$).
    Even,
    /// Odd degree ($d \equiv 1 \pmod{2}$).
    Odd,
}

impl Parity {
    /// Computes the parity of a signed integer degree.
    ///
    /// Uses bit masking (`deg & 1 == 0`) so negative degrees and `isize::MIN`
    /// are handled exactly without overflow or division traps.
    #[inline]
    pub const fn from_degree(deg: isize) -> Self {
        if deg & 1 == 0 {
            Self::Even
        } else {
            Self::Odd
        }
    }

    /// Returns the multiplicative sign associated with this parity:
    /// `+1` for `Even`, `-1` for `Odd`.
    #[inline]
    pub const fn sign(self) -> i64 {
        match self {
            Self::Even => 1,
            Self::Odd => -1,
        }
    }

    /// Returns `true` if `self` is `Parity::Even`.
    #[inline]
    pub const fn is_even(self) -> bool {
        matches!(self, Self::Even)
    }

    /// Returns `true` if `self` is `Parity::Odd`.
    #[inline]
    pub const fn is_odd(self) -> bool {
        matches!(self, Self::Odd)
    }

    /// Returns the opposite parity (`Even -> Odd`, `Odd -> Even`).
    #[inline]
    pub const fn flip(self) -> Self {
        match self {
            Self::Even => Self::Odd,
            Self::Odd => Self::Even,
        }
    }

    /// Computes the Koszul sign $(-1)^{ab}$ for exchanging two graded
    /// elements of integer degrees `a` and `b`: `-1` when both degrees are odd,
    /// and `1` otherwise.
    #[inline]
    pub const fn koszul_sign(a: isize, b: isize) -> i64 {
        if (a & 1 != 0) && (b & 1 != 0) {
            -1
        } else {
            1
        }
    }

    /// Adds two parities in $\mathbb{Z}/2\mathbb{Z}$.
    #[inline]
    pub const fn add_const(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Even, other) => other,
            (Self::Odd, Self::Even) => Self::Odd,
            (Self::Odd, Self::Odd) => Self::Even,
        }
    }
}

impl Add for Parity {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self::Output {
        self.add_const(rhs)
    }
}

impl Add<&Parity> for Parity {
    type Output = Self;

    #[inline]
    fn add(self, rhs: &Self) -> Self::Output {
        self.add_const(*rhs)
    }
}

impl Add<Parity> for &Parity {
    type Output = Parity;

    #[inline]
    fn add(self, rhs: Parity) -> Self::Output {
        (*self).add_const(rhs)
    }
}

impl Add<&Parity> for &Parity {
    type Output = Parity;

    #[inline]
    fn add(self, rhs: &Parity) -> Self::Output {
        (*self).add_const(*rhs)
    }
}

impl BitXor for Parity {
    type Output = Self;

    #[inline]
    fn bitxor(self, rhs: Self) -> Self::Output {
        self.add_const(rhs)
    }
}

impl BitXor<&Parity> for Parity {
    type Output = Self;

    #[inline]
    fn bitxor(self, rhs: &Self) -> Self::Output {
        self.add_const(*rhs)
    }
}

impl BitXor<Parity> for &Parity {
    type Output = Parity;

    #[inline]
    fn bitxor(self, rhs: Parity) -> Self::Output {
        (*self).add_const(rhs)
    }
}

impl BitXor<&Parity> for &Parity {
    type Output = Parity;

    #[inline]
    fn bitxor(self, rhs: &Parity) -> Self::Output {
        (*self).add_const(*rhs)
    }
}

impl fmt::Display for Parity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Even => f.write_str("Even"),
            Self::Odd => f.write_str("Odd"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Parity;
    use std::collections::HashSet;

    #[test]
    fn z2_add_and_bitxor_truth_table() {
        let cases = [
            (Parity::Even, Parity::Even, Parity::Even),
            (Parity::Even, Parity::Odd, Parity::Odd),
            (Parity::Odd, Parity::Even, Parity::Odd),
            (Parity::Odd, Parity::Odd, Parity::Even),
        ];

        for (lhs, rhs, expected) in cases {
            assert_eq!(lhs + rhs, expected);
            assert_eq!(core::ops::Add::add(lhs, &rhs), expected);
            assert_eq!(core::ops::Add::add(&lhs, rhs), expected);
            assert_eq!(core::ops::Add::add(&lhs, &rhs), expected);

            assert_eq!(lhs ^ rhs, expected);
            assert_eq!(core::ops::BitXor::bitxor(lhs, &rhs), expected);
            assert_eq!(core::ops::BitXor::bitxor(&lhs, rhs), expected);
            assert_eq!(core::ops::BitXor::bitxor(&lhs, &rhs), expected);
        }

        // Negative control: Odd + Odd must not remain Odd.
        assert_ne!(Parity::Odd + Parity::Odd, Parity::Odd);
        assert_ne!(Parity::Even + Parity::Odd, Parity::Even);
    }

    #[test]
    fn sign_and_negative_controls() {
        let even_sign: i64 = Parity::Even.sign();
        let odd_sign: i64 = Parity::Odd.sign();
        assert_eq!(even_sign, 1_i64);
        assert_eq!(odd_sign, -1_i64);

        assert_ne!(even_sign, -1_i64);
        assert_ne!(even_sign, 0_i64);
        assert_ne!(odd_sign, 1_i64);
        assert_ne!(odd_sign, 0_i64);
    }

    #[test]
    fn predicates_and_flip_involution() {
        assert!(Parity::Even.is_even());
        assert!(!Parity::Even.is_odd());

        assert!(Parity::Odd.is_odd());
        assert!(!Parity::Odd.is_even());

        for p in [Parity::Even, Parity::Odd] {
            assert_eq!(p.flip().flip(), p);
            assert_ne!(p.flip(), p);
            assert_eq!(p.flip(), p + Parity::Odd);
        }
    }

    #[test]
    fn koszul_sign_truth_table_and_negative_controls() {
        assert_eq!(Parity::koszul_sign(1, 1), -1_i64);
        assert_eq!(Parity::koszul_sign(-1, -3), -1_i64);
        assert_eq!(Parity::koszul_sign(0, 1), 1_i64);
        assert_eq!(Parity::koszul_sign(1, 0), 1_i64);
        assert_eq!(Parity::koszul_sign(0, 0), 1_i64);
        assert_eq!(Parity::koszul_sign(isize::MAX, isize::MIN), 1_i64);
        assert_eq!(Parity::koszul_sign(isize::MAX, isize::MAX), -1_i64);
        assert_eq!(Parity::koszul_sign(isize::MIN, isize::MIN), 1_i64);
        assert_eq!(Parity::koszul_sign(isize::MIN + 1, isize::MIN + 1), -1_i64);

        // Negative controls: odd-odd never yields +1; mixed or even pairs never yield -1.
        assert_ne!(Parity::koszul_sign(1, 1), 1_i64);
        assert_ne!(Parity::koszul_sign(-1, -3), 1_i64);
        assert_ne!(Parity::koszul_sign(0, 1), -1_i64);
        assert_ne!(Parity::koszul_sign(1, 0), -1_i64);
        assert_ne!(Parity::koszul_sign(0, 0), -1_i64);
        assert_ne!(Parity::koszul_sign(isize::MAX, isize::MIN), -1_i64);
        assert_ne!(Parity::koszul_sign(isize::MAX, isize::MAX), 1_i64);
    }

    #[test]
    fn from_degree_handles_signed_and_extremal_degrees() {
        let even_degrees = [0_isize, 2, -2, 4, -4, isize::MIN, isize::MAX - 1];
        let odd_degrees = [1_isize, -1, 3, -3, isize::MAX, isize::MIN + 1];

        for deg in even_degrees {
            let p = Parity::from_degree(deg);
            assert_eq!(p, Parity::Even, "degree {deg} must be Even");
            assert_ne!(p, Parity::Odd);
            assert_eq!(p.sign(), 1_i64);
        }

        for deg in odd_degrees {
            let p = Parity::from_degree(deg);
            assert_eq!(p, Parity::Odd, "degree {deg} must be Odd");
            assert_ne!(p, Parity::Even);
            assert_eq!(p.sign(), -1_i64);
        }
    }

    #[test]
    fn from_degree_is_additive_and_sign_multiplicative_homomorphism() {
        let samples = [-17_isize, -3, -2, -1, 0, 1, 2, 3, 18];
        for &a in &samples {
            for &b in &samples {
                let pa = Parity::from_degree(a);
                let pb = Parity::from_degree(b);
                assert_eq!(Parity::from_degree(a + b), pa + pb);
                assert_eq!(Parity::from_degree(a + b).sign(), pa.sign() * pb.sign());
                assert_eq!(
                    Parity::koszul_sign(a, b),
                    if pa == Parity::Odd && pb == Parity::Odd { -1 } else { 1 }
                );
            }
        }
    }

    #[test]
    fn display_ord_eq_and_hash_consistency() {
        assert_eq!(format!("{}", Parity::Even), "Even");
        assert_eq!(format!("{}", Parity::Odd), "Odd");
        assert_ne!(format!("{}", Parity::Even), "Odd");

        assert!(Parity::Even < Parity::Odd);
        assert_eq!(Parity::Even, Parity::Even);
        assert_ne!(Parity::Even, Parity::Odd);

        let mut set = HashSet::new();
        assert!(set.insert(Parity::Even));
        assert!(set.insert(Parity::Odd));
        assert!(!set.insert(Parity::Even));
        assert_eq!(set.len(), 2);
    }
}
