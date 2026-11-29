//! Canonical i128 rationals with checked native component products.

use num_rational::Ratio;

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum RationalI128Error {
    #[error("rational denominator is zero")]
    ZeroDenominator,
    #[error("the magnitude of {value} does not fit in i128")]
    MagnitudeOverflow { value: i128 },
    #[error("rational component multiplication exceeds i128")]
    ProductOverflow,
}

/// Reduced native rational with a positive denominator and checked arithmetic.
///
/// Construction refuses either i128 minimum before upstream normalization,
/// even if reduction could fit. Products check normalized native components
/// before reduction, retaining refusal when cross-cancellation could fit.
#[derive(Debug, Clone, Copy)]
pub struct CheckedRationalI128(Ratio<i128>);

impl CheckedRationalI128 {
    /// Guard zero denominator, then numerator/denominator magnitudes, then reduce.
    pub fn try_new(numer: i128, denom: i128) -> Result<Self, RationalI128Error> {
        if denom == 0 {
            return Err(RationalI128Error::ZeroDenominator);
        }
        if numer == i128::MIN {
            return Err(RationalI128Error::MagnitudeOverflow { value: numer });
        }
        if denom == i128::MIN {
            return Err(RationalI128Error::MagnitudeOverflow { value: denom });
        }
        Ok(Self(Ratio::new(numer, denom)))
    }

    /// Return canonical numerator and positive denominator.
    pub fn into_parts(self) -> (i128, i128) {
        self.0.into_raw()
    }

    /// Check numerator product, denominator product, then result construction.
    ///
    /// Component overflow is refused before any cross-cancellation. A native
    /// product equal to i128::MIN is refused by the final constructor.
    pub fn checked_mul(self, rhs: Self) -> Result<Self, RationalI128Error> {
        let numer = self
            .0
            .numer()
            .checked_mul(*rhs.0.numer())
            .ok_or(RationalI128Error::ProductOverflow)?;
        let denom = self
            .0
            .denom()
            .checked_mul(*rhs.0.denom())
            .ok_or(RationalI128Error::ProductOverflow)?;
        Self::try_new(numer, denom)
    }
}

impl PartialEq for CheckedRationalI128 {
    fn eq(&self, rhs: &Self) -> bool {
        self.0.numer() == rhs.0.numer() && self.0.denom() == rhs.0.denom()
    }
}

impl Eq for CheckedRationalI128 {}

#[cfg(test)]
mod tests {
    use super::*;

    // A bounded representative search checks rational equality by cross products.
    fn small_oracle(numer: i128, denom: i128) -> (i128, i128) {
        assert!((-16..=16).contains(&numer));
        assert!((-16..=16).contains(&denom) && denom != 0);
        for d in 1..=16 {
            for n in -16..=16 {
                if n * denom == numer * d {
                    return (n, d);
                }
            }
        }
        panic!("bounded input has no representative");
    }

    #[test]
    fn literal_sign_zero_full_width_and_equality_cases() {
        let wide = 1i128 << 100;
        for (n, d, expected) in [
            (2, 4, (1, 2)),
            (-2, 4, (-1, 2)),
            (2, -4, (-1, 2)),
            (-2, -4, (1, 2)),
            (0, -i128::MAX, (0, 1)),
            (i128::MAX, i128::MAX, (1, 1)),
            (-i128::MAX, i128::MAX, (-1, 1)),
            (i128::MAX, 1, (i128::MAX, 1)),
            (wide * 3, wide * 5, (3, 5)),
        ] {
            assert_eq!(
                CheckedRationalI128::try_new(n, d).unwrap().into_parts(),
                expected
            );
        }
        assert_eq!(
            CheckedRationalI128::try_new(2, 4),
            CheckedRationalI128::try_new(1, 2)
        );
        assert_ne!(
            CheckedRationalI128::try_new(i128::MAX, i128::MAX - 1),
            CheckedRationalI128::try_new(i128::MAX - 1, i128::MAX)
        );
    }

    #[test]
    fn constructor_refusals_precede_zero_and_equal_part_reduction() {
        for (n, d) in [(0, 0), (i128::MIN, 0)] {
            assert_eq!(
                CheckedRationalI128::try_new(n, d),
                Err(RationalI128Error::ZeroDenominator)
            );
        }
        for (n, d) in [
            (i128::MIN, 2),
            (0, i128::MIN),
            (i128::MIN, i128::MIN),
            (1, i128::MIN),
        ] {
            assert_eq!(
                CheckedRationalI128::try_new(n, d),
                Err(RationalI128Error::MagnitudeOverflow { value: i128::MIN })
            );
        }
    }

    #[test]
    fn checked_products_keep_literal_parts() {
        for (a, b, expected) in [
            ((2, 3), (9, 4), (3, 2)),
            ((-3, 5), (5, 7), (-3, 7)),
            ((1, -2), (-2, 3), (1, 3)),
            ((0, 1), (-i128::MAX, 1), (0, 1)),
            ((i128::MAX, 1), (1, 1), (i128::MAX, 1)),
        ] {
            let left = CheckedRationalI128::try_new(a.0, a.1).unwrap();
            let right = CheckedRationalI128::try_new(b.0, b.1).unwrap();
            assert_eq!(left.checked_mul(right).unwrap().into_parts(), expected);
        }
    }

    #[test]
    fn uncancelled_product_bounds_and_minimum_output_are_retained() {
        use num_traits::CheckedMul;
        let upstream_left = Ratio::new(i128::MAX, 2);
        let upstream_right = Ratio::new(2, i128::MAX);
        assert_eq!(
            CheckedMul::checked_mul(&upstream_left, &upstream_right),
            Some(Ratio::new(1, 1))
        );
        for (a, b) in [
            ((i128::MAX, 2), (2, i128::MAX)),
            ((i128::MAX, 1), (2, 1)),
            ((1, i128::MAX), (1, 2)),
            ((-(1i128 << 126), 3), (2, i128::MAX)),
        ] {
            let left = CheckedRationalI128::try_new(a.0, a.1).unwrap();
            let right = CheckedRationalI128::try_new(b.0, b.1).unwrap();
            assert_eq!(
                left.checked_mul(right),
                Err(RationalI128Error::ProductOverflow)
            );
        }
        let left = CheckedRationalI128::try_new(-(1i128 << 126), 1).unwrap();
        let right = CheckedRationalI128::try_new(2, 1).unwrap();
        assert_eq!(
            left.checked_mul(right),
            Err(RationalI128Error::MagnitudeOverflow { value: i128::MIN })
        );
    }

    #[test]
    fn bounded_normalization_matches_independent_representatives() {
        for n in -8..=8 {
            for d in -8..=8 {
                if d != 0 {
                    assert_eq!(
                        CheckedRationalI128::try_new(n, d).unwrap().into_parts(),
                        small_oracle(n, d)
                    );
                }
            }
        }
    }

    #[test]
    fn bounded_products_match_independent_representatives() {
        for n1 in -4..=4 {
            for d1 in 1..=4 {
                for n2 in -4..=4 {
                    for d2 in 1..=4 {
                        let left = CheckedRationalI128::try_new(n1, d1).unwrap();
                        let right = CheckedRationalI128::try_new(n2, d2).unwrap();
                        assert_eq!(
                            left.checked_mul(right).unwrap().into_parts(),
                            small_oracle(n1 * n2, d1 * d2)
                        );
                    }
                }
            }
        }
    }
}
