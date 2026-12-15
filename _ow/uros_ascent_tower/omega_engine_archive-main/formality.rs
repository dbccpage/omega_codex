use std::marker::PhantomData;

use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;
use crate::obstruction_engine::algebra::ring::Ring;

#[derive(Debug, Clone, PartialEq)]
pub enum FormalityResult {
    LikelyFormal {
        checked_up_to: usize,
    },
    NotFormal {
        obstruction_level: usize,
        witness: String,
    },
}

pub struct FormalityChecker<R: Ring, A: HigherProductAlgebra<R>> {
    _phantom: PhantomData<(R, A)>,
}

impl<R: Ring, A: HigherProductAlgebra<R>> FormalityChecker<R, A> {
    pub fn check_vanishing_on_cohomology(
        algebra: &A,
        cocycles: &[A::Element],
        max_n: usize,
    ) -> FormalityResult {
        if max_n >= 3 && cocycles.len() >= 3 {
            for i in 0..cocycles.len() {
                for j in 0..cocycles.len() {
                    for k in 0..cocycles.len() {
                        if !algebra.is_zero(&algebra.m3(&cocycles[i], &cocycles[j], &cocycles[k])) {
                            return FormalityResult::NotFormal {
                                obstruction_level: 3,
                                witness: format!(
                                    "m_3 non-trivial on cocycle triple ({}, {}, {})",
                                    i, j, k
                                ),
                            };
                        }
                    }
                }
            }
        }

        for n in 4..=max_n {
            if cocycles.len() < n {
                continue;
            }
            let elements: Vec<_> = cocycles.iter().take(n).cloned().collect();
            if !algebra.is_zero(&algebra.m_n(n, &elements)) {
                return FormalityResult::NotFormal {
                    obstruction_level: n,
                    witness: format!("m_{} non-trivial on cocycle tuple", n),
                };
            }
        }

        FormalityResult::LikelyFormal {
            checked_up_to: max_n,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{FormalityChecker, FormalityResult};
    use crate::obstruction_engine::algebra::polynomial::{
        TruncatedPolynomial, TruncatedPolynomialAlgebra,
    };

    #[test]
    fn returns_likely_formal_when_all_m3_and_mn_vanish() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let cocycles = vec![
            TruncatedPolynomial::one(4, 2),
            TruncatedPolynomial::monomial(1, 1, 4, 2),
            TruncatedPolynomial::monomial(1, 2, 4, 2),
        ];
        match FormalityChecker::check_vanishing_on_cohomology(&algebra, &cocycles, 5) {
            FormalityResult::LikelyFormal { checked_up_to } => {
                assert_eq!(checked_up_to, 5);
            }
            FormalityResult::NotFormal {
                obstruction_level,
                witness,
            } => {
                panic!(
                    "Expected LikelyFormal, got NotFormal at level {} with witness: {}",
                    obstruction_level, witness
                );
            }
        }
    }

    #[test]
    fn checked_up_to_equals_requested_max_n_on_success() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let cocycles = vec![
            TruncatedPolynomial::one(4, 2),
            TruncatedPolynomial::monomial(1, 1, 4, 2),
            TruncatedPolynomial::monomial(1, 2, 4, 2),
        ];
        let result = FormalityChecker::check_vanishing_on_cohomology(&algebra, &cocycles, 3);
        assert_eq!(result, FormalityResult::LikelyFormal { checked_up_to: 3 });
    }

    #[test]
    fn empty_cocycle_list_returns_likely_formal() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let cocycles: Vec<TruncatedPolynomial<i64>> = vec![];
        let result = FormalityChecker::check_vanishing_on_cohomology(&algebra, &cocycles, 10);
        assert_eq!(result, FormalityResult::LikelyFormal { checked_up_to: 10 });
    }

    #[test]
    fn max_n_below_3_skips_higher_checks() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let cocycles = vec![
            TruncatedPolynomial::one(4, 2),
            TruncatedPolynomial::monomial(1, 1, 4, 2),
            TruncatedPolynomial::monomial(1, 2, 4, 2),
        ];
        let result = FormalityChecker::check_vanishing_on_cohomology(&algebra, &cocycles, 2);
        assert_eq!(result, FormalityResult::LikelyFormal { checked_up_to: 2 });
    }

    #[test]
    fn ignores_n_when_cocycle_count_too_small() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        // Only 2 cocycles: too few for m3 check (needs >=3) and too few for m4+
        let cocycles = vec![
            TruncatedPolynomial::one(4, 2),
            TruncatedPolynomial::monomial(1, 1, 4, 2),
        ];
        let result = FormalityChecker::check_vanishing_on_cohomology(&algebra, &cocycles, 10);
        assert_eq!(result, FormalityResult::LikelyFormal { checked_up_to: 10 });
    }
}
