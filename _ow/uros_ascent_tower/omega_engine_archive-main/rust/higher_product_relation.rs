use std::marker::PhantomData;

use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;
use crate::obstruction_engine::algebra::ring::Ring;

pub struct HigherProductRelationChecker<R: Ring, A: HigherProductAlgebra<R>> {
    _phantom: PhantomData<(R, A)>,
}

impl<R: Ring, A: HigherProductAlgebra<R>> HigherProductRelationChecker<R, A> {
    pub fn check_n1(algebra: &A, a: &A::Element) -> bool {
        algebra.verify_differential(a)
    }

    pub fn check_n2(algebra: &A, a: &A::Element, b: &A::Element) -> bool {
        algebra.verify_leibniz(a, b)
    }

    pub fn check_n3(algebra: &A, a: &A::Element, b: &A::Element, c: &A::Element) -> bool {
        let sign_a = if algebra.degree(a).rem_euclid(2) == 1 {
            R::one().neg()
        } else {
            R::one()
        };
        let sign_ab = if (algebra.degree(a) + algebra.degree(b)).rem_euclid(2) == 1 {
            R::one().neg()
        } else {
            R::one()
        };
        let terms = [
            algebra.m1(&algebra.m3(a, b, c)),
            algebra.m2(&algebra.m2(a, b), c),
            algebra.neg(&algebra.m2(a, &algebra.m2(b, c))),
            algebra.m3(&algebra.m1(a), b, c),
            algebra.scale(&sign_a, &algebra.m3(a, &algebra.m1(b), c)),
            algebra.scale(&sign_ab, &algebra.m3(a, b, &algebra.m1(c))),
        ];
        let sum = terms
            .into_iter()
            .fold(algebra.zero(), |acc, term| algebra.add(&acc, &term));
        algebra.is_zero(&sum)
    }
}

#[cfg(test)]
mod tests {
    use super::HigherProductRelationChecker;
    use crate::obstruction_engine::algebra::exterior::{ExteriorAlgebra, ExteriorElement};
    use crate::obstruction_engine::algebra::polynomial::{
        TruncatedPolynomial, TruncatedPolynomialAlgebra,
    };

    #[test]
    fn strict_polynomial_satisfies_n3_relation() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(8, 1);
        let x = TruncatedPolynomial::monomial(1, 1, 8, 1);
        let x2 = TruncatedPolynomial::monomial(1, 2, 8, 1);
        let one = TruncatedPolynomial::one(8, 1);
        assert!(HigherProductRelationChecker::check_n3(
            &algebra, &x, &x2, &one
        ));
    }

    #[test]
    fn strict_exterior_satisfies_n3_relation() {
        let algebra: ExteriorAlgebra<i64> = ExteriorAlgebra::new(3);
        let e0 = ExteriorElement::basis(0, 1);
        let e1 = ExteriorElement::basis(1, 1);
        let e2 = ExteriorElement::basis(2, 1);
        assert!(HigherProductRelationChecker::check_n3(
            &algebra, &e0, &e1, &e2
        ));
    }
}
