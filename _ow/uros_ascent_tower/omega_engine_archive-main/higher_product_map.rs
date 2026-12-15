use std::marker::PhantomData;

use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;
use crate::obstruction_engine::algebra::ring::Ring;

pub trait HigherProductMap<
    R: Ring + Send + Sync,
    A: HigherProductAlgebra<R>,
    B: HigherProductAlgebra<R>,
>: Clone + Send + Sync
{
    fn f1(&self, source: &A, target: &B, a: &A::Element) -> B::Element;
    fn f2(&self, source: &A, target: &B, a: &A::Element, b: &A::Element) -> B::Element;
}

#[derive(Clone)]
pub struct ComposedAlgebraMap<R, A, B, C, F, G>
where
    R: Ring + Send + Sync,
    A: HigherProductAlgebra<R>,
    B: HigherProductAlgebra<R>,
    C: HigherProductAlgebra<R>,
    F: HigherProductMap<R, A, B>,
    G: HigherProductMap<R, B, C>,
{
    f: F,
    g: G,
    middle: B,
    _phantom: PhantomData<(R, A, C)>,
}

impl<R, A, B, C, F, G> ComposedAlgebraMap<R, A, B, C, F, G>
where
    R: Ring + Send + Sync,
    A: HigherProductAlgebra<R>,
    B: HigherProductAlgebra<R>,
    C: HigherProductAlgebra<R>,
    F: HigherProductMap<R, A, B>,
    G: HigherProductMap<R, B, C>,
{
    pub fn new(f: F, g: G, middle: B) -> Self {
        Self {
            f,
            g,
            middle,
            _phantom: PhantomData,
        }
    }
}

impl<R, A, B, C, F, G> HigherProductMap<R, A, C> for ComposedAlgebraMap<R, A, B, C, F, G>
where
    R: Ring + Send + Sync,
    A: HigherProductAlgebra<R>,
    B: HigherProductAlgebra<R>,
    C: HigherProductAlgebra<R>,
    F: HigherProductMap<R, A, B>,
    G: HigherProductMap<R, B, C>,
{
    fn f1(&self, source: &A, target: &C, a: &A::Element) -> C::Element {
        let image = self.f.f1(source, &self.middle, a);
        self.g.f1(&self.middle, target, &image)
    }

    fn f2(&self, source: &A, target: &C, a: &A::Element, b: &A::Element) -> C::Element {
        let term1 = self
            .g
            .f1(&self.middle, target, &self.f.f2(source, &self.middle, a, b));
        let term2 = self.g.f2(
            &self.middle,
            target,
            &self.f.f1(source, &self.middle, a),
            &self.f.f1(source, &self.middle, b),
        );
        target.add(&term1, &term2)
    }
}

#[cfg(test)]
mod tests {
    use super::{ComposedAlgebraMap, HigherProductMap};
    use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;
    use crate::obstruction_engine::algebra::polynomial::{
        TruncatedPolynomial, TruncatedPolynomialAlgebra,
    };
    use crate::obstruction_engine::algebra::ring::Ring;

    #[derive(Clone)]
    struct IdentityMap;

    impl<R: Ring + Send + Sync, A: HigherProductAlgebra<R>> HigherProductMap<R, A, A> for IdentityMap {
        fn f1(&self, _source: &A, _target: &A, a: &A::Element) -> A::Element {
            a.clone()
        }

        fn f2(&self, _source: &A, target: &A, _a: &A::Element, _b: &A::Element) -> A::Element {
            target.zero()
        }
    }

    #[derive(Clone)]
    struct ShiftMap;

    impl<R: Ring + Send + Sync, A: HigherProductAlgebra<R>> HigherProductMap<R, A, A> for ShiftMap {
        fn f1(&self, _source: &A, _target: &A, a: &A::Element) -> A::Element {
            a.clone()
        }

        fn f2(&self, _source: &A, target: &A, _a: &A::Element, _b: &A::Element) -> A::Element {
            target.add(_a, _b)
        }
    }

    #[test]
    fn identity_map_preserves_element() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let x = TruncatedPolynomial::monomial(1, 1, 4, 2);
        let identity = IdentityMap;
        assert_eq!(identity.f1(&algebra, &algebra, &x), x);
    }

    #[test]
    fn composed_identity_map_preserves_element() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let middle_algebra = algebra.clone();
        let x = TruncatedPolynomial::monomial(1, 1, 4, 2);

        let composed = ComposedAlgebraMap::new(IdentityMap, IdentityMap, middle_algebra);
        assert_eq!(HigherProductMap::f1(&composed, &algebra, &algebra, &x), x);
    }

    #[test]
    fn nontrivial_f2_composition() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let middle_algebra = algebra.clone();
        let a = TruncatedPolynomial::monomial(1, 1, 4, 2);
        let b = TruncatedPolynomial::monomial(1, 2, 4, 2);

        let composed = ComposedAlgebraMap::new(ShiftMap, ShiftMap, middle_algebra);

        let term1 = algebra.add(&a, &b);
        let expected = algebra.add(&term1, &term1);

        let result = HigherProductMap::f2(&composed, &algebra, &algebra, &a, &b);
        assert_eq!(result, expected);
    }

    #[test]
    fn composed_map_with_non_default_intermediate() {
        let source_algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let intermediate_algebra: TruncatedPolynomialAlgebra<i64> =
            TruncatedPolynomialAlgebra::new(5, 3);
        let target_algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(6, 4);

        let composed = ComposedAlgebraMap::new(IdentityMap, IdentityMap, intermediate_algebra);
        let _ = composed;
    }
}
