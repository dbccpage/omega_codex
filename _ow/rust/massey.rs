use std::marker::PhantomData;

use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;
use crate::obstruction_engine::algebra::scalars::ring::Ring;

#[derive(Debug, Clone, PartialEq)]
pub enum MasseyError {
    NotCocycle(String),
    NotExact(String),
    InvalidBoundary(String),
}

#[derive(Debug, Clone)]
pub struct MasseyProduct<R: Ring, A: HigherProductAlgebra<R>> {
    pub representative: A::Element,
    pub indeterminacy: Vec<A::Element>,
    _phantom: PhantomData<R>,
}

pub struct MasseyProductComputation<R: Ring, A: HigherProductAlgebra<R>> {
    _phantom: PhantomData<(R, A)>,
}

impl<R: Ring, A: HigherProductAlgebra<R>> MasseyProductComputation<R, A> {
    pub fn compute(
        algebra: &A,
        a: &A::Element,
        b: &A::Element,
        c: &A::Element,
        s: &A::Element,
        t: &A::Element,
    ) -> Result<MasseyProduct<R, A>, MasseyError> {
        if !algebra.is_zero(&algebra.m1(a)) {
            return Err(MasseyError::NotCocycle("a".into()));
        }
        if !algebra.is_zero(&algebra.m1(b)) {
            return Err(MasseyError::NotCocycle("b".into()));
        }
        if !algebra.is_zero(&algebra.m1(c)) {
            return Err(MasseyError::NotCocycle("c".into()));
        }
        if !algebra.is_zero(&algebra.add(&algebra.m1(s), &algebra.neg(&algebra.m2(a, b)))) {
            return Err(MasseyError::InvalidBoundary("ds != a*b".into()));
        }
        if !algebra.is_zero(&algebra.add(&algebra.m1(t), &algebra.neg(&algebra.m2(b, c)))) {
            return Err(MasseyError::InvalidBoundary("dt != b*c".into()));
        }

        let sign = if (algebra.degree(a) + 1).rem_euclid(2) == 1 {
            R::one().neg()
        } else {
            R::one()
        };
        Ok(MasseyProduct {
            representative: algebra
                .add(&algebra.m2(s, c), &algebra.scale(&sign, &algebra.m2(a, t))),
            indeterminacy: vec![],
            _phantom: PhantomData,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{MasseyError, MasseyProductComputation};
    use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;
    use crate::obstruction_engine::algebra::scalars::ring::Ring;

    #[derive(Clone, Debug, PartialEq)]
    struct ScalarAlgebra;

    impl HigherProductAlgebra<i64> for ScalarAlgebra {
        type Element = i64;

        fn m1(&self, a: &Self::Element) -> Self::Element {
            *a
        }
        fn m2(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
            *a * *b
        }
        fn m3(&self, _a: &Self::Element, _b: &Self::Element, _c: &Self::Element) -> Self::Element {
            0
        }
        fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element {
            0
        }
        fn zero(&self) -> Self::Element {
            0
        }
        fn degree(&self, _a: &Self::Element) -> i32 {
            0
        }
        fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
            *a + *b
        }
        fn neg(&self, a: &Self::Element) -> Self::Element {
            -*a
        }
        fn scale(&self, r: &i64, a: &Self::Element) -> Self::Element {
            *r * *a
        }
        fn is_zero(&self, a: &Self::Element) -> bool {
            *a == 0
        }
    }

    #[derive(Clone, Debug, PartialEq)]
    struct ZeroDiffAlgebra;

    impl HigherProductAlgebra<i64> for ZeroDiffAlgebra {
        type Element = i64;

        fn m1(&self, _a: &Self::Element) -> Self::Element {
            0
        }
        fn m2(&self, _a: &Self::Element, _b: &Self::Element) -> Self::Element {
            0
        }
        fn m3(&self, _a: &Self::Element, _b: &Self::Element, _c: &Self::Element) -> Self::Element {
            0
        }
        fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element {
            0
        }
        fn zero(&self) -> Self::Element {
            0
        }
        fn degree(&self, _a: &Self::Element) -> i32 {
            0
        }
        fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
            *a + *b
        }
        fn neg(&self, a: &Self::Element) -> Self::Element {
            -*a
        }
        fn scale(&self, r: &i64, a: &Self::Element) -> Self::Element {
            *r * *a
        }
        fn is_zero(&self, a: &Self::Element) -> bool {
            *a == 0
        }
    }

    #[test]
    fn massey_rejects_invalid_boundary() {
        let algebra = ScalarAlgebra;
        let err = MasseyProductComputation::compute(&algebra, &0, &0, &0, &1, &0).unwrap_err();
        assert_eq!(err, MasseyError::InvalidBoundary("ds != a*b".into()));
    }

    #[test]
    fn massey_rejects_non_cocycle() {
        let algebra = ScalarAlgebra;
        let err = MasseyProductComputation::compute(&algebra, &1, &0, &0, &0, &0).unwrap_err();
        assert_eq!(err, MasseyError::NotCocycle("a".into()));
    }

    #[test]
    fn massey_constructs_representative_for_valid_data() {
        let algebra = ZeroDiffAlgebra;
        let product = MasseyProductComputation::compute(&algebra, &0, &0, &0, &0, &0).unwrap();
        assert_eq!(product.representative, 0);
        assert!(product.indeterminacy.is_empty());
    }
}
