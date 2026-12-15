use std::fmt;

use crate::obstruction_engine::algebra::ring::Ring;

pub trait HigherProductAlgebra<R: Ring>: Clone + Send + Sync {
    type Element: Clone + PartialEq + fmt::Debug;

    fn m1(&self, a: &Self::Element) -> Self::Element;
    fn m2(&self, a: &Self::Element, b: &Self::Element) -> Self::Element;
    fn m3(&self, a: &Self::Element, b: &Self::Element, c: &Self::Element) -> Self::Element;
    fn m_n(&self, n: usize, elements: &[Self::Element]) -> Self::Element;
    fn zero(&self) -> Self::Element;
    fn degree(&self, a: &Self::Element) -> i32;
    fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element;
    fn neg(&self, a: &Self::Element) -> Self::Element;
    fn scale(&self, r: &R, a: &Self::Element) -> Self::Element;
    fn is_zero(&self, a: &Self::Element) -> bool;

    fn verify_differential(&self, a: &Self::Element) -> bool {
        self.is_zero(&self.m1(&self.m1(a)))
    }

    fn verify_leibniz(&self, a: &Self::Element, b: &Self::Element) -> bool {
        let sign = if self.degree(a).rem_euclid(2) == 1 {
            R::one().neg()
        } else {
            R::one()
        };
        let lhs = self.m1(&self.m2(a, b));
        let rhs = self.add(
            &self.m2(&self.m1(a), b),
            &self.scale(&sign, &self.m2(a, &self.m1(b))),
        );
        self.is_zero(&self.add(&lhs, &self.neg(&rhs)))
    }
}
