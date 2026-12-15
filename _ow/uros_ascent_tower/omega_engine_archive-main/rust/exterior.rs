use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt;

use crate::obstruction_engine::algebra::differential_graded::DifferentialGradedAlgebra;
use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;
use crate::obstruction_engine::algebra::ring::Ring;

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ExteriorAlgebra<R: Ring> {
    pub dimension: usize,
    _phantom: std::marker::PhantomData<R>,
}

impl<R: Ring> ExteriorAlgebra<R> {
    pub fn new(dimension: usize) -> Self {
        Self {
            dimension,
            _phantom: std::marker::PhantomData,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ExteriorElement<R: Ring> {
    pub terms: HashMap<Vec<usize>, R>,
}

impl<R: Ring> ExteriorElement<R> {
    pub fn new(terms: HashMap<Vec<usize>, R>) -> Self {
        Self { terms }
    }

    pub fn zero() -> Self {
        Self {
            terms: HashMap::new(),
        }
    }

    pub fn basis(index: usize, coefficient: R) -> Self {
        Self {
            terms: HashMap::from([(vec![index], coefficient)]),
        }
    }

    pub fn degree(&self) -> usize {
        self.terms.keys().map(Vec::len).max().unwrap_or(0)
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty() || self.terms.values().all(|coefficient| coefficient.is_zero())
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut terms = self.terms.clone();
        for (basis, coefficient) in &other.terms {
            let entry = terms.entry(basis.clone()).or_insert_with(R::zero);
            *entry = entry.add(coefficient);
        }
        terms.retain(|_, coefficient| !coefficient.is_zero());
        Self { terms }
    }

    pub fn neg(&self) -> Self {
        Self {
            terms: self
                .terms
                .iter()
                .map(|(basis, coefficient)| (basis.clone(), coefficient.neg()))
                .collect(),
        }
    }

    pub fn scale(&self, factor: &R) -> Self {
        Self {
            terms: self
                .terms
                .iter()
                .map(|(basis, coefficient)| (basis.clone(), coefficient.mul(factor)))
                .collect(),
        }
    }

    pub fn wedge(&self, other: &Self) -> Self {
        let mut result = HashMap::new();
        for (left_basis, left_coeff) in &self.terms {
            for (right_basis, right_coeff) in &other.terms {
                if left_basis
                    .iter()
                    .any(|index| right_basis.binary_search(index).is_ok())
                {
                    continue;
                }

                let mut merged = Vec::with_capacity(left_basis.len() + right_basis.len());
                let mut swaps = 0usize;
                let mut i = 0usize;
                let mut j = 0usize;

                while i < left_basis.len() && j < right_basis.len() {
                    if left_basis[i] < right_basis[j] {
                        merged.push(left_basis[i]);
                        i += 1;
                    } else {
                        merged.push(right_basis[j]);
                        swaps += left_basis.len() - i;
                        j += 1;
                    }
                }

                merged.extend_from_slice(&left_basis[i..]);
                merged.extend_from_slice(&right_basis[j..]);

                let sign = if swaps % 2 == 0 {
                    R::one()
                } else {
                    R::one().neg()
                };
                let coeff = left_coeff.mul(right_coeff).mul(&sign);
                let entry = result.entry(merged).or_insert_with(R::zero);
                *entry = entry.add(&coeff);
            }
        }
        result.retain(|_, coefficient| !coefficient.is_zero());
        Self { terms: result }
    }
}

impl<R: Ring> fmt::Display for ExteriorElement<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return write!(f, "0");
        }
        let parts: Vec<String> = self
            .terms
            .iter()
            .map(|(indices, coeff)| {
                if indices.is_empty() {
                    format!("{:?}", coeff)
                } else {
                    let basis = indices
                        .iter()
                        .map(|index| format!("e{}", index))
                        .collect::<Vec<_>>()
                        .join("^");
                    format!("{:?}*{}", coeff, basis)
                }
            })
            .collect();
        write!(f, "{}", parts.join(" + "))
    }
}

impl<R: Ring + Send + Sync> HigherProductAlgebra<R> for ExteriorAlgebra<R> {
    type Element = ExteriorElement<R>;

    fn m1(&self, _a: &Self::Element) -> Self::Element {
        ExteriorElement::zero()
    }
    fn m2(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        a.wedge(b)
    }
    fn m3(&self, _a: &Self::Element, _b: &Self::Element, _c: &Self::Element) -> Self::Element {
        ExteriorElement::zero()
    }
    fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element {
        ExteriorElement::zero()
    }
    fn zero(&self) -> Self::Element {
        ExteriorElement::zero()
    }
    fn degree(&self, a: &Self::Element) -> i32 {
        a.degree() as i32
    }
    fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        a.add(b)
    }
    fn neg(&self, a: &Self::Element) -> Self::Element {
        a.neg()
    }
    fn scale(&self, r: &R, a: &Self::Element) -> Self::Element {
        a.scale(r)
    }
    fn is_zero(&self, a: &Self::Element) -> bool {
        a.is_zero()
    }
}

impl<R: Ring + Send + Sync> DifferentialGradedAlgebra<R> for ExteriorAlgebra<R> {}

#[cfg(test)]
mod tests {
    use super::{ExteriorAlgebra, ExteriorElement};
    use crate::obstruction_engine::algebra::differential_graded::DifferentialGradedAlgebra;
    use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;

    #[test]
    fn exterior_anticommutativity() {
        let algebra: ExteriorAlgebra<i64> = ExteriorAlgebra::new(3);
        let e0 = ExteriorElement::basis(0, 1);
        let e1 = ExteriorElement::basis(1, 1);
        let sum = algebra.add(&algebra.m2(&e0, &e1), &algebra.m2(&e1, &e0));
        assert!(algebra.is_zero(&sum));
    }

    #[test]
    fn exterior_nilpotency() {
        let algebra: ExteriorAlgebra<i64> = ExteriorAlgebra::new(3);
        let e0 = ExteriorElement::basis(0, 1);
        assert!(algebra.is_zero(&algebra.m2(&e0, &e0)));
    }

    #[test]
    fn exterior_associativity() {
        let algebra: ExteriorAlgebra<i64> = ExteriorAlgebra::new(4);
        let e0 = ExteriorElement::basis(0, 1);
        let e1 = ExteriorElement::basis(1, 1);
        let e2 = ExteriorElement::basis(2, 1);
        assert!(algebra.verify_associativity(&e0, &e1, &e2));
    }

    #[test]
    fn wedge_zero_left_is_zero() {
        let z = ExteriorElement::<i64>::zero();
        let e0 = ExteriorElement::basis(0, 1);
        assert!(z.wedge(&e0).is_zero());
    }

    #[test]
    fn wedge_zero_right_is_zero() {
        let e0 = ExteriorElement::<i64>::basis(0, 1);
        let z = ExteriorElement::<i64>::zero();
        assert!(e0.wedge(&z).is_zero());
    }

    #[test]
    fn wedge_repeated_index_annihilates() {
        let e1 = ExteriorElement::<i64>::basis(1, 1);
        assert!(e1.wedge(&e1).is_zero());
    }

    #[test]
    fn wedge_disjoint_basis_merges_sorted() {
        let e0 = ExteriorElement::<i64>::basis(0, 1);
        let e2 = ExteriorElement::<i64>::basis(2, 1);
        let result = e0.wedge(&e2);
        // Should produce e0^e2 with coefficient 1, sorted [0,2]
        assert_eq!(result.terms.len(), 1);
        assert!(result.terms.contains_key(&vec![0, 2]));
        assert_eq!(result.terms[&vec![0, 2]], 1);
    }

    #[test]
    fn scale_zero_gives_zero() {
        let e0 = ExteriorElement::<i64>::basis(0, 5);
        let scaled = e0.scale(&0);
        assert!(scaled.is_zero());
    }

    #[test]
    fn display_zero_is_literal_zero() {
        let z = ExteriorElement::<i64>::zero();
        assert_eq!(format!("{}", z), "0");
    }
}
