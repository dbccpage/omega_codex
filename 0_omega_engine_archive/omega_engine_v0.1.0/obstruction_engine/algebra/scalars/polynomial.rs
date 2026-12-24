use serde::{Deserialize, Serialize};

use crate::obstruction_engine::algebra::differential_graded::DifferentialGradedAlgebra;
use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;
use crate::obstruction_engine::algebra::ring::Ring;

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct TruncatedPolynomialAlgebra<R: Ring> {
    pub truncation: usize,
    pub generator_degree: i32,
    _phantom: std::marker::PhantomData<R>,
}

impl<R: Ring> TruncatedPolynomialAlgebra<R> {
    pub fn new(truncation: usize, generator_degree: i32) -> Self {
        Self {
            truncation,
            generator_degree,
            _phantom: std::marker::PhantomData,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TruncatedPolynomial<R: Ring> {
    pub coeffs: Vec<R>,
    pub gen_degree: i32,
}

impl<R: Ring> TruncatedPolynomial<R> {
    pub fn new(coeffs: Vec<R>, gen_degree: i32) -> Self {
        Self { coeffs, gen_degree }
    }

    pub fn zero(n: usize, gen_degree: i32) -> Self {
        Self {
            coeffs: vec![R::zero(); n],
            gen_degree,
        }
    }

    pub fn one(n: usize, gen_degree: i32) -> Self {
        let coeffs = std::iter::once(R::one())
            .chain(std::iter::repeat(R::zero()).take(n.saturating_sub(1)))
            .collect();
        Self { coeffs, gen_degree }
    }

    pub fn monomial(c: R, k: usize, n: usize, gen_degree: i32) -> Self {
        let coeffs = (0..n)
            .map(|i| if i == k { c.clone() } else { R::zero() })
            .collect();
        Self { coeffs, gen_degree }
    }

    pub fn total_degree(&self) -> Option<usize> {
        (0..self.coeffs.len())
            .rev()
            .find(|&i| !self.coeffs[i].is_zero())
    }

    pub fn graded_degree(&self) -> i32 {
        match self.total_degree() {
            Some(k) => k as i32 * self.gen_degree,
            None => 0,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.coeffs.iter().all(|c| c.is_zero())
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            coeffs: self
                .coeffs
                .iter()
                .zip(other.coeffs.iter())
                .map(|(a, b)| a.add(b))
                .collect(),
            gen_degree: self.gen_degree,
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            coeffs: self.coeffs.iter().map(Ring::neg).collect(),
            gen_degree: self.gen_degree,
        }
    }

    pub fn scale(&self, r: &R) -> Self {
        Self {
            coeffs: self.coeffs.iter().map(|c| c.mul(r)).collect(),
            gen_degree: self.gen_degree,
        }
    }

    pub fn mul_truncated(&self, other: &Self, truncation: usize) -> Self {
        let mut coeffs = vec![R::zero(); truncation];
        for i in 0..self.coeffs.len() {
            for j in 0..other.coeffs.len() {
                if i + j < truncation {
                    coeffs[i + j] = coeffs[i + j].add(&self.coeffs[i].mul(&other.coeffs[j]));
                }
            }
        }
        Self {
            coeffs,
            gen_degree: self.gen_degree,
        }
    }
}

impl<R: Ring + Send + Sync> HigherProductAlgebra<R> for TruncatedPolynomialAlgebra<R> {
    type Element = TruncatedPolynomial<R>;

    fn m1(&self, _a: &Self::Element) -> Self::Element {
        TruncatedPolynomial::zero(self.truncation, self.generator_degree)
    }

    fn m2(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        a.mul_truncated(b, self.truncation)
    }

    fn m3(&self, _a: &Self::Element, _b: &Self::Element, _c: &Self::Element) -> Self::Element {
        self.zero()
    }

    fn m_n(&self, _n: usize, _elements: &[Self::Element]) -> Self::Element {
        self.zero()
    }

    fn zero(&self) -> Self::Element {
        TruncatedPolynomial::zero(self.truncation, self.generator_degree)
    }

    fn degree(&self, a: &Self::Element) -> i32 {
        a.graded_degree()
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

impl<R: Ring + Send + Sync> DifferentialGradedAlgebra<R> for TruncatedPolynomialAlgebra<R> {}

#[cfg(test)]
mod tests {
    use super::{TruncatedPolynomial, TruncatedPolynomialAlgebra};
    use crate::obstruction_engine::algebra::differential_graded::DifferentialGradedAlgebra;
    use crate::obstruction_engine::algebra::higher_product_algebra::HigherProductAlgebra;

    #[test]
    fn truncated_polynomial_differential_squares_to_zero() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let x = TruncatedPolynomial::monomial(1, 1, 4, 2);
        assert!(algebra.verify_differential(&x));
    }

    #[test]
    fn truncated_polynomial_leibniz() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(4, 2);
        let x = TruncatedPolynomial::monomial(1, 1, 4, 2);
        let x2 = TruncatedPolynomial::monomial(1, 2, 4, 2);
        assert!(algebra.verify_leibniz(&x, &x2));
    }

    #[test]
    fn truncated_polynomial_associativity() {
        let algebra: TruncatedPolynomialAlgebra<i64> = TruncatedPolynomialAlgebra::new(8, 1);
        let x = TruncatedPolynomial::monomial(1, 1, 8, 1);
        let x2 = TruncatedPolynomial::monomial(1, 2, 8, 1);
        let x3 = TruncatedPolynomial::monomial(1, 3, 8, 1);
        assert!(algebra.verify_associativity(&x, &x2, &x3));
    }
}
