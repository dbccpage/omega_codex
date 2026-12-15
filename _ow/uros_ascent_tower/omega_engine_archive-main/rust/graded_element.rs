use serde::{Deserialize, Serialize};

use crate::obstruction_engine::algebra::ring::Ring;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Parity {
    Even,
    Odd,
}

impl Parity {
    pub fn from_count(count: usize) -> Self {
        if count % 2 == 0 {
            Self::Even
        } else {
            Self::Odd
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct GradedElement<R: Ring> {
    pub coefficient: R,
    pub degree: i32,
    pub symbol: String,
}

impl<R: Ring> GradedElement<R> {
    pub fn new(coefficient: R, degree: i32, symbol: &str) -> Self {
        Self {
            coefficient,
            degree,
            symbol: symbol.to_string(),
        }
    }

    pub fn zero(degree: i32) -> Self {
        Self {
            coefficient: R::zero(),
            degree,
            symbol: "0".to_string(),
        }
    }

    pub fn parity(&self) -> Parity {
        if self.degree.rem_euclid(2) == 0 {
            Parity::Even
        } else {
            Parity::Odd
        }
    }

    pub fn koszul_sign(&self, other: &Self) -> i8 {
        if self.parity() == Parity::Odd && other.parity() == Parity::Odd {
            -1
        } else {
            1
        }
    }

    pub fn scale(&self, factor: &R) -> Self {
        Self {
            coefficient: self.coefficient.mul(factor),
            degree: self.degree,
            symbol: self.symbol.clone(),
        }
    }

    pub fn negate(&self) -> Self {
        Self {
            coefficient: self.coefficient.neg(),
            degree: self.degree,
            symbol: self.symbol.clone(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{GradedElement, Parity};

    #[test]
    fn graded_element_parity() {
        let even: GradedElement<i64> = GradedElement::new(1, 2, "x");
        let odd: GradedElement<i64> = GradedElement::new(1, 3, "y");
        assert_eq!(even.parity(), Parity::Even);
        assert_eq!(odd.parity(), Parity::Odd);
    }

    #[test]
    fn graded_element_koszul_sign() {
        let even: GradedElement<i64> = GradedElement::new(1, 2, "x");
        let odd: GradedElement<i64> = GradedElement::new(1, 3, "y");
        assert_eq!(even.koszul_sign(&even), 1);
        assert_eq!(even.koszul_sign(&odd), 1);
        assert_eq!(odd.koszul_sign(&even), 1);
        assert_eq!(odd.koszul_sign(&odd), -1);
    }

    #[test]
    fn graded_element_scale() {
        let element: GradedElement<i64> = GradedElement::new(2, 1, "x");
        let scaled = element.scale(&3);
        assert_eq!(scaled.coefficient, 6);
        assert_eq!(scaled.degree, 1);
        assert_eq!(scaled.symbol, "x");
    }

    #[test]
    fn graded_element_negate() {
        let element: GradedElement<i64> = GradedElement::new(2, 1, "x");
        let negated = element.negate();
        assert_eq!(negated.coefficient, -2);
        assert_eq!(negated.degree, 1);
        assert_eq!(negated.symbol, "x");
    }
}
