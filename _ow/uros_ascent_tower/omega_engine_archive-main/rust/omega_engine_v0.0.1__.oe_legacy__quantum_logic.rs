
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Projection {
    pub name: String,
    pub eigenvalues: Vec<f64>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OrthomodularElement {
    pub bits: Vec<bool>,
}

impl OrthomodularElement {
    pub fn new(bits: Vec<bool>) -> Self {
        Self { bits }
    }

    pub fn orthocomplement(&self) -> Self {
        Self {
            bits: self.bits.iter().map(|b| !b).collect(),
        }
    }

    pub fn meet(&self, other: &Self) -> Self {
        Self {
            bits: self
                .bits
                .iter()
                .zip(&other.bits)
                .map(|(a, b)| *a && *b)
                .collect(),
        }
    }

    pub fn join(&self, other: &Self) -> Self {
        Self {
            bits: self
                .bits
                .iter()
                .zip(&other.bits)
                .map(|(a, b)| *a || *b)
                .collect(),
        }
    }

    pub fn rank(&self) -> usize {
        self.bits.iter().filter(|&&b| b).count()
    }

    pub fn leq(&self, other: &Self) -> bool {
        self.bits.iter().zip(&other.bits).all(|(a, b)| !a || *b)
    }

    pub fn check_orthomodularity(&self, b: &Self) -> bool {
        if !self.leq(b) {
            return true;
        } // Condition is vacuous
        let rhs = self.join(&self.orthocomplement().meet(b));
        rhs == *b
    }
}

pub fn check_distributivity(
    a: &OrthomodularElement,
    b: &OrthomodularElement,
    c: &OrthomodularElement,
) -> bool {
    let lhs = a.meet(&b.join(c));
    let rhs = a.meet(b).join(&a.meet(c));
    lhs == rhs
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_orthocomplement() {
        let a = OrthomodularElement::new(vec![true, false, true]);
        let a_perp = a.orthocomplement();
        assert_eq!(a_perp.bits, vec![false, true, false]);
        assert_eq!(a.meet(&a_perp).rank(), 0);
        assert_eq!(a.join(&a_perp).rank(), 3);
    }

    #[test]
    fn test_orthomodularity() {
        let a = OrthomodularElement::new(vec![true, false, false]);
        let b = OrthomodularElement::new(vec![true, true, false]);
        assert!(a.check_orthomodularity(&b));
    }
}
