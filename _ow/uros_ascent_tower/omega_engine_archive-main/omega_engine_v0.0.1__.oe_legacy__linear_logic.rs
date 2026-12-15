
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum LinearFormula {
    Atom(String),
    Dual(Box<LinearFormula>),
    Tensor(Box<LinearFormula>, Box<LinearFormula>),
    Par(Box<LinearFormula>, Box<LinearFormula>),
    One, // 1
    Bottom, // ⊥
    With(Box<LinearFormula>, Box<LinearFormula>),
    Plus(Box<LinearFormula>, Box<LinearFormula>),
    Top, // ⊤
    Zero, // 0
    OfCourse(Box<LinearFormula>),
    WhyNot(Box<LinearFormula>),
    Lollipop(Box<LinearFormula>, Box<LinearFormula>),
}

impl LinearFormula {
    pub fn dual(&self) -> Self {
        match self {
            LinearFormula::Atom(a) => LinearFormula::Dual(Box::new(LinearFormula::Atom(a.clone()))),
            LinearFormula::Dual(a) => *a.clone(),
            LinearFormula::Tensor(a, b) => {
                LinearFormula::Par(Box::new(a.dual()), Box::new(b.dual()))
            }
            LinearFormula::Par(a, b) => {
                LinearFormula::Tensor(Box::new(a.dual()), Box::new(b.dual()))
            }
            LinearFormula::One => LinearFormula::Bottom,
            LinearFormula::Bottom => LinearFormula::One,
            LinearFormula::With(a, b) => {
                LinearFormula::Plus(Box::new(a.dual()), Box::new(b.dual()))
            }
            LinearFormula::Plus(a, b) => {
                LinearFormula::With(Box::new(a.dual()), Box::new(b.dual()))
            }
            LinearFormula::Top => LinearFormula::Zero,
            LinearFormula::Zero => LinearFormula::Top,
            LinearFormula::OfCourse(a) => LinearFormula::WhyNot(Box::new(a.dual())),
            LinearFormula::WhyNot(a) => LinearFormula::OfCourse(Box::new(a.dual())),
            LinearFormula::Lollipop(a, b) => {
                LinearFormula::Tensor(Box::new(*a.clone()), Box::new(b.dual()))
            }
        }
    }

    pub fn desugar_lollipop(&self) -> Self {
        match self {
            LinearFormula::Lollipop(a, b) => {
                LinearFormula::Par(Box::new(a.dual()), Box::new(*b.clone()))
            }
            other => other.clone(),
        }
    }

    pub fn is_multiplicative(&self) -> bool {
        match self {
            LinearFormula::Atom(_) | LinearFormula::Dual(_) => true,
            LinearFormula::Tensor(a, b) | LinearFormula::Par(a, b) => {
                a.is_multiplicative() && b.is_multiplicative()
            }
            LinearFormula::One | LinearFormula::Bottom => true,
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_double_dual() {
        let a = LinearFormula::Atom("A".into());
        assert_eq!(a.dual().dual(), a);
    }

    #[test]
    fn test_de_morgan_tensor_par() {
        let a = LinearFormula::Atom("A".into());
        let b = LinearFormula::Atom("B".into());
        let tensor = LinearFormula::Tensor(Box::new(a.clone()), Box::new(b.clone()));
        let dual = tensor.dual();
        assert!(matches!(dual, LinearFormula::Par(_, _)));
    }

    #[test]
    fn test_lollipop_desugar() {
        let a = LinearFormula::Atom("A".into());
        let b = LinearFormula::Atom("B".into());
        let lolli = LinearFormula::Lollipop(Box::new(a), Box::new(b));
        let desugared = lolli.desugar_lollipop();
        assert!(matches!(desugared, LinearFormula::Par(_, _)));
    }
}
