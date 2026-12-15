
use serde::{Deserialize, Serialize};

pub use crate::ascent::lambdas::l097::linear::Parity;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize, Default)]
pub enum Grade {
    Zero,

    #[default]
    One,

    Omega,

    Parity(Parity),

    Nat(u64),

    Interval(u64, u64),

    Var(String),

    Sum(Box<Grade>, Box<Grade>),

    Product(Box<Grade>, Box<Grade>),
}

impl Grade {
    pub fn allows_zero(&self) -> bool {
        match self {
            Grade::Zero => true,
            Grade::Omega => true,
            Grade::Interval(lo, _) => *lo == 0,
            _ => false,
        }
    }

    pub fn is_linear(&self) -> bool {
        match self {
            Grade::One => true,
            Grade::Interval(1, 1) => true,
            _ => false,
        }
    }

    pub fn is_unrestricted(&self) -> bool {
        matches!(self, Grade::Omega)
    }

    pub fn add(&self, other: &Grade) -> Grade {
        match (self, other) {
            (Grade::Zero, g) | (g, Grade::Zero) => g.clone(),
            (Grade::Omega, _) | (_, Grade::Omega) => Grade::Omega,
            (Grade::One, Grade::One) => Grade::Nat(2),
            (Grade::Nat(a), Grade::Nat(b)) => Grade::Nat(a + b),
            (Grade::Parity(p1), Grade::Parity(p2)) => Grade::Parity(p1.compose(*p2)),
            (a, b) => Grade::Sum(Box::new(a.clone()), Box::new(b.clone())),
        }
    }

    pub fn mul(&self, other: &Grade) -> Grade {
        match (self, other) {
            (Grade::Zero, _) | (_, Grade::Zero) => Grade::Zero,
            (Grade::One, g) | (g, Grade::One) => g.clone(),
            (Grade::Omega, Grade::Omega) => Grade::Omega,
            (Grade::Nat(a), Grade::Nat(b)) => Grade::Nat(a * b),
            (Grade::Parity(p1), Grade::Parity(p2)) => {
                let result = match (p1, p2) {
                    (Parity::Odd, Parity::Odd) => Parity::Odd,
                    _ => Parity::Even,
                };
                Grade::Parity(result)
            }
            (a, b) => Grade::Product(Box::new(a.clone()), Box::new(b.clone())),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GradedType {
    pub grade: Grade,

    pub inner_type: String,
}

impl GradedType {
    pub fn new(grade: Grade, inner_type: &str) -> Self {
        GradedType {
            grade,
            inner_type: inner_type.to_string(),
        }
    }

    pub fn linear(inner_type: &str) -> Self {
        GradedType::new(Grade::One, inner_type)
    }

    pub fn unrestricted(inner_type: &str) -> Self {
        GradedType::new(Grade::Omega, inner_type)
    }

    pub fn with_parity(parity: Parity, inner_type: &str) -> Self {
        GradedType::new(Grade::Parity(parity), inner_type)
    }

    pub fn compose(&self, other: &GradedType) -> GradedType {
        GradedType {
            grade: self.grade.mul(&other.grade),
            inner_type: format!("({}, {})", self.inner_type, other.inner_type),
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GradedArrow {
    pub input: GradedType,

    pub output: String,

    pub usage: Grade,
}

impl GradedArrow {
    pub fn new(input: GradedType, output: &str, usage: Grade) -> Self {
        GradedArrow {
            input,
            output: output.to_string(),
            usage,
        }
    }

    pub fn linear(input: &str, output: &str) -> Self {
        GradedArrow::new(GradedType::linear(input), output, Grade::One)
    }
}

pub trait GradedMonad {
    type Grade;
    type Repr<A>;

    fn pure<A>(a: A) -> Self::Repr<A>;

    fn bind<A, B, F>(ma: Self::Repr<A>, f: F) -> Self::Repr<B>
    where
        F: FnOnce(A) -> Self::Repr<B>;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parity_composition() {
        assert_eq!(Parity::Even.compose(Parity::Even), Parity::Even);
        assert_eq!(Parity::Even.compose(Parity::Odd), Parity::Odd);
        assert_eq!(Parity::Odd.compose(Parity::Even), Parity::Odd);
        assert_eq!(Parity::Odd.compose(Parity::Odd), Parity::Even);
    }

    #[test]
    fn test_koszul_sign() {
        assert_eq!(Parity::Even.koszul_sign(Parity::Even), 1);
        assert_eq!(Parity::Even.koszul_sign(Parity::Odd), 1);
        assert_eq!(Parity::Odd.koszul_sign(Parity::Even), 1);
        assert_eq!(Parity::Odd.koszul_sign(Parity::Odd), -1);
    }

    #[test]
    fn test_grade_semiring() {
        let g1 = Grade::One;
        let g2 = Grade::One;
        assert_eq!(g1.add(&g2), Grade::Nat(2));

        let parity = Grade::Parity(Parity::Odd);
        assert_eq!(parity.mul(&parity), Grade::Parity(Parity::Odd));
    }

    #[test]
    fn test_graded_type() {
        let fermionic = GradedType::with_parity(Parity::Odd, "Spinor");
        assert!(matches!(fermionic.grade, Grade::Parity(Parity::Odd)));
    }
}
