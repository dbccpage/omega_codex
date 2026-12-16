// --- begin source: omega_engine_v0/graded_modal.rs bytes=9328 sha256=2cee95bda5aae9a0e499b2616d41fd36bb6af001bba8427df283c774007b5328
//! Graded Modal Types for Quantitative Type Theory
//!
//! Implements graded modal types that track resource usage, enabling
//! the type system to reason about quantities like:
//! - How many times a variable is used (linearity)
//! - Fermion parity (Z₂ grading for FSP)
//! - Sensitivity bounds (differential privacy)
//!
//! # Categorical Semantics
//!
//! Graded types are modeled as graded comonads. A graded type □_r A
//! represents a value of type A with grade r, where r comes from a
//! graded semiring.
//!
//! # FSP Integration
//!
//! Z₂ grading tracks fermion parity through computations. The Koszul
//! sign rule (−1)^{|a|·|b|} emerges from grade composition.

use serde::{Deserialize, Serialize};

/// Parity (Z₂) for fermion grading
///
/// In the Fermion Sign Problem, every object has a parity:
/// - `Even`: Bosonic (commutes with everything)
/// - `Odd`: Fermionic (anticommutes with other fermions)
///
/// The Koszul sign rule: swapping two odd elements introduces a (-1) factor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Parity {
    /// Even parity (bosonic)
    Even,
    /// Odd parity (fermionic)
    Odd,
}

impl Parity {
    /// Compose parities (XOR / addition mod 2)
    pub fn compose(&self, other: &Parity) -> Parity {
        match (self, other) {
            (Parity::Even, p) | (p, Parity::Even) => *p,
            (Parity::Odd, Parity::Odd) => Parity::Even,
        }
    }

    /// Flip parity
    pub fn flip(&self) -> Parity {
        match self {
            Parity::Even => Parity::Odd,
            Parity::Odd => Parity::Even,
        }
    }

    /// Get the sign factor (-1)^parity
    pub fn sign(&self) -> i8 {
        match self {
            Parity::Even => 1,
            Parity::Odd => -1,
        }
    }

    /// Koszul sign for swapping two graded elements
    /// Returns (-1)^{|a|·|b|}
    pub fn koszul_sign(a: Parity, b: Parity) -> i8 {
        match (a, b) {
            (Parity::Odd, Parity::Odd) => -1,
            _ => 1,
        }
    }
}

impl Default for Parity {
    fn default() -> Self {
        Parity::Even
    }
}

impl std::ops::Add for Parity {
    type Output = Parity;

    fn add(self, rhs: Self) -> Self::Output {
        self.compose(&rhs)
    }
}

impl std::ops::Mul for Parity {
    type Output = Parity;

    fn mul(self, rhs: Self) -> Self::Output {
        // Multiplication in Z₂: both must be odd for product to be odd
        match (self, rhs) {
            (Parity::Odd, Parity::Odd) => Parity::Odd,
            _ => Parity::Even,
        }
    }
}

/// Grade annotations for graded modal types
///
/// Grades come from a semiring (with +, ×, 0, 1) that tracks usage:
/// - Linearity: how many times a variable is used
/// - Parity: Z₂ for fermion grading
/// - Sensitivity: real numbers for differential privacy
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Grade {
    /// Zero usage (can be discarded)
    Zero,

    /// Exactly one usage (linear)
    One,

    /// Unbounded usage (unrestricted)
    Omega,

    /// Z₂ parity (for FSP)
    Parity(Parity),

    /// Natural number usage count
    Nat(u64),

    /// Interval [lo, hi] of allowed usages
    Interval(u64, u64),

    /// Named grade variable (for polymorphism)
    Var(String),

    /// Grade sum: r + s
    Sum(Box<Grade>, Box<Grade>),

    /// Grade product: r × s
    Product(Box<Grade>, Box<Grade>),
}

impl Grade {
    /// Check if this grade allows zero usage
    pub fn allows_zero(&self) -> bool {
        match self {
            Grade::Zero => true,
            Grade::Omega => true,
            Grade::Interval(lo, _) => *lo == 0,
            _ => false,
        }
    }

    /// Check if this grade requires exactly one usage
    pub fn is_linear(&self) -> bool {
        match self {
            Grade::One => true,
            Grade::Interval(1, 1) => true,
            _ => false,
        }
    }

    /// Check if this grade is unrestricted
    pub fn is_unrestricted(&self) -> bool {
        matches!(self, Grade::Omega)
    }

    /// Compose grades (addition in the semiring)
    pub fn add(&self, other: &Grade) -> Grade {
        match (self, other) {
            (Grade::Zero, g) | (g, Grade::Zero) => g.clone(),
            (Grade::Omega, _) | (_, Grade::Omega) => Grade::Omega,
            (Grade::One, Grade::One) => Grade::Nat(2),
            (Grade::Nat(a), Grade::Nat(b)) => Grade::Nat(a + b),
            (Grade::Parity(p1), Grade::Parity(p2)) => Grade::Parity(p1.compose(p2)),
            (a, b) => Grade::Sum(Box::new(a.clone()), Box::new(b.clone())),
        }
    }

    /// Multiply grades (multiplication in the semiring)
    pub fn mul(&self, other: &Grade) -> Grade {
        match (self, other) {
            (Grade::Zero, _) | (_, Grade::Zero) => Grade::Zero,
            (Grade::One, g) | (g, Grade::One) => g.clone(),
            (Grade::Omega, Grade::Omega) => Grade::Omega,
            (Grade::Nat(a), Grade::Nat(b)) => Grade::Nat(a * b),
            (Grade::Parity(p1), Grade::Parity(p2)) => Grade::Parity(*p1 * *p2),
            (a, b) => Grade::Product(Box::new(a.clone()), Box::new(b.clone())),
        }
    }
}

impl Default for Grade {
    fn default() -> Self {
        Grade::One
    }
}

/// Graded type: a type annotated with a grade
///
/// □_r A represents a value of type A with grade r.
/// This enables the type system to track resource usage.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GradedType {
    /// The grade annotation
    pub grade: Grade,

    /// The underlying type (as a string for now)
    pub inner_type: String,
}

impl GradedType {
    /// Create a new graded type
    pub fn new(grade: Grade, inner_type: &str) -> Self {
        GradedType {
            grade,
            inner_type: inner_type.to_string(),
        }
    }

    /// Create a linear (exactly-once) type
    pub fn linear(inner_type: &str) -> Self {
        GradedType::new(Grade::One, inner_type)
    }

    /// Create an unrestricted type
    pub fn unrestricted(inner_type: &str) -> Self {
        GradedType::new(Grade::Omega, inner_type)
    }

    /// Create a parity-graded type (for FSP)
    pub fn with_parity(parity: Parity, inner_type: &str) -> Self {
        GradedType::new(Grade::Parity(parity), inner_type)
    }

    /// Compose two graded types (for function application)
    pub fn compose(&self, other: &GradedType) -> GradedType {
        GradedType {
            grade: self.grade.mul(&other.grade),
            inner_type: format!("({}, {})", self.inner_type, other.inner_type),
        }
    }
}

/// Graded function type: (A, r) → B
///
/// A function that uses its argument with grade r.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GradedArrow {
    /// Input type
    pub input: GradedType,

    /// Output type
    pub output: String,

    /// Usage grade of the input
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

    /// A linear function (uses input exactly once)
    pub fn linear(input: &str, output: &str) -> Self {
        GradedArrow::new(GradedType::linear(input), output, Grade::One)
    }
}

/// Graded monad laws verification
///
/// A graded monad M : Grade × Type → Type must satisfy:
/// - return : A → M(1, A)
/// - bind : M(r, A) → (A → M(s, B)) → M(r·s, B)
pub trait GradedMonad {
    type Grade;
    type Repr<A>;

    /// Pure/return with unit grade
    fn pure<A>(a: A) -> Self::Repr<A>;

    /// Bind/flatMap with grade composition
    fn bind<A, B, F>(ma: Self::Repr<A>, f: F) -> Self::Repr<B>
    where
        F: FnOnce(A) -> Self::Repr<B>;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parity_composition() {
        assert_eq!(Parity::Even.compose(&Parity::Even), Parity::Even);
        assert_eq!(Parity::Even.compose(&Parity::Odd), Parity::Odd);
        assert_eq!(Parity::Odd.compose(&Parity::Even), Parity::Odd);
        assert_eq!(Parity::Odd.compose(&Parity::Odd), Parity::Even);
    }

    #[test]
    fn test_koszul_sign() {
        assert_eq!(Parity::koszul_sign(Parity::Even, Parity::Even), 1);
        assert_eq!(Parity::koszul_sign(Parity::Even, Parity::Odd), 1);
        assert_eq!(Parity::koszul_sign(Parity::Odd, Parity::Even), 1);
        assert_eq!(Parity::koszul_sign(Parity::Odd, Parity::Odd), -1);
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
// --- end source: omega_engine_v0/graded_modal.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l098_2__graded_modal.rs bytes=8072 sha256=dc4730a94c56bcb7dae0441537ac0b2669fff10eabf168f35e83f18d5671e330
//! Graded Modal Types for Quantitative Type Theory
//!
//! Implements graded modal types that track resource usage, enabling
//! the type system to reason about quantities like:
//! - How many times a variable is used (linearity)
//! - Fermion parity (Z₂ grading for FSP)
//! - Sensitivity bounds (differential privacy)
//!
//! # Categorical Semantics
//!
//! Graded types are modeled as graded comonads. A graded type □_r A
//! represents a value of type A with grade r, where r comes from a
//! graded semiring.
//!
//! # FSP Integration
//!
//! Z₂ grading tracks fermion parity through computations. The Koszul
//! sign rule (−1)^{|a|·|b|} emerges from grade composition.
//!
//! # Tower Bridges
//!   down → l097/linear (Parity, canonical Z₂ source of truth)
//!   up   → l098_1 (Effect System, uses Parity for sign effects)
//!   up   → l096 (Dependent Types, Grade in type annotations)

use serde::{Deserialize, Serialize};

// Canonical Parity lives in l097::linear (single source of truth).
// Re-exported here so existing `l098::graded_modal::Parity` paths still resolve.
pub use crate::ascent::lambdas::l097::linear::Parity;

/// Grade annotations for graded modal types
///
/// Grades come from a semiring (with +, ×, 0, 1) that tracks usage:
/// - Linearity: how many times a variable is used
/// - Parity: Z₂ for fermion grading
/// - Sensitivity: real numbers for differential privacy
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize, Default)]
pub enum Grade {
    /// Zero usage (can be discarded)
    Zero,

    /// Exactly one usage (linear)
    #[default]
    One,

    /// Unbounded usage (unrestricted)
    Omega,

    /// Z₂ parity (for FSP)
    Parity(Parity),

    /// Natural number usage count
    Nat(u64),

    /// Interval [lo, hi] of allowed usages
    Interval(u64, u64),

    /// Named grade variable (for polymorphism)
    Var(String),

    /// Grade sum: r + s
    Sum(Box<Grade>, Box<Grade>),

    /// Grade product: r × s
    Product(Box<Grade>, Box<Grade>),
}

impl Grade {
    /// Check if this grade allows zero usage
    pub fn allows_zero(&self) -> bool {
        match self {
            Grade::Zero => true,
            Grade::Omega => true,
            Grade::Interval(lo, _) => *lo == 0,
            _ => false,
        }
    }

    /// Check if this grade requires exactly one usage
    pub fn is_linear(&self) -> bool {
        match self {
            Grade::One => true,
            Grade::Interval(1, 1) => true,
            _ => false,
        }
    }

    /// Check if this grade is unrestricted
    pub fn is_unrestricted(&self) -> bool {
        matches!(self, Grade::Omega)
    }

    /// Compose grades (addition in the semiring)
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

    /// Multiply grades (multiplication in the semiring)
    pub fn mul(&self, other: &Grade) -> Grade {
        match (self, other) {
            (Grade::Zero, _) | (_, Grade::Zero) => Grade::Zero,
            (Grade::One, g) | (g, Grade::One) => g.clone(),
            (Grade::Omega, Grade::Omega) => Grade::Omega,
            (Grade::Nat(a), Grade::Nat(b)) => Grade::Nat(a * b),
            // Z₂ multiplication (AND): Odd × Odd = Odd, otherwise Even.
            // This differs from Parity::compose (XOR/addition in Z₂).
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

/// Graded type: a type annotated with a grade
///
/// □_r A represents a value of type A with grade r.
/// This enables the type system to track resource usage.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct GradedType {
    /// The grade annotation
    pub grade: Grade,

    /// The underlying type (as a string for now)
    pub inner_type: String,
}

impl GradedType {
    /// Create a new graded type
    pub fn new(grade: Grade, inner_type: &str) -> Self {
        GradedType {
            grade,
            inner_type: inner_type.to_string(),
        }
    }

    /// Create a linear (exactly-once) type
    pub fn linear(inner_type: &str) -> Self {
        GradedType::new(Grade::One, inner_type)
    }

    /// Create an unrestricted type
    pub fn unrestricted(inner_type: &str) -> Self {
        GradedType::new(Grade::Omega, inner_type)
    }

    /// Create a parity-graded type (for FSP)
    pub fn with_parity(parity: Parity, inner_type: &str) -> Self {
        GradedType::new(Grade::Parity(parity), inner_type)
    }

    /// Compose two graded types (for function application)
    pub fn compose(&self, other: &GradedType) -> GradedType {
        GradedType {
            grade: self.grade.mul(&other.grade),
            inner_type: format!("({}, {})", self.inner_type, other.inner_type),
        }
    }
}

/// Graded function type: (A, r) → B
///
/// A function that uses its argument with grade r.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct GradedArrow {
    /// Input type
    pub input: GradedType,

    /// Output type
    pub output: String,

    /// Usage grade of the input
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

    /// A linear function (uses input exactly once)
    pub fn linear(input: &str, output: &str) -> Self {
        GradedArrow::new(GradedType::linear(input), output, Grade::One)
    }
}

/// Graded monad laws verification
///
/// A graded monad M : Grade × Type → Type must satisfy:
/// - return : A → M(1, A)
/// - bind : M(r, A) → (A → M(s, B)) → M(r·s, B)
pub trait GradedMonad {
    type Grade;
    type Repr<A>;

    /// Pure/return with unit grade
    fn pure<A>(a: A) -> Self::Repr<A>;

    /// Bind/flatMap with grade composition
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l098_2__graded_modal.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__graded_modal.rs bytes=5004 sha256=8500d17240ad8c7415a34168a811032d9b7c4c54d218c965a0e9809bff4d7cd3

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__graded_modal.rs
