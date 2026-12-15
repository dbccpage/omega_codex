// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l070__complexity.rs bytes=2396 sha256=6cd251d27815c5105fa82517ee91e11dc3f566807542b20ed8d89aa7dfb05d2c
//! # L070 — Computational Complexity
//! status: Coal
//! P, NP, #P, PSPACE, BQP — the hierarchy of computational difficulty.
//! The Tower compiler routes problems to the right level of the complexity hierarchy.
//! Tower: down → l051 (automata = finite computation), up → l085 (abstract interpretation)

/// Complexity class membership (simplified model).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ComplexityClass {
    P,
    NP,
    PSPACE,
    EXPTIME,
    Undecidable,
}

pub fn decision_problem_class(description: &str) -> ComplexityClass {
    match description {
        "sorting" | "primality" | "linear_programming" => ComplexityClass::P,
        "sat" | "traveling_salesman" | "hamiltonian" => ComplexityClass::NP,
        "qbf" | "othello" => ComplexityClass::PSPACE,
        "chess_general" => ComplexityClass::EXPTIME,
        "halting" | "kolmogorov_complexity" => ComplexityClass::Undecidable,
        _ => ComplexityClass::NP, // default assumption
    }
}

/// Time complexity: T(n) for an algorithm.
#[derive(Debug, Clone)]
pub enum TimeComplexity {
    O1,
    OLogN,
    ON,
    ONLogN,
    ON2,
    ON3,
    Exp2N,
    Factorial,
}

impl TimeComplexity {
    pub fn evaluate(&self, n: f64) -> f64 {
        match self {
            Self::O1 => 1.0,
            Self::OLogN => n.ln(),
            Self::ON => n,
            Self::ONLogN => n * n.ln(),
            Self::ON2 => n * n,
            Self::ON3 => n * n * n,
            Self::Exp2N => (2.0_f64).powf(n),
            Self::Factorial => {
                // Stirling approximation
                (2.0 * std::f64::consts::PI * n).sqrt() * (n / std::f64::consts::E).powf(n)
            }
        }
    }
}

/// Circuit complexity: size = number of gates. Depth = critical path.
pub struct Circuit {
    pub gates: usize,
    pub depth: usize,
}
impl Circuit {
    pub fn work(&self) -> usize {
        self.gates
    }
    pub fn is_nc1(&self, n: usize) -> bool {
        self.depth <= (n as f64).log2() as usize
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_sat_is_np() {
        assert_eq!(decision_problem_class("sat"), ComplexityClass::NP);
    }
    #[test]
    fn test_complexity_order() {
        assert!(ComplexityClass::P < ComplexityClass::NP);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l070__complexity.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__complexity.rs bytes=1864 sha256=44784b5a42a7f585b0ee3ffac770990055c89edfda1cb1dc469a71e05475b7d2

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ComplexityClass {
    P,
    NP,
    PSPACE,
    EXPTIME,
    Undecidable,
}

pub fn decision_problem_class(description: &str) -> ComplexityClass {
    match description {
        "sorting" | "primality" | "linear_programming" => ComplexityClass::P,
        "sat" | "traveling_salesman" | "hamiltonian" => ComplexityClass::NP,
        "qbf" | "othello" => ComplexityClass::PSPACE,
        "chess_general" => ComplexityClass::EXPTIME,
        "halting" | "kolmogorov_complexity" => ComplexityClass::Undecidable,
        _ => ComplexityClass::NP, // default assumption
    }
}

#[derive(Debug, Clone)]
pub enum TimeComplexity {
    O1,
    OLogN,
    ON,
    ONLogN,
    ON2,
    ON3,
    Exp2N,
    Factorial,
}

impl TimeComplexity {
    pub fn evaluate(&self, n: f64) -> f64 {
        match self {
            Self::O1 => 1.0,
            Self::OLogN => n.ln(),
            Self::ON => n,
            Self::ONLogN => n * n.ln(),
            Self::ON2 => n * n,
            Self::ON3 => n * n * n,
            Self::Exp2N => (2.0_f64).powf(n),
            Self::Factorial => {
                (2.0 * std::f64::consts::PI * n).sqrt() * (n / std::f64::consts::E).powf(n)
            }
        }
    }
}

pub struct Circuit {
    pub gates: usize,
    pub depth: usize,
}
impl Circuit {
    pub fn work(&self) -> usize {
        self.gates
    }
    pub fn is_nc1(&self, n: usize) -> bool {
        self.depth <= (n as f64).log2() as usize
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_sat_is_np() {
        assert_eq!(decision_problem_class("sat"), ComplexityClass::NP);
    }
    #[test]
    fn test_complexity_order() {
        assert!(ComplexityClass::P < ComplexityClass::NP);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__complexity.rs
