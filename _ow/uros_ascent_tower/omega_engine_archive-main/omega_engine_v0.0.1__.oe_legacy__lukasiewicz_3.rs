
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub enum Truth3 {
    False,   // 0
    Unknown, // ½
    True,    // 1
}

impl Truth3 {
    pub fn value(self) -> f64 {
        match self {
            Truth3::False => 0.0,
            Truth3::Unknown => 0.5,
            Truth3::True => 1.0,
        }
    }

    pub fn from_value(v: f64) -> Self {
        if v < 0.25 {
            Truth3::False
        } else if v < 0.75 {
            Truth3::Unknown
        } else {
            Truth3::True
        }
    }

    pub fn neg(self) -> Self {
        Self::from_value(1.0 - self.value())
    }

    pub fn implies(self, other: Self) -> Self {
        Self::from_value((1.0 - self.value() + other.value()).min(1.0))
    }

    pub fn and(self, other: Self) -> Self {
        Self::from_value(self.value().min(other.value()))
    }

    pub fn or(self, other: Self) -> Self {
        Self::from_value(self.value().max(other.value()))
    }

    pub fn strong_and(self, other: Self) -> Self {
        Self::from_value((self.value() + other.value() - 1.0).max(0.0))
    }

    pub fn strong_or(self, other: Self) -> Self {
        Self::from_value((self.value() + other.value()).min(1.0))
    }

    pub fn is_designated(self) -> bool {
        self == Truth3::True
    }
}

pub fn tautology_check() -> Truth3 {
    for &v in &[Truth3::False, Truth3::Unknown, Truth3::True] {
        assert_eq!(v.implies(v), Truth3::True);
    }
    Truth3::True
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_negation() {
        assert_eq!(Truth3::True.neg(), Truth3::False);
        assert_eq!(Truth3::False.neg(), Truth3::True);
        assert_eq!(Truth3::Unknown.neg(), Truth3::Unknown);
    }

    #[test]
    fn test_double_negation() {
        for &v in &[Truth3::False, Truth3::Unknown, Truth3::True] {
            assert_eq!(v.neg().neg(), v);
        }
    }

    #[test]
    fn test_implies_tautology() {
        tautology_check();
    }

    #[test]
    fn test_strong_conjunction() {
        assert_eq!(Truth3::True.strong_and(Truth3::True), Truth3::True);
        assert_eq!(Truth3::Unknown.strong_and(Truth3::Unknown), Truth3::False);
    }

    #[test]
    fn test_excluded_middle_fails() {
        let em = Truth3::Unknown.or(Truth3::Unknown.neg());
        assert_eq!(em, Truth3::Unknown); // ½ ∨ ½ = ½ ≠ 1
    }
}
