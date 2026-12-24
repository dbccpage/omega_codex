//! --- yaml
//! title: symmetry
//! file_name: symmetry.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Sign Structure and Z2 Grading
//! substrate: Rust
//! version: 1
//! ---
//! # Sign Structure & Z₂ Grading
//!
//! The sign group {+1, -1} ≅ Z₂: the simplest non-trivial symmetry.
//!
//! Tower connections:
//! - L004 uses Sign for alternating series: (-1)ᵏ aₖ
//! - L033 uses Z₂ as the simplest Galois group
//! - L097 uses fermion_sign for meron cluster sign cancellation
//! - L165 uses Z₂ cocycles for the FSP obstruction

/// Sign of a product: (-1)^{number of sign flips}.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    Positive,
    Negative,
}

impl Sign {
    pub fn flip(self) -> Self {
        match self {
            Sign::Positive => Sign::Negative,
            Sign::Negative => Sign::Positive,
        }
    }

    pub fn compose(self, other: Self) -> Self {
        match (self, other) {
            (Sign::Positive, s) | (s, Sign::Positive) => s,
            (Sign::Negative, Sign::Negative) => Sign::Positive,
        }
    }

    pub fn to_f64(self) -> f64 {
        match self {
            Sign::Positive => 1.0,
            Sign::Negative => -1.0,
        }
    }

    pub fn from_count(n: usize) -> Self {
        if n % 2 == 0 {
            Sign::Positive
        } else {
            Sign::Negative
        }
    }
}

/// Z₂ element: the sign group {+1, -1} ≅ Z₂.
pub type Z2 = Sign;

/// Sign weight of a fermionic configuration.
pub fn fermion_sign(permutation_parity: usize) -> Sign {
    Sign::from_count(permutation_parity)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_z2_identity() {
        // Positive is the identity: e·x = x for all x
        assert_eq!(Sign::Positive.compose(Sign::Positive), Sign::Positive);
        assert_eq!(Sign::Positive.compose(Sign::Negative), Sign::Negative);
    }

    #[test]
    fn test_z2_inverse() {
        // Every element is its own inverse in Z₂
        assert_eq!(Sign::Negative.compose(Sign::Negative), Sign::Positive);
        assert_eq!(Sign::Positive.compose(Sign::Positive), Sign::Positive);
    }

    #[test]
    fn test_z2_associativity() {
        let elements = [Sign::Positive, Sign::Negative];
        for &a in &elements {
            for &b in &elements {
                for &c in &elements {
                    assert_eq!(
                        a.compose(b).compose(c),
                        a.compose(b.compose(c)),
                        "associativity failed for {:?} * {:?} * {:?}",
                        a,
                        b,
                        c
                    );
                }
            }
        }
    }

    #[test]
    fn test_flip_is_negation() {
        assert_eq!(Sign::Positive.flip(), Sign::Negative);
        assert_eq!(Sign::Negative.flip(), Sign::Positive);
        // flip twice = identity
        assert_eq!(Sign::Positive.flip().flip(), Sign::Positive);
        assert_eq!(Sign::Negative.flip().flip(), Sign::Negative);
    }

    #[test]
    fn test_to_f64_roundtrip() {
        assert!((Sign::Positive.to_f64() - 1.0).abs() < 1e-15);
        assert!((Sign::Negative.to_f64() - (-1.0)).abs() < 1e-15);
    }

    #[test]
    fn test_from_count_parity() {
        assert_eq!(Sign::from_count(0), Sign::Positive);
        assert_eq!(Sign::from_count(1), Sign::Negative);
        assert_eq!(Sign::from_count(2), Sign::Positive);
        assert_eq!(Sign::from_count(7), Sign::Negative);
    }

    #[test]
    fn test_fermion_sign_parity() {
        assert_eq!(fermion_sign(0), Sign::Positive);
        assert_eq!(fermion_sign(1), Sign::Negative);
        assert_eq!(fermion_sign(4), Sign::Positive);
        assert_eq!(fermion_sign(5), Sign::Negative);
    }
}
