// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l102__morphism_validator.rs bytes=2864 sha256=b62d6fd791c0fcf5db8729655c9cc5411710e422af240e282c6957ec7c58f530
//! L102 — Morphism Validator
//!
//! **Operator:** Naturality square verification.
//!
//! A natural transformation η: F ⟹ G between functors F,G: C → D
//! requires that for every morphism f: A → B in C, the square commutes:
//!
//! ```text
//! F(A) --η_A--> G(A)
//!  |              |
//! F(f)          G(f)
//!  |              |
//!  v              v
//! F(B) --η_B--> G(B)
//!
//! η_B ∘ F(f) = G(f) ∘ η_A
//! ```

use serde::{Deserialize, Serialize};

/// A morphism in the tower: f: A → B with a computable value.
#[derive(Debug, Clone)]
pub struct Morphism {
    pub source: String,
    pub target: String,
    /// Numeric representation (e.g., a matrix entry or scalar).
    pub value: f64,
}

/// A naturality square to check.
#[derive(Debug, Clone)]
pub struct NaturalitySquare {
    pub eta_a: f64,  // η at A
    pub eta_b: f64,  // η at B
    pub f_of_f: f64, // F(f)
    pub g_of_f: f64, // G(f)
}

/// Result of morphism validation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MorphismVerdict {
    pub total_squares: usize,
    pub valid_squares: usize,
    pub max_defect: f64,
    pub all_natural: bool,
}

/// Verify naturality for a set of squares.
///
/// For each square, checks: |η_B · F(f) - G(f) · η_A| < tolerance
pub fn verify_naturality(squares: &[NaturalitySquare], tolerance: f64) -> MorphismVerdict {
    let mut valid = 0usize;
    let mut max_defect = 0.0f64;

    for sq in squares {
        let lhs = sq.eta_b * sq.f_of_f;
        let rhs = sq.g_of_f * sq.eta_a;
        let defect = (lhs - rhs).abs();
        max_defect = max_defect.max(defect);
        if defect <= tolerance {
            valid += 1;
        }
    }

    MorphismVerdict {
        total_squares: squares.len(),
        valid_squares: valid,
        max_defect,
        all_natural: valid == squares.len(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_transformation_natural() {
        let squares = vec![
            NaturalitySquare {
                eta_a: 1.0,
                eta_b: 1.0,
                f_of_f: 2.0,
                g_of_f: 2.0,
            },
            NaturalitySquare {
                eta_a: 1.0,
                eta_b: 1.0,
                f_of_f: 3.0,
                g_of_f: 3.0,
            },
        ];
        let v = verify_naturality(&squares, 1e-10);
        assert!(v.all_natural);
    }

    #[test]
    fn test_non_natural_detected() {
        let squares = vec![NaturalitySquare {
            eta_a: 1.0,
            eta_b: 2.0,
            f_of_f: 3.0,
            g_of_f: 5.0,
        }];
        let v = verify_naturality(&squares, 1e-10);
        // 2*3 = 6, 5*1 = 5, defect = 1.0
        assert!(!v.all_natural);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l102__morphism_validator.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__morphism_validator.rs bytes=2044 sha256=d0b9cd440014827240b8354b0cb4f953d69c6df00bbaf1d344f96b75eb1dd295

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct Morphism {
    pub source: String,
    pub target: String,
    pub value: f64,
}

#[derive(Debug, Clone)]
pub struct NaturalitySquare {
    pub eta_a: f64,  // η at A
    pub eta_b: f64,  // η at B
    pub f_of_f: f64, // F(f)
    pub g_of_f: f64, // G(f)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MorphismVerdict {
    pub total_squares: usize,
    pub valid_squares: usize,
    pub max_defect: f64,
    pub all_natural: bool,
}

pub fn verify_naturality(squares: &[NaturalitySquare], tolerance: f64) -> MorphismVerdict {
    let mut valid = 0usize;
    let mut max_defect = 0.0f64;

    for sq in squares {
        let lhs = sq.eta_b * sq.f_of_f;
        let rhs = sq.g_of_f * sq.eta_a;
        let defect = (lhs - rhs).abs();
        max_defect = max_defect.max(defect);
        if defect <= tolerance {
            valid += 1;
        }
    }

    MorphismVerdict {
        total_squares: squares.len(),
        valid_squares: valid,
        max_defect,
        all_natural: valid == squares.len(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_transformation_natural() {
        let squares = vec![
            NaturalitySquare {
                eta_a: 1.0,
                eta_b: 1.0,
                f_of_f: 2.0,
                g_of_f: 2.0,
            },
            NaturalitySquare {
                eta_a: 1.0,
                eta_b: 1.0,
                f_of_f: 3.0,
                g_of_f: 3.0,
            },
        ];
        let v = verify_naturality(&squares, 1e-10);
        assert!(v.all_natural);
    }

    #[test]
    fn test_non_natural_detected() {
        let squares = vec![NaturalitySquare {
            eta_a: 1.0,
            eta_b: 2.0,
            f_of_f: 3.0,
            g_of_f: 5.0,
        }];
        let v = verify_naturality(&squares, 1e-10);
        assert!(!v.all_natural);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__morphism_validator.rs
