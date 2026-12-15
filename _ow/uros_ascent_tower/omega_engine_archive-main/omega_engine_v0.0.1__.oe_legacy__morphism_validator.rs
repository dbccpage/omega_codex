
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
