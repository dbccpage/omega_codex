// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l102__matrix_naturality.rs bytes=7224 sha256=94ef4d58eb3aec23a4738f55e845a2e7730d13a7074317e2ca08bf4782a52cce
//! L102 — Matrix Naturality (M002)
//!
//! Extends the scalar naturality check to full matrix natural transformations.
//!
//! For functors F, G: C → Vec, a natural transformation η: F ⟹ G
//! requires for every morphism f: A → B:
//!
//! ```text
//! η_B ∘ F(f) = G(f) ∘ η_A
//! ```
//!
//! where η_A, η_B, F(f), G(f) are matrices and equality is checked
//! via Frobenius norm: ‖η_B · F(f) − G(f) · η_A‖_F < ε.

use nalgebra::DMatrix;
use serde::{Deserialize, Serialize};

/// A matrix naturality square: η_B ∘ F(f) = G(f) ∘ η_A.
#[derive(Debug, Clone)]
pub struct MatrixNaturalitySquare {
    /// η at object A: n×m matrix.
    pub eta_a: DMatrix<f64>,
    /// η at object B: p×q matrix.
    pub eta_b: DMatrix<f64>,
    /// F(f): m×m' or compatible matrix.
    pub f_of_f: DMatrix<f64>,
    /// G(f): n×n' or compatible matrix.
    pub g_of_f: DMatrix<f64>,
}

/// Result of matrix naturality verification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MatrixMorphismVerdict {
    pub total_squares: usize,
    pub valid_squares: usize,
    pub max_defect: f64,
    pub all_natural: bool,
    /// Individual defects per square.
    pub defects: Vec<f64>,
}

/// Frobenius norm of a matrix: sqrt(sum of squared entries).
fn frobenius_norm(m: &DMatrix<f64>) -> f64 {
    m.iter().map(|x| x * x).sum::<f64>().sqrt()
}

/// Verify naturality for matrix-valued natural transformations.
///
/// For each square, checks: ‖η_B · F(f) − G(f) · η_A‖_F < tolerance
///
/// Returns None if any square has incompatible dimensions.
pub fn verify_matrix_naturality(
    squares: &[MatrixNaturalitySquare],
    tolerance: f64,
) -> Result<MatrixMorphismVerdict, String> {
    let mut valid = 0usize;
    let mut max_defect = 0.0f64;
    let mut defects = Vec::with_capacity(squares.len());

    for (i, sq) in squares.iter().enumerate() {
        // LHS = η_B · F(f)
        if sq.eta_b.ncols() != sq.f_of_f.nrows() {
            return Err(format!(
                "Square {}: η_B cols ({}) != F(f) rows ({})",
                i,
                sq.eta_b.ncols(),
                sq.f_of_f.nrows()
            ));
        }
        let lhs = &sq.eta_b * &sq.f_of_f;

        // RHS = G(f) · η_A
        if sq.g_of_f.ncols() != sq.eta_a.nrows() {
            return Err(format!(
                "Square {}: G(f) cols ({}) != η_A rows ({})",
                i,
                sq.g_of_f.ncols(),
                sq.eta_a.nrows()
            ));
        }
        let rhs = &sq.g_of_f * &sq.eta_a;

        // Check dimensions match
        if lhs.nrows() != rhs.nrows() || lhs.ncols() != rhs.ncols() {
            return Err(format!(
                "Square {}: LHS dims ({},{}) != RHS dims ({},{})",
                i,
                lhs.nrows(),
                lhs.ncols(),
                rhs.nrows(),
                rhs.ncols()
            ));
        }

        let diff = &lhs - &rhs;
        let defect = frobenius_norm(&diff);
        max_defect = max_defect.max(defect);
        defects.push(defect);
        if defect <= tolerance {
            valid += 1;
        }
    }

    Ok(MatrixMorphismVerdict {
        total_squares: squares.len(),
        valid_squares: valid,
        max_defect,
        all_natural: valid == squares.len(),
        defects,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_transformation_natural_matrix() {
        // Identity natural transformation: η_A = I, η_B = I
        // Then η_B · F(f) = F(f) and G(f) · η_A = G(f).
        // Natural iff F(f) = G(f).
        let f = DMatrix::from_row_slice(2, 2, &[1.0, 2.0, 3.0, 4.0]);
        let id = DMatrix::identity(2, 2);
        let sq = MatrixNaturalitySquare {
            eta_a: id.clone(),
            eta_b: id.clone(),
            f_of_f: f.clone(),
            g_of_f: f.clone(),
        };
        let v = verify_matrix_naturality(&[sq], 1e-10).unwrap();
        assert!(v.all_natural);
        assert!(v.max_defect < 1e-10);
    }

    #[test]
    fn test_non_natural_matrix_detected() {
        // F(f) ≠ G(f) with identity η → not natural.
        let f_f = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 1.0]);
        let g_f = DMatrix::from_row_slice(2, 2, &[2.0, 0.0, 0.0, 2.0]);
        let id = DMatrix::identity(2, 2);
        let sq = MatrixNaturalitySquare {
            eta_a: id.clone(),
            eta_b: id.clone(),
            f_of_f: f_f,
            g_of_f: g_f,
        };
        let v = verify_matrix_naturality(&[sq], 1e-10).unwrap();
        assert!(!v.all_natural);
        assert!(v.max_defect > 0.5);
    }

    #[test]
    fn test_intertwining_map_s3_representations() {
        // Two representations of Z/2Z on R²:
        // ρ₁(g) = diag(1, -1)  (reflection)
        // ρ₂(g) = [[0,1],[1,0]] (swap)
        //
        // The intertwining map η: V₁ → V₂ satisfies ρ₂(g) · η = η · ρ₁(g).
        //
        // η = (1/√2) [[1, 1], [1, -1]] diagonalizes between the two bases.
        let s = 1.0 / 2.0_f64.sqrt();
        let eta = DMatrix::from_row_slice(2, 2, &[s, s, s, -s]);
        let rho1 = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, -1.0]);
        let rho2 = DMatrix::from_row_slice(2, 2, &[0.0, 1.0, 1.0, 0.0]);

        let sq = MatrixNaturalitySquare {
            eta_a: eta.clone(),
            eta_b: eta.clone(),
            f_of_f: rho1, // F = ρ₁
            g_of_f: rho2, // G = ρ₂
        };
        let v = verify_matrix_naturality(&[sq], 1e-10).unwrap();
        assert!(
            v.all_natural,
            "Intertwining map must satisfy naturality. Defect: {}",
            v.max_defect
        );
    }

    #[test]
    fn test_rectangular_naturality() {
        // η_A: 3×2, F(f): 2×2, G(f): 3×3, η_B: 3×2
        // LHS = η_B(3×2) · F(f)(2×2) = 3×2
        // RHS = G(f)(3×3) · η_A(3×2) = 3×2
        let eta_a = DMatrix::from_row_slice(3, 2, &[1.0, 0.0, 0.0, 1.0, 0.0, 0.0]);
        let eta_b = DMatrix::from_row_slice(3, 2, &[1.0, 0.0, 0.0, 1.0, 0.0, 0.0]);
        let f_f = DMatrix::identity(2, 2);
        let g_f = DMatrix::identity(3, 3);
        let sq = MatrixNaturalitySquare {
            eta_a,
            eta_b,
            f_of_f: f_f,
            g_of_f: g_f,
        };
        let v = verify_matrix_naturality(&[sq], 1e-10).unwrap();
        assert!(v.all_natural);
    }

    #[test]
    fn test_dimension_mismatch_error() {
        let eta_a = DMatrix::identity(2, 2);
        let eta_b = DMatrix::identity(3, 3); // Wrong size
        let f_f = DMatrix::identity(2, 2);
        let g_f = DMatrix::identity(2, 2); // 2×2, but η_B is 3×3
        let sq = MatrixNaturalitySquare {
            eta_a,
            eta_b,
            f_of_f: f_f,
            g_of_f: g_f,
        };
        // LHS = η_B(3×3) · F(f)(2×2) → dimension mismatch: 3 cols != 2 rows
        let result = verify_matrix_naturality(&[sq], 1e-10);
        assert!(result.is_err());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l102__matrix_naturality.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__matrix_naturality.rs bytes=5275 sha256=b6f6c7ad3c7b597a8af3760248878cbcb0e4518f0627df37228bffc2920c95b1

use nalgebra::DMatrix;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct MatrixNaturalitySquare {
    pub eta_a: DMatrix<f64>,
    pub eta_b: DMatrix<f64>,
    pub f_of_f: DMatrix<f64>,
    pub g_of_f: DMatrix<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MatrixMorphismVerdict {
    pub total_squares: usize,
    pub valid_squares: usize,
    pub max_defect: f64,
    pub all_natural: bool,
    pub defects: Vec<f64>,
}

fn frobenius_norm(m: &DMatrix<f64>) -> f64 {
    m.iter().map(|x| x * x).sum::<f64>().sqrt()
}

pub fn verify_matrix_naturality(
    squares: &[MatrixNaturalitySquare],
    tolerance: f64,
) -> Result<MatrixMorphismVerdict, String> {
    let mut valid = 0usize;
    let mut max_defect = 0.0f64;
    let mut defects = Vec::with_capacity(squares.len());

    for (i, sq) in squares.iter().enumerate() {
        if sq.eta_b.ncols() != sq.f_of_f.nrows() {
            return Err(format!(
                "Square {}: η_B cols ({}) != F(f) rows ({})",
                i,
                sq.eta_b.ncols(),
                sq.f_of_f.nrows()
            ));
        }
        let lhs = &sq.eta_b * &sq.f_of_f;

        if sq.g_of_f.ncols() != sq.eta_a.nrows() {
            return Err(format!(
                "Square {}: G(f) cols ({}) != η_A rows ({})",
                i,
                sq.g_of_f.ncols(),
                sq.eta_a.nrows()
            ));
        }
        let rhs = &sq.g_of_f * &sq.eta_a;

        if lhs.nrows() != rhs.nrows() || lhs.ncols() != rhs.ncols() {
            return Err(format!(
                "Square {}: LHS dims ({},{}) != RHS dims ({},{})",
                i,
                lhs.nrows(),
                lhs.ncols(),
                rhs.nrows(),
                rhs.ncols()
            ));
        }

        let diff = &lhs - &rhs;
        let defect = frobenius_norm(&diff);
        max_defect = max_defect.max(defect);
        defects.push(defect);
        if defect <= tolerance {
            valid += 1;
        }
    }

    Ok(MatrixMorphismVerdict {
        total_squares: squares.len(),
        valid_squares: valid,
        max_defect,
        all_natural: valid == squares.len(),
        defects,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_transformation_natural_matrix() {
        let f = DMatrix::from_row_slice(2, 2, &[1.0, 2.0, 3.0, 4.0]);
        let id = DMatrix::identity(2, 2);
        let sq = MatrixNaturalitySquare {
            eta_a: id.clone(),
            eta_b: id.clone(),
            f_of_f: f.clone(),
            g_of_f: f.clone(),
        };
        let v = verify_matrix_naturality(&[sq], 1e-10).unwrap();
        assert!(v.all_natural);
        assert!(v.max_defect < 1e-10);
    }

    #[test]
    fn test_non_natural_matrix_detected() {
        let f_f = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 1.0]);
        let g_f = DMatrix::from_row_slice(2, 2, &[2.0, 0.0, 0.0, 2.0]);
        let id = DMatrix::identity(2, 2);
        let sq = MatrixNaturalitySquare {
            eta_a: id.clone(),
            eta_b: id.clone(),
            f_of_f: f_f,
            g_of_f: g_f,
        };
        let v = verify_matrix_naturality(&[sq], 1e-10).unwrap();
        assert!(!v.all_natural);
        assert!(v.max_defect > 0.5);
    }

    #[test]
    fn test_intertwining_map_s3_representations() {
        let s = 1.0 / 2.0_f64.sqrt();
        let eta = DMatrix::from_row_slice(2, 2, &[s, s, s, -s]);
        let rho1 = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, -1.0]);
        let rho2 = DMatrix::from_row_slice(2, 2, &[0.0, 1.0, 1.0, 0.0]);

        let sq = MatrixNaturalitySquare {
            eta_a: eta.clone(),
            eta_b: eta.clone(),
            f_of_f: rho1, // F = ρ₁
            g_of_f: rho2, // G = ρ₂
        };
        let v = verify_matrix_naturality(&[sq], 1e-10).unwrap();
        assert!(
            v.all_natural,
            "Intertwining map must satisfy naturality. Defect: {}",
            v.max_defect
        );
    }

    #[test]
    fn test_rectangular_naturality() {
        let eta_a = DMatrix::from_row_slice(3, 2, &[1.0, 0.0, 0.0, 1.0, 0.0, 0.0]);
        let eta_b = DMatrix::from_row_slice(3, 2, &[1.0, 0.0, 0.0, 1.0, 0.0, 0.0]);
        let f_f = DMatrix::identity(2, 2);
        let g_f = DMatrix::identity(3, 3);
        let sq = MatrixNaturalitySquare {
            eta_a,
            eta_b,
            f_of_f: f_f,
            g_of_f: g_f,
        };
        let v = verify_matrix_naturality(&[sq], 1e-10).unwrap();
        assert!(v.all_natural);
    }

    #[test]
    fn test_dimension_mismatch_error() {
        let eta_a = DMatrix::identity(2, 2);
        let eta_b = DMatrix::identity(3, 3); // Wrong size
        let f_f = DMatrix::identity(2, 2);
        let g_f = DMatrix::identity(2, 2); // 2×2, but η_B is 3×3
        let sq = MatrixNaturalitySquare {
            eta_a,
            eta_b,
            f_of_f: f_f,
            g_of_f: g_f,
        };
        let result = verify_matrix_naturality(&[sq], 1e-10);
        assert!(result.is_err());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__matrix_naturality.rs
