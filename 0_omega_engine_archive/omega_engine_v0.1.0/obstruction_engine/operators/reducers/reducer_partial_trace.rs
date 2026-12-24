use crate::obstruction_engine::algebra::scalars::complex::C64;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;
use crate::obstruction_engine::types::failure_reducer::ReducerFailure;
use crate::obstruction_engine::types::tensor::{BipartiteShape, TraceSide};

/// Partial trace morphism: Density(A ⊗ B) → Density(A) or Density(B).
///
/// Invariant: Tr(partial_trace(ρ)) = Tr(ρ).
///
/// This is a foundational reducer / marginalization morphism in the
/// QUIP / Ξ subsystem.
pub fn partial_trace(
    rho: &DensityMatrix,
    shape: BipartiteShape,
    side: TraceSide,
) -> Result<DensityMatrix, ReducerFailure> {
    let a = shape.left_dim;
    let b = shape.right_dim;
    let total_dim = a.checked_mul(b).ok_or(ReducerFailure::ReductionUndefined {
        reason: "Multiplication overflow",
    })?;

    if rho.dim != total_dim || rho.data.len() != total_dim * total_dim {
        return Err(ReducerFailure::ReductionUndefined {
            reason: "Dimension mismatch",
        });
    }

    let reduced = match side {
        TraceSide::Right => {
            let mut data = vec![C64::ZERO; a * a];

            for i in 0..a {
                for k in 0..a {
                    let mut sum = C64::ZERO;
                    for j in 0..b {
                        let row = i * b + j;
                        let col = k * b + j;
                        sum = sum + rho.data[row * total_dim + col];
                    }
                    data[i * a + k] = sum;
                }
            }

            DensityMatrix { dim: a, data }
        }

        TraceSide::Left => {
            let mut data = vec![C64::ZERO; b * b];

            for j in 0..b {
                for l in 0..b {
                    let mut sum = C64::ZERO;
                    for i in 0..a {
                        let row = i * b + j;
                        let col = i * b + l;
                        sum = sum + rho.data[row * total_dim + col];
                    }
                    data[j * b + l] = sum;
                }
            }

            DensityMatrix { dim: b, data }
        }
    };

    Ok(reduced)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_partial_trace_pure_product_state() {
        let rho = DensityMatrix::pure(&[C64::real(1.0), C64::ZERO, C64::ZERO, C64::ZERO]);

        let shape = BipartiteShape {
            left_dim: 2,
            right_dim: 2,
        };
        let reduced_right = partial_trace(&rho, shape, TraceSide::Right).unwrap();

        assert_eq!(reduced_right.dim, 2);
        assert!((reduced_right.data[0].re - 1.0).abs() < 1e-10);
        assert!((reduced_right.data[1].re).abs() < 1e-10);
        assert!((reduced_right.data[2].re).abs() < 1e-10);
        assert!((reduced_right.data[3].re).abs() < 1e-10);
        assert!((reduced_right.trace() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_partial_trace_bell_state() {
        let mut vec = vec![C64::ZERO; 4];
        let inv_sqrt_2 = 1.0 / 2.0f64.sqrt();
        vec[0] = C64::real(inv_sqrt_2);
        vec[3] = C64::real(inv_sqrt_2);

        let rho = DensityMatrix::pure(&vec);
        let shape = BipartiteShape {
            left_dim: 2,
            right_dim: 2,
        };

        let reduced_right = partial_trace(&rho, shape, TraceSide::Right).unwrap();

        assert_eq!(reduced_right.dim, 2);
        assert!((reduced_right.data[0].re - 0.5).abs() < 1e-10);
        assert!((reduced_right.data[1].re).abs() < 1e-10);
        assert!((reduced_right.data[2].re).abs() < 1e-10);
        assert!((reduced_right.data[3].re - 0.5).abs() < 1e-10);
        assert!((reduced_right.trace() - 1.0).abs() < 1e-10);

        let reduced_left = partial_trace(&rho, shape, TraceSide::Left).unwrap();
        assert_eq!(reduced_left.dim, 2);
        assert!((reduced_left.data[0].re - 0.5).abs() < 1e-10);
        assert!((reduced_left.data[3].re - 0.5).abs() < 1e-10);
        assert!((reduced_left.trace() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_partial_trace_dimension_mismatch() {
        let rho = DensityMatrix::pure(&[C64::real(1.0), C64::ZERO]);
        let shape = BipartiteShape {
            left_dim: 2,
            right_dim: 2,
        };
        assert!(partial_trace(&rho, shape, TraceSide::Right).is_err());
    }
}
