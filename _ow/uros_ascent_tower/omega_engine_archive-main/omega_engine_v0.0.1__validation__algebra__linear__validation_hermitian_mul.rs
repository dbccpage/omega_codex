// Validation: Hermitian Multiplication â€” validates Hermitian output properties.

use crate::algebra::scalars::complex::C64;

#[derive(Debug, Clone, PartialEq)]
pub enum HermitianViolation {
    DimensionalConsistencyFailed,
    SymmetryFailed(usize, usize),
}

pub fn validate_hermitian_matrix(matrix: &[C64], n: usize) -> Result<(), HermitianViolation> {
    if matrix.len() != n * n {
        return Err(HermitianViolation::DimensionalConsistencyFailed);
    }

    for i in 0..n {
        for j in 0..n {
            let left = matrix[i * n + j];
            let right = matrix[j * n + i].conj();

            // Epsilon check for float issues
            let diff = left - right;
            if diff.re.abs() > 1e-12 || diff.im.abs() > 1e-12 {
                return Err(HermitianViolation::SymmetryFailed(i, j));
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_hermitian_passes() {
        // [1.0, 1.0+1.0i; 1.0-1.0i, 2.0]
        let matrix = vec![
            C64::new(1.0, 0.0),
            C64::new(1.0, 1.0),
            C64::new(1.0, -1.0),
            C64::new(2.0, 0.0),
        ];
        assert!(validate_hermitian_matrix(&matrix, 2).is_ok());
    }

    #[test]
    fn non_hermitian_fails() {
        // [1.0, 1.0+1.0i; 1.0+1.0i, 2.0] -> Not hermitian
        let matrix = vec![
            C64::new(1.0, 0.0),
            C64::new(1.0, 1.0),
            C64::new(1.0, 1.0),
            C64::new(2.0, 0.0),
        ];
        assert_eq!(
            validate_hermitian_matrix(&matrix, 2),
            Err(HermitianViolation::SymmetryFailed(0, 1))
        );
    }

    #[test]
    fn wrong_dimension_fails() {
        let matrix = vec![C64::ZERO; 3];
        assert_eq!(
            validate_hermitian_matrix(&matrix, 2),
            Err(HermitianViolation::DimensionalConsistencyFailed)
        );
    }
}
