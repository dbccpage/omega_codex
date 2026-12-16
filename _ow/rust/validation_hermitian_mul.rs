// --- begin source: omega_engine_v0.0.1__validation__algebra__linear__validation_hermitian_mul.rs bytes=1969 sha256=f1e66bf67f1a9245858b45395cfb2724dafee9ebe08da5fa6e7fd712845159ec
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
// --- end source: omega_engine_v0.0.1__validation__algebra__linear__validation_hermitian_mul.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__linear__validation_hermitian_mul.rs bytes=1933 sha256=6aab2f73da90296a1481b3c1b931b3398cb15df08b8ee5c409689830b6fdbef6
// Validation: Hermitian Multiplication — validates Hermitian output properties.

use crate::obstruction_engine::types::complex::C64;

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
            C64::new(1.0, 0.0), C64::new(1.0, 1.0),
            C64::new(1.0, -1.0), C64::new(2.0, 0.0),
        ];
        assert!(validate_hermitian_matrix(&matrix, 2).is_ok());
    }

    #[test]
    fn non_hermitian_fails() {
        // [1.0, 1.0+1.0i; 1.0+1.0i, 2.0] -> Not hermitian
        let matrix = vec![
            C64::new(1.0, 0.0), C64::new(1.0, 1.0),
            C64::new(1.0, 1.0), C64::new(2.0, 0.0),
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__linear__validation_hermitian_mul.rs
