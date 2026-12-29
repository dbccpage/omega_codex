//! Chain-law check on a finite rational complex.
//!
//! An empty `D1` is zero degree-2 rows. Ragged shapes and incompatible
//! dimensions are rejected before the product is formed.
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::Zero;

/// Row-major rational matrix. Each inner vector is one row.
pub type Matrix = Vec<Vec<BigRational>>;

fn rectangular_width(matrix: &Matrix) -> Result<usize, String> {
    let Some(first) = matrix.first() else {
        return Ok(0);
    };
    let width = first.len();
    if width == 0 || matrix.iter().any(|row| row.len() != width) {
        return Err("ragged matrix".into());
    }
    Ok(width)
}

/// Reject a nonzero `D1 D0` product. An empty `D1` denotes zero degree-2 rows.
pub fn validate_chain_complex(d0: &Matrix, d1: &Matrix) -> Result<(), String> {
    let d0_cols = rectangular_width(d0)?;
    let d1_cols = rectangular_width(d1)?;
    if d1.is_empty() {
        return Ok(());
    }
    if d1_cols != d0.len() {
        return Err("incompatible dimensions".into());
    }
    for row in d1 {
        for column in 0..d0_cols {
            let sum: BigRational = row
                .iter()
                .zip(d0.iter())
                .map(|(factor, d0_row)| factor * &d0_row[column])
                .sum();
            if !sum.is_zero() {
                return Err("D1 D0 is nonzero".into());
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    fn matrix(rows: &[&[i64]]) -> Vec<Vec<num_rational::BigRational>> {
        rows.iter()
            .map(|row| {
                row.iter()
                    .copied()
                    .map(|value| num_rational::BigRational::from_integer(value.into()))
                    .collect()
            })
            .collect()
    }

    #[test]
    fn hodge_d1_d0_nonzero() {
        let err = super::validate_chain_complex(&matrix(&[&[1]]), &matrix(&[&[1]])).unwrap_err();
        assert_eq!(err, "D1 D0 is nonzero");

        let d0 = matrix(&[&[1], &[1]]);
        let d1 = matrix(&[&[1, -1]]);
        assert_eq!(super::validate_chain_complex(&d0, &d1), Ok(()));

        let ragged = super::validate_chain_complex(&matrix(&[&[1, 0], &[1]]), &matrix(&[&[1]]));
        assert_eq!(ragged, Err("ragged matrix".to_string()));

        let ragged_d1 =
            super::validate_chain_complex(&matrix(&[&[1], &[1]]), &matrix(&[&[1, -1], &[0]]));
        assert_eq!(ragged_d1, Err("ragged matrix".to_string()));

        let incompatible = super::validate_chain_complex(&matrix(&[&[1]]), &matrix(&[&[1, -1]]));
        assert_eq!(incompatible, Err("incompatible dimensions".to_string()));

        let empty_d1: Vec<Vec<num_rational::BigRational>> = Vec::new();
        assert_eq!(super::validate_chain_complex(&d0, &empty_d1), Ok(()));
    }
}
