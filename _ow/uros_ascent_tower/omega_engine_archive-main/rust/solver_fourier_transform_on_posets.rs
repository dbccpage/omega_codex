use nalgebra::{DMatrix, DVector};

/// Computes Möbius inversion in the incidence algebra of a finite poset.
///
/// Input `zeta` is the zeta matrix of the poset, where `zeta[(i,j)] = 1`
/// when `i <= j` and `0` otherwise. The returned vector is `mu * values`,
/// where `mu = zeta^{-1}` is the Möbius matrix.
pub fn mobius_inversion_on_poset(
    zeta: &DMatrix<f64>,
    values: &DVector<f64>,
) -> Result<DVector<f64>, String> {
    if zeta.nrows() != zeta.ncols() {
        return Err("zeta matrix must be square".to_string());
    }
    if zeta.ncols() != values.len() {
        return Err(format!(
            "zeta/value dimension mismatch: {} columns, {} values",
            zeta.ncols(),
            values.len()
        ));
    }

    zeta.clone()
        .lu()
        .solve(values)
        .ok_or_else(|| "zeta matrix is singular".to_string())
}

/// Compatibility alias for the earlier solver name.
///
/// This is Möbius inversion, not Fourier analysis in the group-theoretic
/// sense. Prefer [`mobius_inversion_on_poset`] in new code.
pub fn fourier_transform_on_poset(
    zeta: &DMatrix<f64>,
    values: &DVector<f64>,
) -> Result<DVector<f64>, String> {
    mobius_inversion_on_poset(zeta, values)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mobius_inverts_chain() {
        let zeta = DMatrix::from_row_slice(3, 3, &[1.0, 1.0, 1.0, 0.0, 1.0, 1.0, 0.0, 0.0, 1.0]);
        let values = DVector::from_vec(vec![6.0, 5.0, 3.0]);

        let coeffs = mobius_inversion_on_poset(&zeta, &values).unwrap();

        assert_eq!(coeffs.as_slice(), &[1.0, 2.0, 3.0]);
    }

    #[test]
    fn compatibility_alias_matches_canonical_name() {
        let zeta = DMatrix::identity(2, 2);
        let values = DVector::from_vec(vec![4.0, 7.0]);

        let canonical = mobius_inversion_on_poset(&zeta, &values).unwrap();
        let alias = fourier_transform_on_poset(&zeta, &values).unwrap();

        assert_eq!(canonical, alias);
    }
}
