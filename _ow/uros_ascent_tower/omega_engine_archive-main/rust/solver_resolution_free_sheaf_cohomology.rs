use nalgebra::{DMatrix, SVD};

/// Cochain complex used for direct sheaf-cohomology computation.
///
/// `coboundaries[k]` is the linear map `C^k -> C^{k+1}`.
#[derive(Debug, Clone)]
pub struct SheafCochainComplex {
    pub cochain_dimensions: Vec<usize>,
    pub coboundaries: Vec<DMatrix<f64>>,
}

/// Resolution-free sheaf cohomology witness.
#[derive(Debug, Clone)]
pub struct SheafCohomologyWitness {
    pub cohomology_dimensions: Vec<usize>,
    pub cocycle_bases: Vec<DMatrix<f64>>,
    pub coboundary_images: Vec<DMatrix<f64>>,
}

/// Computes `H^k = ker(d_k) / im(d_{k-1})` directly from a cochain complex.
///
/// This returns algebraic witnesses only: dimensions, cocycle bases, and raw
/// coboundary image matrices. It does not interpret obstruction severity.
pub fn resolution_free_sheaf_cohomology(
    complex: &SheafCochainComplex,
    tolerance: f64,
) -> Result<SheafCohomologyWitness, String> {
    validate_complex(complex, tolerance)?;

    let degree_count = complex.cochain_dimensions.len();
    let mut cohomology_dimensions = Vec::with_capacity(degree_count);
    let mut cocycle_bases = Vec::with_capacity(degree_count);
    let mut coboundary_images = Vec::with_capacity(degree_count);

    for k in 0..degree_count {
        let kernel_basis = match complex.coboundaries.get(k) {
            Some(dk) => nullspace(dk, tolerance),
            None => DMatrix::identity(complex.cochain_dimensions[k], complex.cochain_dimensions[k]),
        };
        let boundary_rank = match k.checked_sub(1).and_then(|i| complex.coboundaries.get(i)) {
            Some(previous) => rank(previous, tolerance),
            None => 0,
        };
        let kernel_dim = kernel_basis.ncols();
        let h_dim = kernel_dim.saturating_sub(boundary_rank);

        cohomology_dimensions.push(h_dim);
        cocycle_bases.push(kernel_basis);
        coboundary_images.push(
            match k.checked_sub(1).and_then(|i| complex.coboundaries.get(i)) {
                Some(previous) => previous.clone(),
                None => DMatrix::zeros(complex.cochain_dimensions[k], 0),
            },
        );
    }

    Ok(SheafCohomologyWitness {
        cohomology_dimensions,
        cocycle_bases,
        coboundary_images,
    })
}

pub fn validate_complex(complex: &SheafCochainComplex, tolerance: f64) -> Result<(), String> {
    if complex.cochain_dimensions.is_empty() {
        return Err("cochain complex must contain at least one degree".to_string());
    }
    if complex.coboundaries.len() + 1 > complex.cochain_dimensions.len() {
        return Err("too many coboundaries for cochain dimensions".to_string());
    }

    for (k, d) in complex.coboundaries.iter().enumerate() {
        if d.ncols() != complex.cochain_dimensions[k]
            || d.nrows() != complex.cochain_dimensions[k + 1]
        {
            return Err(format!("coboundary d_{k} has incompatible dimensions"));
        }
    }

    for pair in complex.coboundaries.windows(2) {
        let composite = &pair[1] * &pair[0];
        if composite.iter().any(|entry| entry.abs() > tolerance) {
            return Err("cochain condition d_{k+1} d_k = 0 failed".to_string());
        }
    }

    Ok(())
}

pub fn rank(matrix: &DMatrix<f64>, tolerance: f64) -> usize {
    let svd = SVD::new(matrix.clone(), false, false);
    svd.singular_values
        .iter()
        .filter(|value| value.abs() > tolerance)
        .count()
}

pub fn nullspace(matrix: &DMatrix<f64>, tolerance: f64) -> DMatrix<f64> {
    let mut padded = matrix.clone();
    let rows = padded.nrows();
    let cols = padded.ncols();
    if rows < cols {
        padded = padded.insert_rows(rows, cols - rows, 0.0);
    }
    let svd = SVD::new(padded, false, true);
    let Some(v_t) = svd.v_t else {
        return DMatrix::zeros(matrix.ncols(), 0);
    };
    let r = svd
        .singular_values
        .iter()
        .filter(|value| value.abs() > tolerance)
        .count();
    let nullity = matrix.ncols().saturating_sub(r);
    if nullity == 0 {
        return DMatrix::zeros(matrix.ncols(), 0);
    }

    let mut basis = DMatrix::zeros(matrix.ncols(), nullity);
    for col in 0..nullity {
        let row = r + col;
        for i in 0..matrix.ncols() {
            basis[(i, col)] = v_t[(row, i)];
        }
    }
    basis
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn computes_simple_h0() {
        let complex = SheafCochainComplex {
            cochain_dimensions: vec![2, 1],
            coboundaries: vec![DMatrix::from_row_slice(1, 2, &[-1.0, 1.0])],
        };

        let witness = resolution_free_sheaf_cohomology(&complex, 1e-10).unwrap();

        assert_eq!(witness.cohomology_dimensions[0], 1);
    }
}
