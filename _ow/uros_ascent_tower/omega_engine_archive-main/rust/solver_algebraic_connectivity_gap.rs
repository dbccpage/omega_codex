use nalgebra::{DMatrix, DVector, SymmetricEigen};

/// Algebraic connectivity witness `(lambda_2, v_2)` for a graph Laplacian.
#[derive(Debug, Clone)]
pub struct AlgebraicConnectivityWitness {
    pub lambda2: f64,
    pub fiedler_vector: DVector<f64>,
    pub eigenvalues: Vec<f64>,
}

/// Computes the Fiedler value and Fiedler vector of a symmetric Laplacian.
///
/// The function returns the second-smallest eigenpair. It does not threshold
/// connectedness or convert the result into a score.
pub fn algebraic_connectivity_gap(
    laplacian: &DMatrix<f64>,
) -> Result<AlgebraicConnectivityWitness, String> {
    if laplacian.nrows() != laplacian.ncols() {
        return Err("laplacian must be square".to_string());
    }
    if laplacian.nrows() < 2 {
        return Err("laplacian must have dimension at least two".to_string());
    }

    let eig = SymmetricEigen::new(laplacian.clone());
    let mut indexed: Vec<(usize, f64)> = eig.eigenvalues.iter().copied().enumerate().collect();
    indexed.sort_by(|left, right| left.1.total_cmp(&right.1));

    let fiedler_index = indexed[1].0;
    let lambda2 = indexed[1].1;
    let fiedler_vector = eig.eigenvectors.column(fiedler_index).into_owned();
    let eigenvalues = indexed.into_iter().map(|(_, value)| value).collect();

    Ok(AlgebraicConnectivityWitness {
        lambda2,
        fiedler_vector,
        eigenvalues,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn path_two_has_connectivity_two() {
        let l = DMatrix::from_row_slice(2, 2, &[1.0, -1.0, -1.0, 1.0]);

        let witness = algebraic_connectivity_gap(&l).unwrap();

        assert!((witness.lambda2 - 2.0).abs() < 1e-10);
    }
}
