//! Symmetric eigenvalue utilities.
//!
//! Numerical helper only. MUST NOT be used directly for
//! candidate acceptance, ranking, rewards, or descent.

pub fn compute_sorted_symmetric_eigenvalues(a: &[Vec<f64>]) -> Vec<f64> {
    let n = a.len();
    if n == 0 {
        return vec![];
    }

    assert!(
        a.iter().all(|row| row.len() == n),
        "matrix must be square: expected all rows of length {n}"
    );

    let tol = 1e-12;
    for i in 0..n {
        for j in 0..n {
            assert!(
                (a[i][j] - a[j][i]).abs() <= tol,
                "matrix must be symmetric within tolerance"
            );
        }
    }

    let flat: Vec<f64> = a.iter().flat_map(|row| row.iter().copied()).collect();
    let mat = nalgebra::DMatrix::from_row_slice(n, n, &flat);

    let sym = nalgebra::SymmetricEigen::new(mat);
    let mut eigs: Vec<f64> = sym.eigenvalues.iter().copied().collect();

    eigs.sort_by(|a, b| {
        a.partial_cmp(b)
            .expect("encountered NaN eigenvalue during sort")
    });

    eigs
}
