use nalgebra::DMatrix;

pub fn compute_rank(matrix: &DMatrix<f64>, tol: f64) -> usize {
    if matrix.nrows() == 0 || matrix.ncols() == 0 {
        return 0;
    }
    let svd = matrix.clone().svd(false, false);
    svd.singular_values.iter().filter(|&&s| s > tol).count()
}
