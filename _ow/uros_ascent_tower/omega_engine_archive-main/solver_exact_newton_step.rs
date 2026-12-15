use nalgebra::{DMatrix, DVector};

/// Computes the exact Newton direction `delta = -H^{-1} grad`.
///
/// This function computes only the algebraic step. It does not damp the step,
/// run line search, check descent, or decide whether the step is acceptable.
pub fn exact_newton_step(
    gradient: &DVector<f64>,
    hessian: &DMatrix<f64>,
) -> Result<DVector<f64>, String> {
    if hessian.nrows() != hessian.ncols() {
        return Err("hessian must be square".to_string());
    }
    if hessian.ncols() != gradient.len() {
        return Err(format!(
            "hessian/vector dimension mismatch: {} columns, {} gradient entries",
            hessian.ncols(),
            gradient.len()
        ));
    }

    hessian
        .clone()
        .lu()
        .solve(&(-gradient))
        .ok_or_else(|| "hessian is singular".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn computes_newton_direction() {
        let h = DMatrix::from_row_slice(2, 2, &[2.0, 0.0, 0.0, 4.0]);
        let g = DVector::from_vec(vec![2.0, 8.0]);

        let delta = exact_newton_step(&g, &h).unwrap();

        assert!((delta[0] + 1.0).abs() < 1e-10);
        assert!((delta[1] + 2.0).abs() < 1e-10);
    }
}
