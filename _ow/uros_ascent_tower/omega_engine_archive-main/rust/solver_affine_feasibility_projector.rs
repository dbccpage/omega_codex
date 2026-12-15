use nalgebra::{DMatrix, DVector};

/// Projects `x0` onto the affine set `{ x | A x = b }`.
///
/// Mathematical witness:
///
///   `x_proj = x0 - A^T (A A^T)^{-1} (A x0 - b)`
///
/// When `A` has full row rank, the normal system `A A^T` is invertible
/// and an LU solve is used. When `A` is rank-deficient but the
/// constraints are consistent, the function falls back to an SVD
/// pseudoinverse solve (truncating singular values below `SVD_EPSILON`).
///
/// This is only the projection map. It does not return feasibility flags,
/// descent judgments, or acceptance policy.
///
/// # Errors
///
/// Returns `Err` if:
/// - Dimension mismatch between `A`, `b`, and `x0`.
/// - The constraint system is inconsistent (no `x` satisfying `Ax = b` exists).
/// - Both LU and SVD solves fail (should not happen for well-formed inputs).
const SVD_EPSILON: f64 = 1e-10;

pub fn project_onto_affine(
    a: &DMatrix<f64>,
    b: &DVector<f64>,
    x0: &DVector<f64>,
) -> Result<DVector<f64>, String> {
    if a.nrows() != b.len() {
        return Err(format!(
            "row/right-hand-side dimension mismatch: {} rows, {} rhs entries",
            a.nrows(),
            b.len()
        ));
    }
    if a.ncols() != x0.len() {
        return Err(format!(
            "column/vector dimension mismatch: {} columns, {} vector entries",
            a.ncols(),
            x0.len()
        ));
    }

    let residual = a * x0 - b;
    let normal = a * a.transpose();

    // Primary path: LU decomposition (requires full row rank).
    let multiplier = normal
        .clone()
        .lu()
        .solve(&residual)
        .or_else(|| {
            // Fallback: SVD pseudoinverse for rank-deficient A.
            // Solves (A A^T) λ = (A x0 - b) in the least-squares sense.
            normal
                .clone()
                .svd(true, true)
                .solve(&residual, SVD_EPSILON)
                .ok()
        })
        .ok_or_else(|| "normal system solve failed (both LU and SVD)".to_string())?;

    let projected = x0 - a.transpose() * &multiplier;

    // Verify the projection actually satisfies the constraints.
    // If the residual is large, the original constraints are inconsistent.
    let constraint_residual = (a * &projected - b).norm();
    if constraint_residual > SVD_EPSILON.sqrt() {
        return Err(format!(
            "constraints are inconsistent: post-projection residual = {:.2e}",
            constraint_residual
        ));
    }

    Ok(projected)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn projects_to_line() {
        // A = [1 1], b = [1], x0 = [2, 2]
        // Constraint: x1 + x2 = 1. Nearest point to (2,2) is (0.5, 0.5).
        let a = DMatrix::from_row_slice(1, 2, &[1.0, 1.0]);
        let b = DVector::from_vec(vec![1.0]);
        let x0 = DVector::from_vec(vec![2.0, 2.0]);

        let projected = project_onto_affine(&a, &b, &x0).unwrap();

        assert!((&a * &projected - b).norm() < 1e-10);
        assert!((projected[0] - 0.5).abs() < 1e-10);
        assert!((projected[1] - 0.5).abs() < 1e-10);
    }

    #[test]
    fn projects_to_single_point() {
        // A = I₂, b = [3, 4]. Only solution: x = [3, 4].
        let a = DMatrix::identity(2, 2);
        let b = DVector::from_vec(vec![3.0, 4.0]);
        let x0 = DVector::from_vec(vec![0.0, 0.0]);

        let projected = project_onto_affine(&a, &b, &x0).unwrap();

        assert!((projected[0] - 3.0).abs() < 1e-10);
        assert!((projected[1] - 4.0).abs() < 1e-10);
    }

    #[test]
    fn already_feasible_is_fixed_point() {
        // If x0 already satisfies Ax = b, projection should return x0.
        let a = DMatrix::from_row_slice(1, 2, &[1.0, 1.0]);
        let b = DVector::from_vec(vec![1.0]);
        let x0 = DVector::from_vec(vec![0.3, 0.7]);

        let projected = project_onto_affine(&a, &b, &x0).unwrap();

        assert!((projected[0] - 0.3).abs() < 1e-10);
        assert!((projected[1] - 0.7).abs() < 1e-10);
    }

    #[test]
    fn projects_rank_deficient_consistent_constraints() {
        // A = [[1, 1], [2, 2]], b = [1, 2]
        // Both rows say x1 + x2 = 1 (consistent, rank-deficient).
        // SVD fallback should handle this correctly.
        let a = DMatrix::from_row_slice(2, 2, &[1.0, 1.0, 2.0, 2.0]);
        let b = DVector::from_vec(vec![1.0, 2.0]);
        let x0 = DVector::from_vec(vec![3.0, 3.0]);

        let projected = project_onto_affine(&a, &b, &x0).unwrap();

        // Verify: projected satisfies x1 + x2 = 1
        assert!((projected[0] + projected[1] - 1.0).abs() < 1e-8);
        // Verify: (A * projected - b) is small
        assert!((&a * &projected - &b).norm() < 1e-8);
    }

    #[test]
    fn rejects_inconsistent_rank_deficient_constraints() {
        // A = [[1, 1], [1, 1]], b = [1, 2]
        // Row 1 says x1+x2=1, Row 2 says x1+x2=2 → inconsistent.
        let a = DMatrix::from_row_slice(2, 2, &[1.0, 1.0, 1.0, 1.0]);
        let b = DVector::from_vec(vec![1.0, 2.0]);
        let x0 = DVector::from_vec(vec![0.0, 0.0]);

        let result = project_onto_affine(&a, &b, &x0);
        assert!(result.is_err());
        assert!(
            result.unwrap_err().contains("inconsistent"),
            "Should report inconsistency"
        );
    }

    #[test]
    fn rejects_dimension_mismatch_rows() {
        let a = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 1.0]);
        let b = DVector::from_vec(vec![1.0]); // 1 entry, but A has 2 rows
        let x0 = DVector::from_vec(vec![0.0, 0.0]);

        assert!(project_onto_affine(&a, &b, &x0).is_err());
    }

    #[test]
    fn rejects_dimension_mismatch_cols() {
        let a = DMatrix::from_row_slice(1, 3, &[1.0, 1.0, 1.0]);
        let b = DVector::from_vec(vec![1.0]);
        let x0 = DVector::from_vec(vec![0.0, 0.0]); // 2 entries, but A has 3 cols

        assert!(project_onto_affine(&a, &b, &x0).is_err());
    }

    #[test]
    fn projection_is_orthogonal() {
        // The displacement (x0 - x_proj) should be orthogonal to the affine set,
        // i.e. it should lie in the row space of A: displacement = A^T * λ.
        // Equivalently: A * (x0 - x_proj) should equal the full residual.
        let a = DMatrix::from_row_slice(1, 3, &[1.0, 2.0, 3.0]);
        let b = DVector::from_vec(vec![6.0]);
        let x0 = DVector::from_vec(vec![0.0, 0.0, 0.0]);

        let projected = project_onto_affine(&a, &b, &x0).unwrap();

        // Constraint satisfied
        assert!((&a * &projected - &b).norm() < 1e-10);

        // Displacement is in row space of A (rank 1 → displacement ∝ A^T)
        let disp = &x0 - &projected;
        let a_row = a.row(0).transpose();
        let scale = disp.dot(&a_row) / a_row.dot(&a_row);
        let expected_disp = &a_row * scale;
        assert!((&disp - &expected_disp).norm() < 1e-10);
    }
}
