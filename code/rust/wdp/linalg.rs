//! WDP row-vector interface for shared exact rational matrix operations.
//!
//! Callers supply rectangular matrices. AuthorityEffect: None.

use linear_algebra::backend::basic_matrix::BasicMatrix;
use linear_algebra::exact_field::{elimination, matrix as exact_matrix};
use linear_algebra::semiring_matrix::to_rows;

use super::core_types::{Matrix, Rat};

fn dense(rows: &[Vec<Rat>]) -> BasicMatrix<Rat> {
    let cols = rows.first().map_or(0, Vec::len);
    assert!(
        rows.iter().all(|row| row.len() == cols),
        "matrix must be rectangular"
    );
    BasicMatrix::from_row_major(rows.len(), cols, rows.iter().flatten().cloned().collect())
        .expect("rectangular matrix fits in dense storage")
}

/// Reduced row echelon form and pivot columns.
pub fn rref(matrix: &[Vec<Rat>]) -> (Matrix, Vec<usize>) {
    if matrix.first().is_none_or(Vec::is_empty) {
        return (Vec::new(), Vec::new());
    }
    let (reduced, pivots) = elimination::rref(&dense(matrix))
        .expect("exact row reduction over Q")
        .into_parts();
    (to_rows(&reduced).expect("valid reduced matrix"), pivots)
}

/// Basis of the nullspace {x : M x = 0}, one vector per free column.
pub fn nullspace(matrix: &[Vec<Rat>]) -> Matrix {
    if matrix.first().is_none_or(Vec::is_empty) {
        return Vec::new();
    }
    elimination::kernel_basis(&dense(matrix)).expect("exact nullspace over Q")
}

/// Exact rank over Q.
pub fn rank(matrix: &[Vec<Rat>]) -> usize {
    elimination::rank(&dense(matrix)).expect("exact rank over Q")
}

/// Product of rectangular matrices with matching inner dimension.
///
/// An empty slice of rows has no stored column count. Preserve the WDP
/// convention that an empty left matrix yields no rows and a right matrix
/// with no columns yields one empty row per left row.
pub fn matmul(a: &[Vec<Rat>], b: &[Vec<Rat>]) -> Matrix {
    if a.is_empty() || b.first().is_none_or(Vec::is_empty) {
        return vec![Vec::new(); a.len()];
    }
    let product = exact_matrix::multiply(&dense(a), &dense(b))
        .expect("exact product of matrices with matching dimensions");
    to_rows(&product).expect("valid product matrix")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wdp::core_types::{rat, rint};

    #[test]
    fn elimination_preserves_pivot_and_free_column_order() {
        let rows = vec![
            vec![rint(0), rint(2), rint(4), rint(0)],
            vec![rint(0), rint(1), rint(2), rint(1)],
            vec![rint(0), rint(0), rint(0), rint(0)],
        ];
        let (reduced, pivots) = rref(&rows);
        assert_eq!(pivots, [1, 3]);
        assert_eq!(
            reduced,
            [
                [rint(0), rint(1), rint(2), rint(0)],
                [rint(0), rint(0), rint(0), rint(1)],
                [rint(0), rint(0), rint(0), rint(0)],
            ]
        );
        assert_eq!(rank(&rows), 2);
        assert_eq!(
            nullspace(&rows),
            [
                [rint(1), rint(0), rint(0), rint(0)],
                [rint(0), rint(-2), rint(1), rint(0)],
            ]
        );
        let right = vec![
            vec![rat(1, 3)],
            vec![rint(0)],
            vec![rat(1, 2)],
            vec![rint(-1)],
        ];
        assert_eq!(matmul(&rows, &right), [[rint(2)], [rint(0)], [rint(0)]]);
    }

    #[test]
    fn empty_matrix_conventions_stay_at_the_wdp_boundary() {
        for rows in [Vec::new(), vec![Vec::new(), Vec::new()]] {
            assert_eq!(rref(&rows), (Vec::new(), Vec::new()));
            assert!(nullspace(&rows).is_empty());
            assert_eq!(rank(&rows), 0);
        }
        let rows = vec![vec![rint(1)], vec![rint(2)]];
        assert_eq!(matmul(&rows, &[Vec::new()]), vec![Vec::<Rat>::new(); 2]);
        assert_eq!(matmul(&rows, &[]), vec![Vec::<Rat>::new(); 2]);
        assert!(matmul(&[], &rows).is_empty());
    }
}
