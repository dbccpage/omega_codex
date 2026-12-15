// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013__dense_matrix.rs bytes=15179 sha256=90163315cbf6fa3d50db99fd64962ed5fd5445a4ce944fb956103451b7db072b
//! # L013 — Dense Matrix Arithmetic Primitives
//!
//! Consolidated linear algebra over `Vec<Vec<f64>>` (nested-vector) matrices.
//!
//! This representation is used by higher-tier chain complex code (DGLA, HPL)
//! where matrices are built row-by-row. The flat `&[f64]` layout in
//! `l013/linalg.rs` is the complementary representation for spectral methods.
//!
//! Every function here is a single mathematical operator primitive:
//!
//! | Operator           | Category morphism            |
//! |--------------------|------------------------------|
//! | `zero`             | Initial object (0-arrow)     |
//! | `identity`         | Identity morphism            |
//! | `add` / `sub`      | Biproduct structure          |
//! | `multiply`         | Composition of linear maps   |
//! | `is_zero`          | Kernel test                  |
//! | `rank`             | Rank functor                 |
//! | `kernel_basis`     | Kernel object                |
//! | `image_basis`      | Image object                 |
//! | `determinant`      | Determinant functor          |
//! | `quotient_dimension` | dim(ker/im)               |
//!
//! ## Tower bridges
//!
//! ```text
//! down → l013/linalg (flat-layout complement)
//! up   → l097_1/homotopy_transfer (chain complexes)
//! up   → l097_1/derived_moduli (DGLA cohomology)
//! up   → l028 (homological algebra)
//! ```

/// Type alias for dense matrices.
pub type Mat = Vec<Vec<f64>>;

// ============================================================================
// Construction
// ============================================================================

/// Create a zero matrix with given dimensions.
pub fn zero(rows: usize, cols: usize) -> Mat {
    vec![vec![0.0; cols]; rows]
}

/// Create an identity matrix of size n.
pub fn identity(n: usize) -> Mat {
    let mut m = zero(n, n);
    (0..n).for_each(|i| m[i][i] = 1.0);
    m
}

// ============================================================================
// Predicates
// ============================================================================

/// Check if a matrix is approximately zero.
pub fn is_zero(m: &[Vec<f64>], tol: f64) -> bool {
    m.iter()
        .flat_map(|row| row.iter())
        .all(|&val| val.abs() <= tol)
}

// ============================================================================
// Arithmetic
// ============================================================================

/// Matrix addition: a + b.
pub fn add(a: &[Vec<f64>], b: &[Vec<f64>]) -> Mat {
    if a.is_empty() {
        return b.to_vec();
    }
    if b.is_empty() {
        return a.to_vec();
    }
    let rows = a.len();
    let cols = a[0].len();
    assert_eq!(rows, b.len(), "add: row mismatch");
    assert_eq!(cols, b[0].len(), "add: col mismatch");

    (0..rows)
        .map(|i| (0..cols).map(|j| a[i][j] + b[i][j]).collect())
        .collect()
}

/// Matrix subtraction: a − b.
pub fn sub(a: &[Vec<f64>], b: &[Vec<f64>]) -> Mat {
    if a.is_empty() {
        return b
            .iter()
            .map(|row| row.iter().map(|&x| -x).collect())
            .collect();
    }
    if b.is_empty() {
        return a.to_vec();
    }
    let rows = a.len();
    let cols = a[0].len();
    assert_eq!(rows, b.len(), "sub: row mismatch");
    assert_eq!(cols, b[0].len(), "sub: col mismatch");

    (0..rows)
        .map(|i| (0..cols).map(|j| a[i][j] - b[i][j]).collect())
        .collect()
}

/// Matrix multiplication: a · b.
/// a is (m × n), b is (n × p), result is (m × p).
pub fn multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Mat {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let m = a.len();
    let n = a[0].len();
    let p = b[0].len();
    assert_eq!(n, b.len(), "multiply: dimension mismatch");

    (0..m)
        .map(|i| {
            (0..p)
                .map(|j| (0..n).map(|k| a[i][k] * b[k][j]).sum::<f64>())
                .collect()
        })
        .collect()
}

// ============================================================================
// Decomposition
// ============================================================================

/// Compute the rank of a matrix via Gaussian elimination with partial pivoting.
pub fn rank(m: &[Vec<f64>], tol: f64) -> usize {
    if m.is_empty() {
        return 0;
    }
    let rows = m.len();
    let cols = m[0].len();
    let mut work: Mat = m.to_vec();

    let mut r = 0;
    let mut pivot_col = 0;

    for row in 0..rows {
        if pivot_col >= cols {
            break;
        }
        // partial pivot
        let (max_row, max_val) =
            (row..rows).fold((row, work[row][pivot_col].abs()), |(mr, mv), i| {
                let v = work[i][pivot_col].abs();
                if v > mv {
                    (i, v)
                } else {
                    (mr, mv)
                }
            });

        if max_val < tol {
            pivot_col += 1;
            continue;
        }

        work.swap(row, max_row);
        let pivot = work[row][pivot_col];
        for i in (row + 1)..rows {
            let factor = work[i][pivot_col] / pivot;
            (pivot_col..cols).for_each(|j| work[i][j] -= factor * work[row][j]);
        }
        r += 1;
        pivot_col += 1;
    }
    r
}

/// Row-reduce to RREF and return (reduced matrix, rank).
pub fn gaussian_elimination(m: &[Vec<f64>], tol: f64) -> (Mat, usize) {
    if m.is_empty() {
        return (vec![], 0);
    }
    let n_rows = m.len();
    let n_cols = m[0].len();
    let mut mat: Mat = m.to_vec();

    let mut r = 0;
    let mut pivot_col = 0;

    for row in 0..n_rows {
        if pivot_col >= n_cols {
            break;
        }
        let (max_row, max_val) =
            (row..n_rows).fold((row, mat[row][pivot_col].abs()), |(mr, mv), i| {
                let v = mat[i][pivot_col].abs();
                if v > mv {
                    (i, v)
                } else {
                    (mr, mv)
                }
            });

        if max_val < tol {
            pivot_col += 1;
            continue;
        }

        mat.swap(row, max_row);
        let pivot = mat[row][pivot_col];
        mat[row].iter_mut().for_each(|x| *x /= pivot);
        for i in 0..n_rows {
            if i != row {
                let factor = mat[i][pivot_col];
                (0..n_cols).for_each(|j| mat[i][j] -= factor * mat[row][j]);
            }
        }
        r += 1;
        pivot_col += 1;
    }
    (mat, r)
}

/// Compute a basis for the kernel (null space) of matrix m.
/// Returns vectors v such that m · v = 0.
pub fn kernel_basis(m: &[Vec<f64>], tol: f64) -> Vec<Vec<f64>> {
    if m.is_empty() {
        return vec![];
    }
    let rows = m.len();
    let cols = m[0].len();
    if cols == 0 {
        return vec![];
    }

    // Augment with identity to track column operations
    let mut aug: Mat = vec![vec![0.0; cols + cols]; rows];
    m.iter().enumerate().for_each(|(i, row)| {
        row.iter().enumerate().for_each(|(j, &val)| aug[i][j] = val);
    });

    // Row reduce
    let mut pivot_row = 0;
    let mut pivot_cols = vec![];

    for col in 0..cols {
        if pivot_row >= rows {
            break;
        }

        let (max_row, max_val) =
            (pivot_row..rows).fold((pivot_row, aug[pivot_row][col].abs()), |(mr, mv), i| {
                let v = aug[i][col].abs();
                if v > mv {
                    (i, v)
                } else {
                    (mr, mv)
                }
            });

        if max_val < tol {
            continue;
        }

        aug.swap(pivot_row, max_row);
        pivot_cols.push(col);

        let pivot = aug[pivot_row][col];
        let total = cols + cols;
        (0..total).for_each(|j| aug[pivot_row][j] /= pivot);

        for i in 0..rows {
            if i != pivot_row {
                let factor = aug[i][col];
                (0..total).for_each(|j| aug[i][j] -= factor * aug[pivot_row][j]);
            }
        }

        pivot_row += 1;
    }

    // Free variables are columns not in pivot_cols
    let free_cols: Vec<usize> = (0..cols).filter(|c| !pivot_cols.contains(c)).collect();

    // Build kernel basis from free variables
    free_cols
        .iter()
        .map(|&free| {
            let mut v = vec![0.0; cols];
            v[free] = 1.0;
            for (prow, &pcol) in pivot_cols.iter().enumerate() {
                if prow < rows {
                    v[pcol] = -aug[prow][free];
                }
            }
            v
        })
        .collect()
}

/// Compute a basis for the image (column space) of a matrix.
pub fn image_basis(matrix: &[Vec<f64>], tol: f64) -> Vec<Vec<f64>> {
    if matrix.is_empty() {
        return vec![];
    }
    let n_cols = matrix[0].len();
    if n_cols == 0 {
        return vec![];
    }

    let (rref, rk) = gaussian_elimination(matrix, tol);
    let mut basis = Vec::new();
    let mut col = 0;

    for row in 0..rk.min(rref.len()) {
        while col < n_cols {
            if rref[row][col].abs() > tol {
                let column: Vec<f64> = matrix.iter().map(|r| r[col]).collect();
                basis.push(column);
                col += 1;
                break;
            }
            col += 1;
        }
    }
    basis
}

/// Compute dim(ker / im) = dim(ker) − dim(im ∩ ker).
///
/// Standard rank-nullity approach: for H^k = ker(d_k) / im(d_{k−1}),
/// dim H^k = dim ker(d_k) − rank(d_{k−1}).
pub fn quotient_dimension(kernel: &[Vec<f64>], image: &[Vec<f64>], tol: f64) -> usize {
    let ker_dim = kernel.len();
    if ker_dim == 0 || image.is_empty() {
        return ker_dim;
    }
    let image_rank = gaussian_elimination(image, tol).1;
    ker_dim.saturating_sub(image_rank)
}

/// Compute the determinant of a square matrix via LU decomposition.
pub fn determinant(m: &[Vec<f64>]) -> f64 {
    if m.is_empty() {
        return 1.0;
    }
    let n = m.len();
    assert!(
        m.iter().all(|row| row.len() == n),
        "determinant: not square"
    );

    let mut work: Mat = m.to_vec();
    let mut det = 1.0;

    for col in 0..n {
        // Partial pivot
        let (max_row, _) = (col..n).fold((col, work[col][col].abs()), |(mr, mv), i| {
            let v = work[i][col].abs();
            if v > mv {
                (i, v)
            } else {
                (mr, mv)
            }
        });

        if work[max_row][col].abs() < 1e-15 {
            return 0.0;
        }
        if max_row != col {
            work.swap(col, max_row);
            det = -det;
        }

        det *= work[col][col];
        let pivot = work[col][col];
        for i in (col + 1)..n {
            let factor = work[i][col] / pivot;
            ((col + 1)..n).for_each(|j| work[i][j] -= factor * work[col][j]);
        }
    }
    det
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    #[test]
    fn test_zero_matrix() {
        let z = zero(3, 4);
        assert_eq!(z.len(), 3);
        assert_eq!(z[0].len(), 4);
        assert!(is_zero(&z, TOL));
    }

    #[test]
    fn test_identity_matrix() {
        let id = identity(3);
        assert!((id[0][0] - 1.0).abs() < TOL);
        assert!((id[1][1] - 1.0).abs() < TOL);
        assert!((id[2][2] - 1.0).abs() < TOL);
        assert!((id[0][1]).abs() < TOL);
    }

    #[test]
    fn test_multiply_correctness() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = multiply(&a, &b);
        assert!((c[0][0] - 19.0).abs() < TOL);
        assert!((c[0][1] - 22.0).abs() < TOL);
        assert!((c[1][0] - 43.0).abs() < TOL);
        assert!((c[1][1] - 50.0).abs() < TOL);
    }

    #[test]
    fn test_multiply_identity() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let id = identity(2);
        let ai = multiply(&a, &id);
        assert!((ai[0][0] - 1.0).abs() < TOL);
        assert!((ai[1][1] - 4.0).abs() < TOL);
    }

    #[test]
    fn test_add_sub() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let s = add(&a, &b);
        let d = sub(&a, &b);
        assert!((s[0][0] - 6.0).abs() < TOL);
        assert!((d[0][0] - (-4.0)).abs() < TOL);
    }

    #[test]
    fn test_rank_full() {
        let m = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        assert_eq!(rank(&m, TOL), 2);
    }

    #[test]
    fn test_rank_deficient() {
        let m = vec![vec![1.0, 2.0], vec![2.0, 4.0]];
        assert_eq!(rank(&m, TOL), 1);
    }

    #[test]
    fn test_kernel_basis_known() {
        let m = vec![vec![1.0, 1.0], vec![1.0, 1.0]];
        let basis = kernel_basis(&m, TOL);
        assert_eq!(basis.len(), 1);
        let v = &basis[0];
        let mv0 = m[0][0] * v[0] + m[0][1] * v[1];
        assert!(mv0.abs() < TOL);
    }

    #[test]
    fn test_determinant_2x2() {
        let m = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let det = determinant(&m);
        // det = 1*4 - 2*3 = -2
        assert!((det - (-2.0)).abs() < TOL);
    }

    #[test]
    fn test_determinant_identity() {
        let id = identity(3);
        assert!((determinant(&id) - 1.0).abs() < TOL);
    }

    #[test]
    fn test_determinant_singular() {
        let m = vec![vec![1.0, 2.0], vec![2.0, 4.0]];
        assert!(determinant(&m).abs() < TOL);
    }

    #[test]
    fn test_empty_matrix_operations() {
        let empty: Vec<Vec<f64>> = vec![];
        assert!(is_zero(&empty, TOL));
        assert_eq!(rank(&empty, TOL), 0);
        assert!(kernel_basis(&empty, TOL).is_empty());
    }

    #[test]
    fn test_gaussian_elimination_rref() {
        let m = vec![vec![1.0, 2.0, 3.0], vec![4.0, 5.0, 6.0]];
        let (rref, r) = gaussian_elimination(&m, TOL);
        assert_eq!(r, 2);
        assert!((rref[0][0] - 1.0).abs() < TOL);
        assert!((rref[1][1] - 1.0).abs() < TOL);
    }

    #[test]
    fn test_image_basis_computation() {
        let m = vec![vec![1.0, 0.0], vec![0.0, 1.0], vec![0.0, 0.0]];
        let basis = image_basis(&m, TOL);
        assert_eq!(basis.len(), 2);
    }

    #[test]
    fn test_quotient_dimension() {
        // ker has 3 vectors, image has rank 1 → quotient dim = 2
        let kernel = vec![
            vec![1.0, 0.0, 0.0],
            vec![0.0, 1.0, 0.0],
            vec![0.0, 0.0, 1.0],
        ];
        let image = vec![vec![1.0, 0.0, 0.0]];
        assert_eq!(quotient_dimension(&kernel, &image, TOL), 2);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l013__dense_matrix.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__dense_matrix.rs bytes=11646 sha256=c21a84c60e887536a294e5195feddc4ce931bf52cdbb540b7ca186e95c1eadcc

pub type Mat = Vec<Vec<f64>>;

pub fn zero(rows: usize, cols: usize) -> Mat {
    vec![vec![0.0; cols]; rows]
}

pub fn identity(n: usize) -> Mat {
    let mut m = zero(n, n);
    (0..n).for_each(|i| m[i][i] = 1.0);
    m
}

pub fn is_zero(m: &[Vec<f64>], tol: f64) -> bool {
    m.iter()
        .flat_map(|row| row.iter())
        .all(|&val| val.abs() <= tol)
}

pub fn add(a: &[Vec<f64>], b: &[Vec<f64>]) -> Mat {
    if a.is_empty() {
        return b.to_vec();
    }
    if b.is_empty() {
        return a.to_vec();
    }
    let rows = a.len();
    let cols = a[0].len();
    assert_eq!(rows, b.len(), "add: row mismatch");
    assert_eq!(cols, b[0].len(), "add: col mismatch");

    (0..rows)
        .map(|i| (0..cols).map(|j| a[i][j] + b[i][j]).collect())
        .collect()
}

pub fn sub(a: &[Vec<f64>], b: &[Vec<f64>]) -> Mat {
    if a.is_empty() {
        return b
            .iter()
            .map(|row| row.iter().map(|&x| -x).collect())
            .collect();
    }
    if b.is_empty() {
        return a.to_vec();
    }
    let rows = a.len();
    let cols = a[0].len();
    assert_eq!(rows, b.len(), "sub: row mismatch");
    assert_eq!(cols, b[0].len(), "sub: col mismatch");

    (0..rows)
        .map(|i| (0..cols).map(|j| a[i][j] - b[i][j]).collect())
        .collect()
}

pub fn multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Mat {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let m = a.len();
    let n = a[0].len();
    let p = b[0].len();
    assert_eq!(n, b.len(), "multiply: dimension mismatch");

    (0..m)
        .map(|i| {
            (0..p)
                .map(|j| (0..n).map(|k| a[i][k] * b[k][j]).sum::<f64>())
                .collect()
        })
        .collect()
}

pub fn rank(m: &[Vec<f64>], tol: f64) -> usize {
    if m.is_empty() {
        return 0;
    }
    let rows = m.len();
    let cols = m[0].len();
    let mut work: Mat = m.to_vec();

    let mut r = 0;
    let mut pivot_col = 0;

    for row in 0..rows {
        if pivot_col >= cols {
            break;
        }
        let (max_row, max_val) =
            (row..rows).fold((row, work[row][pivot_col].abs()), |(mr, mv), i| {
                let v = work[i][pivot_col].abs();
                if v > mv {
                    (i, v)
                } else {
                    (mr, mv)
                }
            });

        if max_val < tol {
            pivot_col += 1;
            continue;
        }

        work.swap(row, max_row);
        let pivot = work[row][pivot_col];
        for i in (row + 1)..rows {
            let factor = work[i][pivot_col] / pivot;
            (pivot_col..cols).for_each(|j| work[i][j] -= factor * work[row][j]);
        }
        r += 1;
        pivot_col += 1;
    }
    r
}

pub fn gaussian_elimination(m: &[Vec<f64>], tol: f64) -> (Mat, usize) {
    if m.is_empty() {
        return (vec![], 0);
    }
    let n_rows = m.len();
    let n_cols = m[0].len();
    let mut mat: Mat = m.to_vec();

    let mut r = 0;
    let mut pivot_col = 0;

    for row in 0..n_rows {
        if pivot_col >= n_cols {
            break;
        }
        let (max_row, max_val) =
            (row..n_rows).fold((row, mat[row][pivot_col].abs()), |(mr, mv), i| {
                let v = mat[i][pivot_col].abs();
                if v > mv {
                    (i, v)
                } else {
                    (mr, mv)
                }
            });

        if max_val < tol {
            pivot_col += 1;
            continue;
        }

        mat.swap(row, max_row);
        let pivot = mat[row][pivot_col];
        mat[row].iter_mut().for_each(|x| *x /= pivot);
        for i in 0..n_rows {
            if i != row {
                let factor = mat[i][pivot_col];
                (0..n_cols).for_each(|j| mat[i][j] -= factor * mat[row][j]);
            }
        }
        r += 1;
        pivot_col += 1;
    }
    (mat, r)
}

pub fn kernel_basis(m: &[Vec<f64>], tol: f64) -> Vec<Vec<f64>> {
    if m.is_empty() {
        return vec![];
    }
    let rows = m.len();
    let cols = m[0].len();
    if cols == 0 {
        return vec![];
    }

    let mut aug: Mat = vec![vec![0.0; cols + cols]; rows];
    m.iter().enumerate().for_each(|(i, row)| {
        row.iter().enumerate().for_each(|(j, &val)| aug[i][j] = val);
    });

    let mut pivot_row = 0;
    let mut pivot_cols = vec![];

    for col in 0..cols {
        if pivot_row >= rows {
            break;
        }

        let (max_row, max_val) =
            (pivot_row..rows).fold((pivot_row, aug[pivot_row][col].abs()), |(mr, mv), i| {
                let v = aug[i][col].abs();
                if v > mv {
                    (i, v)
                } else {
                    (mr, mv)
                }
            });

        if max_val < tol {
            continue;
        }

        aug.swap(pivot_row, max_row);
        pivot_cols.push(col);

        let pivot = aug[pivot_row][col];
        let total = cols + cols;
        (0..total).for_each(|j| aug[pivot_row][j] /= pivot);

        for i in 0..rows {
            if i != pivot_row {
                let factor = aug[i][col];
                (0..total).for_each(|j| aug[i][j] -= factor * aug[pivot_row][j]);
            }
        }

        pivot_row += 1;
    }

    let free_cols: Vec<usize> = (0..cols).filter(|c| !pivot_cols.contains(c)).collect();

    free_cols
        .iter()
        .map(|&free| {
            let mut v = vec![0.0; cols];
            v[free] = 1.0;
            for (prow, &pcol) in pivot_cols.iter().enumerate() {
                if prow < rows {
                    v[pcol] = -aug[prow][free];
                }
            }
            v
        })
        .collect()
}

pub fn image_basis(matrix: &[Vec<f64>], tol: f64) -> Vec<Vec<f64>> {
    if matrix.is_empty() {
        return vec![];
    }
    let n_cols = matrix[0].len();
    if n_cols == 0 {
        return vec![];
    }

    let (rref, rk) = gaussian_elimination(matrix, tol);
    let mut basis = Vec::new();
    let mut col = 0;

    for row in 0..rk.min(rref.len()) {
        while col < n_cols {
            if rref[row][col].abs() > tol {
                let column: Vec<f64> = matrix.iter().map(|r| r[col]).collect();
                basis.push(column);
                col += 1;
                break;
            }
            col += 1;
        }
    }
    basis
}

pub fn quotient_dimension(kernel: &[Vec<f64>], image: &[Vec<f64>], tol: f64) -> usize {
    let ker_dim = kernel.len();
    if ker_dim == 0 || image.is_empty() {
        return ker_dim;
    }
    let image_rank = gaussian_elimination(image, tol).1;
    ker_dim.saturating_sub(image_rank)
}

pub fn determinant(m: &[Vec<f64>]) -> f64 {
    if m.is_empty() {
        return 1.0;
    }
    let n = m.len();
    assert!(
        m.iter().all(|row| row.len() == n),
        "determinant: not square"
    );

    let mut work: Mat = m.to_vec();
    let mut det = 1.0;

    for col in 0..n {
        let (max_row, _) = (col..n).fold((col, work[col][col].abs()), |(mr, mv), i| {
            let v = work[i][col].abs();
            if v > mv {
                (i, v)
            } else {
                (mr, mv)
            }
        });

        if work[max_row][col].abs() < 1e-15 {
            return 0.0;
        }
        if max_row != col {
            work.swap(col, max_row);
            det = -det;
        }

        det *= work[col][col];
        let pivot = work[col][col];
        for i in (col + 1)..n {
            let factor = work[i][col] / pivot;
            ((col + 1)..n).for_each(|j| work[i][j] -= factor * work[col][j]);
        }
    }
    det
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    #[test]
    fn test_zero_matrix() {
        let z = zero(3, 4);
        assert_eq!(z.len(), 3);
        assert_eq!(z[0].len(), 4);
        assert!(is_zero(&z, TOL));
    }

    #[test]
    fn test_identity_matrix() {
        let id = identity(3);
        assert!((id[0][0] - 1.0).abs() < TOL);
        assert!((id[1][1] - 1.0).abs() < TOL);
        assert!((id[2][2] - 1.0).abs() < TOL);
        assert!((id[0][1]).abs() < TOL);
    }

    #[test]
    fn test_multiply_correctness() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = multiply(&a, &b);
        assert!((c[0][0] - 19.0).abs() < TOL);
        assert!((c[0][1] - 22.0).abs() < TOL);
        assert!((c[1][0] - 43.0).abs() < TOL);
        assert!((c[1][1] - 50.0).abs() < TOL);
    }

    #[test]
    fn test_multiply_identity() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let id = identity(2);
        let ai = multiply(&a, &id);
        assert!((ai[0][0] - 1.0).abs() < TOL);
        assert!((ai[1][1] - 4.0).abs() < TOL);
    }

    #[test]
    fn test_add_sub() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let s = add(&a, &b);
        let d = sub(&a, &b);
        assert!((s[0][0] - 6.0).abs() < TOL);
        assert!((d[0][0] - (-4.0)).abs() < TOL);
    }

    #[test]
    fn test_rank_full() {
        let m = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        assert_eq!(rank(&m, TOL), 2);
    }

    #[test]
    fn test_rank_deficient() {
        let m = vec![vec![1.0, 2.0], vec![2.0, 4.0]];
        assert_eq!(rank(&m, TOL), 1);
    }

    #[test]
    fn test_kernel_basis_known() {
        let m = vec![vec![1.0, 1.0], vec![1.0, 1.0]];
        let basis = kernel_basis(&m, TOL);
        assert_eq!(basis.len(), 1);
        let v = &basis[0];
        let mv0 = m[0][0] * v[0] + m[0][1] * v[1];
        assert!(mv0.abs() < TOL);
    }

    #[test]
    fn test_determinant_2x2() {
        let m = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let det = determinant(&m);
        assert!((det - (-2.0)).abs() < TOL);
    }

    #[test]
    fn test_determinant_identity() {
        let id = identity(3);
        assert!((determinant(&id) - 1.0).abs() < TOL);
    }

    #[test]
    fn test_determinant_singular() {
        let m = vec![vec![1.0, 2.0], vec![2.0, 4.0]];
        assert!(determinant(&m).abs() < TOL);
    }

    #[test]
    fn test_empty_matrix_operations() {
        let empty: Vec<Vec<f64>> = vec![];
        assert!(is_zero(&empty, TOL));
        assert_eq!(rank(&empty, TOL), 0);
        assert!(kernel_basis(&empty, TOL).is_empty());
    }

    #[test]
    fn test_gaussian_elimination_rref() {
        let m = vec![vec![1.0, 2.0, 3.0], vec![4.0, 5.0, 6.0]];
        let (rref, r) = gaussian_elimination(&m, TOL);
        assert_eq!(r, 2);
        assert!((rref[0][0] - 1.0).abs() < TOL);
        assert!((rref[1][1] - 1.0).abs() < TOL);
    }

    #[test]
    fn test_image_basis_computation() {
        let m = vec![vec![1.0, 0.0], vec![0.0, 1.0], vec![0.0, 0.0]];
        let basis = image_basis(&m, TOL);
        assert_eq!(basis.len(), 2);
    }

    #[test]
    fn test_quotient_dimension() {
        let kernel = vec![
            vec![1.0, 0.0, 0.0],
            vec![0.0, 1.0, 0.0],
            vec![0.0, 0.0, 1.0],
        ];
        let image = vec![vec![1.0, 0.0, 0.0]];
        assert_eq!(quotient_dimension(&kernel, &image, TOL), 2);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__dense_matrix.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_1_1__dense_matrix.rs bytes=328 sha256=e6d357920c3b9c38722021f77e3331e3b533a1f5850feb0e321ba4a28176369e
//! Dense Matrix Arithmetic — re-export hub
//!
//! Canonical implementation moved to `l013/dense_matrix.rs` (Linear Algebra, Tier 3).
//! This module exists solely for backward compatibility so existing
//! `l097_1_1::dense_matrix::*` paths continue to resolve.

pub use crate::ascent::lambdas::l013::dense_matrix::*;
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_1_1__dense_matrix.rs
