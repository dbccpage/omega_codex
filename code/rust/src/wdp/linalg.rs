//! Exact row reduction over Q: RREF with pivot columns, nullspace basis, and rank.
//!
//! Port of the private helpers `_rref`, `_nullspace`, `_matrix_rank` in
//! `code/python/src/wdp/observer_completion.py` (reconstructed from the Python).
//! Rows are assumed rectangular; callers check this. AuthorityEffect: None.

use num_traits::{One, Zero};

use super::core_types::{Matrix, Rat};

/// Reduced row echelon form and pivot columns.
pub fn rref(matrix: &[Vec<Rat>]) -> (Matrix, Vec<usize>) {
    if matrix.is_empty() || matrix[0].is_empty() {
        return (Vec::new(), Vec::new());
    }
    let m = matrix.len();
    let n = matrix[0].len();
    let mut mat: Matrix = matrix.to_vec();
    let mut pivot_cols = Vec::new();
    let mut r = 0usize;
    for c in 0..n {
        let Some(p) = (r..m).find(|&i| !mat[i][c].is_zero()) else {
            continue;
        };
        mat.swap(r, p);
        let pv = mat[r][c].clone();
        for v in mat[r].iter_mut() {
            *v = &*v / &pv;
        }
        let pivot_row = mat[r].clone();
        for i in 0..m {
            if i != r && !mat[i][c].is_zero() {
                let factor = mat[i][c].clone();
                for (v, pr) in mat[i].iter_mut().zip(&pivot_row) {
                    *v = &*v - &factor * pr;
                }
            }
        }
        pivot_cols.push(c);
        r += 1;
        if r == m {
            break;
        }
    }
    (mat, pivot_cols)
}

/// Basis of the nullspace {x : M x = 0}, one vector per free column.
pub fn nullspace(matrix: &[Vec<Rat>]) -> Matrix {
    if matrix.is_empty() || matrix[0].is_empty() {
        return Vec::new();
    }
    let n = matrix[0].len();
    let (r, pivots) = rref(matrix);
    let free: Vec<usize> = (0..n).filter(|c| !pivots.contains(c)).collect();
    free.iter()
        .map(|&fc| {
            let mut v = vec![Rat::zero(); n];
            v[fc] = Rat::one();
            for (ri, &pc) in pivots.iter().enumerate() {
                v[pc] = -r[ri][fc].clone();
            }
            v
        })
        .collect()
}

/// Exact rank over Q.
pub fn rank(matrix: &[Vec<Rat>]) -> usize {
    rref(matrix).1.len()
}

/// Product `a * b` of rectangular matrices with matching inner dimension.
pub fn matmul(a: &[Vec<Rat>], b: &[Vec<Rat>]) -> Matrix {
    let inner = b.len();
    let cols = b.first().map_or(0, |r| r.len());
    a.iter()
        .map(|row| {
            (0..cols)
                .map(|j| (0..inner).fold(Rat::zero(), |acc, k| acc + &row[k] * &b[k][j]))
                .collect()
        })
        .collect()
}
