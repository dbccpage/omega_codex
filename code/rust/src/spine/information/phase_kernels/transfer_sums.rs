//! DER-11508. Signed against absolute closed-path sums of a transfer matrix (milestone 5.6).
//!
//! Lean module mirrored: `PhaseKernels.TransferSums` (`entry_bound`, `trace_bound`,
//! `nonneg_equal`, `nonneg_trace`; the fixture `Triangle`). Integer matrices only: a rational
//! transfer `T` is scaled by a common denominator first, which multiplies both sums at length
//! `m` by the same power.
//!
//! `trace_pow` is `Tr T^m` by matrix products; `path_census` lists every closed path
//! `x0 -> x1 -> ... -> x0` of length `m` with its weight, so the two are compared, and the
//! absolute sum is the same census with each weight replaced by its absolute value.

pub type Mat = Vec<Vec<i64>>;

pub fn identity(n: usize) -> Mat {
    (0..n).map(|i| (0..n).map(|j| (i == j) as i64).collect()).collect()
}

pub fn mul(a: &Mat, b: &Mat) -> Mat {
    let n = a.len();
    (0..n).map(|i| (0..n).map(|j| (0..n).map(|k| a[i][k] * b[k][j]).sum()).collect()).collect()
}

pub fn pow(a: &Mat, m: u32) -> Mat {
    let mut r = identity(a.len());
    for _ in 0..m {
        r = mul(&r, a);
    }
    r
}

pub fn abs(a: &Mat) -> Mat {
    a.iter().map(|row| row.iter().map(|x| x.abs()).collect()).collect()
}

pub fn trace(a: &Mat) -> i64 {
    (0..a.len()).map(|i| a[i][i]).sum()
}

/// `(Tr T^m, Tr |T|^m)`.
pub fn sums(t: &Mat, m: u32) -> (i64, i64) {
    (trace(&pow(t, m)), trace(&pow(&abs(t), m)))
}

/// Every closed path of length `m >= 1` with its weight `T x0 x1 ... T x_{m-1} x0`.
pub fn path_census(t: &Mat, m: u32) -> Vec<(Vec<usize>, i64)> {
    let n = t.len();
    let mut out = Vec::new();
    let total = n.pow(m);
    for code in 0..total {
        let mut c = code;
        let mut xs = Vec::with_capacity(m as usize);
        for _ in 0..m {
            xs.push(c % n);
            c /= n;
        }
        let mut w = 1i64;
        for k in 0..m as usize {
            w *= t[xs[k]][xs[(k + 1) % m as usize]];
        }
        out.push((xs, w));
    }
    out
}

/// `T3 = 3 T = 3 I - 2 A` on the triangle: the Euler transfer `T = I - (2/3) H` of two free
/// fermions on three sites, `H = A` in the occupation basis (the cycle sign `-1` is carried by
/// the negative entries).
pub fn triangle() -> Mat {
    (0..3).map(|i| (0..3).map(|j| if i == j { 3 } else { -2 }).collect()).collect()
}

/// `T v` for a vector `v`.
pub fn apply(t: &Mat, v: &[i64]) -> Vec<i64> {
    t.iter().map(|row| row.iter().zip(v).map(|(a, b)| a * b).sum()).collect()
}

/// Every `n x n` matrix with entries in `-r..=r`.
pub fn box_matrices(n: usize, r: i64) -> Vec<Mat> {
    let side = (2 * r + 1) as usize;
    let total = side.pow((n * n) as u32);
    (0..total)
        .map(|code| {
            let mut c = code;
            let mut m = vec![vec![0i64; n]; n];
            for row in m.iter_mut() {
                for e in row.iter_mut() {
                    *e = (c % side) as i64 - r;
                    c /= side;
                }
            }
            m
        })
        .collect()
}
