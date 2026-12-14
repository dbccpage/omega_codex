//! Dense complex linear algebra on small matrices (dim <= 16).
//!
//! Strategy notes (recorded in CLAIM_LEDGER):
//! * Hermitian eigenvalues are computed by embedding H = A + iB into the real
//!   symmetric matrix S = [[A, -B], [B, A]] (spec S = spec H duplicated) and
//!   running cyclic Jacobi. We never need eigenvectors: matrix square roots
//!   (Uhlmann fidelity) go through Denman-Beavers iteration instead.
//! * All fixtures used in *exact* tests use dyadic-rational entries (k/2^m),
//!   on which f64 arithmetic is exact, so residuals of exactly 0.0 are
//!   meaningful. Non-dyadic constructions are Numerical diagnostics.

use crate::numeric::Cx;

#[derive(Clone, Debug)]
pub struct Mat {
    pub rows: usize,
    pub cols: usize,
    pub data: Vec<Cx>,
}

impl Mat {
    pub fn zeros(rows: usize, cols: usize) -> Self {
        Mat {
            rows,
            cols,
            data: vec![Cx::ZERO; rows * cols],
        }
    }

    pub fn identity(n: usize) -> Self {
        let mut m = Mat::zeros(n, n);
        for i in 0..n {
            m.set(i, i, Cx::ONE);
        }
        m
    }

    /// Diagonal matrix with real entries.
    pub fn diag(values: &[f64]) -> Self {
        let n = values.len();
        let mut m = Mat::zeros(n, n);
        for (i, &v) in values.iter().enumerate() {
            m.set(i, i, Cx::real(v));
        }
        m
    }

    pub fn from_real(rows: usize, cols: usize, values: &[f64]) -> Self {
        assert_eq!(values.len(), rows * cols);
        Mat {
            rows,
            cols,
            data: values.iter().map(|&v| Cx::real(v)).collect(),
        }
    }

    #[inline]
    pub fn get(&self, i: usize, j: usize) -> Cx {
        self.data[i * self.cols + j]
    }

    #[inline]
    pub fn set(&mut self, i: usize, j: usize, v: Cx) {
        self.data[i * self.cols + j] = v;
    }

    #[inline]
    pub fn get_re(&self, i: usize, j: usize) -> f64 {
        self.get(i, j).re
    }

    pub fn add(&self, other: &Mat) -> Mat {
        assert_eq!((self.rows, self.cols), (other.rows, other.cols));
        let mut m = self.clone();
        for k in 0..m.data.len() {
            m.data[k] = m.data[k].add(other.data[k]);
        }
        m
    }

    pub fn sub(&self, other: &Mat) -> Mat {
        assert_eq!((self.rows, self.cols), (other.rows, other.cols));
        let mut m = self.clone();
        for k in 0..m.data.len() {
            m.data[k] = m.data[k].sub(other.data[k]);
        }
        m
    }

    pub fn scale(&self, k: f64) -> Mat {
        let mut m = self.clone();
        for v in m.data.iter_mut() {
            *v = v.scale(k);
        }
        m
    }

    pub fn matmul(&self, other: &Mat) -> Mat {
        assert_eq!(self.cols, other.rows);
        let mut out = Mat::zeros(self.rows, other.cols);
        for i in 0..self.rows {
            for k in 0..self.cols {
                let a = self.get(i, k);
                if a.norm_sq() == 0.0 {
                    continue;
                }
                for j in 0..other.cols {
                    let b = other.get(k, j);
                    let acc = out.get(i, j).add(a.mul(b));
                    out.set(i, j, acc);
                }
            }
        }
        out
    }

    pub fn adjoint(&self) -> Mat {
        let mut m = Mat::zeros(self.cols, self.rows);
        for i in 0..self.rows {
            for j in 0..self.cols {
                m.set(j, i, self.get(i, j).conj());
            }
        }
        m
    }

    pub fn trace(&self) -> Cx {
        assert_eq!(self.rows, self.cols);
        let mut t = Cx::ZERO;
        for i in 0..self.rows {
            t = t.add(self.get(i, i));
        }
        t
    }

    pub fn is_square(&self) -> bool {
        self.rows == self.cols
    }

    /// Hermitian within a numerical tolerance (diagnostic check).
    pub fn is_hermitian_tol(&self, tol: f64) -> bool {
        if !self.is_square() {
            return false;
        }
        for i in 0..self.rows {
            for j in 0..self.cols {
                let d = self.get(i, j).sub(self.get(j, i).conj());
                if d.abs() > tol {
                    return false;
                }
            }
        }
        true
    }

    /// Bitwise Hermitian (exact; meaningful for dyadic entries).
    pub fn is_hermitian_exact(&self) -> bool {
        if !self.is_square() {
            return false;
        }
        for i in 0..self.rows {
            for j in 0..self.cols {
                if self.get(i, j) != self.get(j, i).conj() {
                    return false;
                }
            }
        }
        true
    }

    pub fn frob_norm(&self) -> f64 {
        self.data.iter().map(|v| v.norm_sq()).sum::<f64>().sqrt()
    }

    /// Kronecker product `self (x) other`.
    pub fn kron(&self, other: &Mat) -> Mat {
        let mut out = Mat::zeros(self.rows * other.rows, self.cols * other.cols);
        for i in 0..self.rows {
            for j in 0..self.cols {
                let a = self.get(i, j);
                for k in 0..other.rows {
                    for l in 0..other.cols {
                        out.set(i * other.rows + k, j * other.cols + l, a.mul(other.get(k, l)));
                    }
                }
            }
        }
        out
    }
}

/// Cyclic Jacobi eigenvalues for a real symmetric matrix (row-major Vec<Vec<f64>>).
pub fn jacobi_sym_eigenvalues(mut a: Vec<Vec<f64>>, max_sweeps: usize) -> Vec<f64> {
    let n = a.len();
    for _ in 0..max_sweeps {
        let mut off = 0.0;
        for i in 0..n {
            for j in (i + 1)..n {
                off += a[i][j] * a[i][j];
            }
        }
        if off < 1e-26 {
            break;
        }
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p][q];
                if apq.abs() < 1e-16 {
                    continue;
                }
                let app = a[p][p];
                let aqq = a[q][q];
                let theta = (aqq - app) / (2.0 * apq);
                let t = if theta >= 0.0 {
                    1.0 / (theta + (theta * theta + 1.0).sqrt())
                } else {
                    1.0 / (theta - (theta * theta + 1.0).sqrt())
                };
                let c = 1.0 / (t * t + 1.0).sqrt();
                let s = t * c;
                a[p][p] = app - t * apq;
                a[q][q] = aqq + t * apq;
                a[p][q] = 0.0;
                a[q][p] = 0.0;
                for i in 0..n {
                    if i != p && i != q {
                        let aip = a[i][p];
                        let aiq = a[i][q];
                        a[i][p] = c * aip - s * aiq;
                        a[p][i] = a[i][p];
                        a[i][q] = s * aip + c * aiq;
                        a[q][i] = a[i][q];
                    }
                }
            }
        }
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigs.sort_by(|x, y| x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal));
    eigs
}

/// Eigenvalues of a Hermitian matrix, ascending, via the real embedding
/// S = [[Re, -Im],[Im, Re]] whose spectrum is spec(H) with each value doubled.
pub fn hermitian_eigenvalues(h: &Mat) -> Vec<f64> {
    assert!(h.is_square());
    let n = h.rows;
    let mut s = vec![vec![0.0; 2 * n]; 2 * n];
    for i in 0..n {
        for j in 0..n {
            let z = h.get(i, j);
            s[i][j] = z.re;
            s[i][j + n] = -z.im;
            s[i + n][j] = z.im;
            s[i + n][n + j] = z.re;
        }
    }
    let e = jacobi_sym_eigenvalues(s, 60);
    // Each eigenvalue of H appears exactly twice in spec(S); take every other
    // sorted entry.
    (0..n).map(|i| e[2 * i]).collect()
}

/// Trace norm (sum of |eigenvalues|) of a Hermitian matrix.
pub fn trace_norm(h: &Mat) -> f64 {
    hermitian_eigenvalues(h).iter().map(|v| v.abs()).sum()
}

/// Complex Gauss-Jordan inverse. Returns None when (numerically) singular.
pub fn mat_inverse(a: &Mat) -> Option<Mat> {
    assert!(a.is_square());
    let n = a.rows;
    let mut m = a.clone();
    let mut inv = Mat::identity(n);
    for col in 0..n {
        // partial pivot on |a[*,col]|
        let mut pivot = col;
        let mut best = m.get(col, col).abs();
        for r in (col + 1)..n {
            let v = m.get(r, col).abs();
            if v > best {
                best = v;
                pivot = r;
            }
        }
        if best < 1e-13 {
            return None;
        }
        if pivot != col {
            for j in 0..n {
                let t = m.get(col, j);
                m.set(col, j, m.get(pivot, j));
                m.set(pivot, j, t);
                let t = inv.get(col, j);
                inv.set(col, j, inv.get(pivot, j));
                inv.set(pivot, j, t);
            }
        }
        let d = m.get(col, col);
        let inv_d = 1.0 / d.norm_sq();
        for j in 0..n {
            m.set(col, j, m.get(col, j).mul(d.conj()).scale(inv_d));
            inv.set(col, j, inv.get(col, j).mul(d.conj()).scale(inv_d));
        }
        for r in 0..n {
            if r == col {
                continue;
            }
            let f = m.get(r, col);
            if f.norm_sq() == 0.0 {
                continue;
            }
            for j in 0..n {
                let v = m.get(r, j).sub(f.mul(m.get(col, j)));
                m.set(r, j, v);
                let w = inv.get(r, j).sub(f.mul(inv.get(col, j)));
                inv.set(r, j, w);
            }
        }
    }
    Some(inv)
}

/// Denman-Beavers square root of a PSD matrix (diagnostic; regularized by
/// 1e-12 I when singular). Used only inside Uhlmann fidelity.
pub fn db_sqrt_psd(a: &Mat) -> Mat {
    assert!(a.is_square());
    let n = a.rows;
    let reg = a.add(&Mat::identity(n).scale(1e-12));
    let mut x = reg.clone();
    let mut y = Mat::identity(n);
    for _ in 0..80 {
        let xi = match mat_inverse(&x) {
            Some(v) => v,
            None => break,
        };
        let yi = match mat_inverse(&y) {
            Some(v) => v,
            None => break,
        };
        // Denman-Beavers: X <- (X + Y^{-1})/2, Y <- (Y + X^{-1})/2
        let x2 = x.add(&yi).scale(0.5);
        let y2 = y.add(&xi).scale(0.5);
        x = x2;
        y = y2;
        let prod = x.matmul(&x);
        if prod.sub(&reg).frob_norm() < 1e-11 {
            break;
        }
    }
    x
}

/// Decompose a flat index over subsystem dims `dims` into per-subsystem indices.
pub fn decompose_index(mut idx: usize, dims: &[usize]) -> Vec<usize> {
    let mut out = vec![0usize; dims.len()];
    for i in (0..dims.len()).rev() {
        out[i] = idx % dims[i];
        idx /= dims[i];
    }
    out
}

/// Recompose per-subsystem indices into a flat index.
pub fn compose_index(parts: &[usize], dims: &[usize]) -> usize {
    let mut idx = 0usize;
    for i in 0..dims.len() {
        idx = idx * dims[i] + parts[i];
    }
    idx
}

/// Partial trace keeping the subsystems in `keep` (kept in original order).
/// `rho` acts on the tensor product of `dims`.
pub fn partial_trace(rho: &Mat, dims: &[usize], keep: &[usize]) -> Mat {
    let total: usize = dims.iter().product();
    assert_eq!(rho.rows, total);
    assert_eq!(rho.cols, total);
    let kept_dims: Vec<usize> = keep.iter().map(|&k| dims[k]).collect();
    let traced: Vec<usize> = (0..dims.len())
        .filter(|i| !keep.contains(i))
        .collect();
    let traced_dims: Vec<usize> = traced.iter().map(|&t| dims[t]).collect();
    let out_total: usize = kept_dims.iter().product();
    let tcount: usize = traced_dims.iter().product();
    let mut out = Mat::zeros(out_total, out_total);
    for rk in 0..out_total {
        let rd = decompose_index(rk, &kept_dims);
        for rc in 0..out_total {
            let cd = decompose_index(rc, &kept_dims);
            let mut acc = Cx::ZERO;
            for tflat in 0..tcount.max(1) {
                let td = if tcount == 0 {
                    Vec::new()
                } else {
                    decompose_index(tflat, &traced_dims)
                };
                let mut full_r = vec![0usize; dims.len()];
                let mut full_c = vec![0usize; dims.len()];
                for (pos, &k) in keep.iter().enumerate() {
                    full_r[k] = rd[pos];
                    full_c[k] = cd[pos];
                }
                for (pos, &t) in traced.iter().enumerate() {
                    full_r[t] = td[pos];
                    full_c[t] = td[pos];
                }
                acc = acc.add(rho.get(
                    compose_index(&full_r, dims),
                    compose_index(&full_c, dims),
                ));
            }
            out.set(rk, rc, acc);
        }
    }
    out
}

/// Rank-1 projector |psi><psi| for a complex vector (not normalized here).
pub fn rank1_projector(psi: &[Cx]) -> Mat {
    let n = psi.len();
    let mut m = Mat::zeros(n, n);
    for i in 0..n {
        for j in 0..n {
            m.set(i, j, psi[i].mul(psi[j].conj()));
        }
    }
    m
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn jacobi_on_known_symmetric() {
        let a = vec![vec![2.0, 0.0], vec![0.0, 1.0]];
        let e = jacobi_sym_eigenvalues(a, 30);
        assert!((e[0] - 1.0).abs() < 1e-10);
        assert!((e[1] - 2.0).abs() < 1e-10);
    }

    #[test]
    fn hermitian_eigenvalues_pauli_z() {
        let z = Mat::diag(&[1.0, -1.0]);
        let e = hermitian_eigenvalues(&z);
        assert!((e[0] + 1.0).abs() < 1e-10);
        assert!((e[1] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn hermitian_eigenvalues_complex_state() {
        let psi = [Cx::new(0.5f64.sqrt(), 0.0), Cx::new(0.0, 0.5f64.sqrt())];
        let rho = rank1_projector(&psi);
        let e = hermitian_eigenvalues(&rho);
        assert!(e[0].abs() < 1e-10);
        assert!((e[1] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn trace_norm_of_difference() {
        let a = Mat::diag(&[1.0, 0.0]);
        let b = Mat::diag(&[0.0, 1.0]);
        assert!((trace_norm(&a.sub(&b)) - 2.0).abs() < 1e-10);
    }

    #[test]
    fn kron_and_partial_trace_exact_dyadic() {
        // rho = |psi><psi| with psi = (|00> + |01> + |10> - |11>)/2, all dyadic.
        let psi = [
            Cx::real(0.5),
            Cx::real(0.5),
            Cx::real(0.5),
            Cx::real(-0.5),
        ];
        let rho = rank1_projector(&psi);
        assert_eq!(rho.trace().re, 1.0);
        // trace out subsystem 1 keeping 0 => expected diag(0.5, 0.5)
        let r = partial_trace(&rho, &[2, 2], &[0]);
        assert_eq!(r.get(0, 0).re, 0.5);
        assert_eq!(r.get(1, 1).re, 0.5);
        assert_eq!(r.get(0, 1).re, 0.0);
        assert_eq!(r.get(1, 0).re, 0.0);
    }

    #[test]
    fn inverse_roundtrip() {
        let a = Mat::from_real(2, 2, &[2.0, 1.0, 1.0, 3.0]);
        let inv = mat_inverse(&a).unwrap();
        let prod = a.matmul(&inv);
        for i in 0..2 {
            for j in 0..2 {
                let want = if i == j { 1.0 } else { 0.0 };
                assert!((prod.get_re(i, j) - want).abs() < 1e-10);
                assert!(prod.get(i, j).im.abs() < 1e-10);
            }
        }
    }

    #[test]
    fn db_sqrt_of_identity() {
        let a = Mat::identity(3);
        let s = db_sqrt_psd(&a);
        let prod = s.matmul(&s);
        for i in 0..3 {
            assert!((prod.get_re(i, i) - 1.0).abs() < 1e-8);
        }
    }
}
