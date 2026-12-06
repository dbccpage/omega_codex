//! Shared 100% zero-float exact complex linear-algebra, Plücker quadric, and cubic
//! physical-trace kernel engine used by both `pairs.rs` (Feature F08) and `circles.rs`
//! (Feature F09 / Target B2).
//!
//! Architecture:
//! - **Proposal layer**: pure-integer `i128` (with `BigInt` overflow fallback) at binary
//!   scale `B = 2^52`: doubly-reorthogonalized modified Gram-Schmidt (MGS2) QR for kernels,
//!   right inverses, row selection, and quadratic left inverses; Sparse `K`-Gram + Tikhonov
//!   Cholesky (`lambda = 2^-32`) with 1-step exact iterative refinement for cubic multipliers.
//! - **Certification layer**: 100% independent exact `BigInt` / `BigRational` / `i128`
//!   verification (both Noah's `S = 10^14` floor-division conventions and single-rounding
//!   exact `BigInt` bounds for Target B2 closed intervals). Zero floating-point types anywhere.
//!
//! AuthorityEffect: None.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::archive_io::{ceil_sqrt_bigint, div_floor_bigint, isqrt_u128, rounddiv_bigint};

/// Canonical fixed-point scale `S = 10^14`.
pub(crate) const S_SCALE: i128 = 100_000_000_000_000;

/// Binary fixed-point shift for zero-float proposal linear algebra (`B = 2^52`).
const B_SHIFT: u32 = 52;
const B_SCALE: i128 = 1i128 << B_SHIFT;
const B_HALF: i128 = 1i128 << (B_SHIFT - 1);
/// Tikhonov regularization `lambda = 2^-32 * B = 2^20`.
const TIKHONOV_LAMBDA_B: i128 = 1i128 << 20;

/// Dense complex Gaussian-integer matrix stored row-major at explicit scale `S = 10^14`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CMatrixS {
    pub rows: usize,
    pub cols: usize,
    pub re: Vec<i128>,
    pub im: Vec<i128>,
}

impl CMatrixS {
    pub fn zeros(rows: usize, cols: usize) -> Self {
        Self {
            rows,
            cols,
            re: vec![0; rows * cols],
            im: vec![0; rows * cols],
        }
    }

    #[inline]
    pub fn get(&self, r: usize, c: usize) -> (i128, i128) {
        let idx = r * self.cols + c;
        (self.re[idx], self.im[idx])
    }

    #[inline]
    pub fn set(&mut self, r: usize, c: usize, re: i128, im: i128) {
        let idx = r * self.cols + c;
        self.re[idx] = re;
        self.im[idx] = im;
    }

    pub fn select_rows(&self, indices: &[usize]) -> Result<Self, String> {
        let mut out = Self::zeros(indices.len(), self.cols);
        for (dst_r, &src_r) in indices.iter().enumerate() {
            if src_r >= self.rows {
                return Err(format!(
                    "row index {src_r} out of bounds for {} rows",
                    self.rows
                ));
            }
            for c in 0..self.cols {
                let (re, im) = self.get(src_r, c);
                out.set(dst_r, c, re, im);
            }
        }
        Ok(out)
    }

    pub fn adj(&self) -> Result<Self, String> {
        let mut out = Self::zeros(self.cols, self.rows);
        for r in 0..self.rows {
            for c in 0..self.cols {
                let (re, im) = self.get(r, c);
                let neg_im = im
                    .checked_neg()
                    .ok_or_else(|| "Overflow: i128 overflow in CMatrixS::adj".to_string())?;
                out.set(c, r, re, neg_im);
            }
        }
        Ok(out)
    }
}

// ---------------------------------------------------------------------------
// Canonical combinatorial index tables (pairs28, quadrics70, mon2, mon3)
// ---------------------------------------------------------------------------

/// Lexicographic pairs `(i, j)` with `0 <= i < j < 8` (28 entries).
pub(crate) fn pairs28() -> [(usize, usize); 28] {
    let mut out = [(0usize, 0usize); 28];
    let mut idx = 0usize;
    for i in 0..8 {
        for j in (i + 1)..8 {
            out[idx] = (i, j);
            idx += 1;
        }
    }
    out
}

/// Lookup index of `(i, j)` (`i < j < 8`) inside `pairs28()`.
fn pair28_index(i: usize, j: usize) -> usize {
    debug_assert!(i < j && j < 8);
    i * (15 - i) / 2 + (j - i - 1)
}

/// Lexicographic 4-tuples `(a < b < c < d)` mapped to 6 indices in `pairs28()` (70 entries).
pub(crate) fn pluecker_quadric_indices() -> [[usize; 6]; 70] {
    let mut out = [[0usize; 6]; 70];
    let mut idx = 0usize;
    for a in 0..8 {
        for b in (a + 1)..8 {
            for c in (b + 1)..8 {
                for d in (c + 1)..8 {
                    out[idx] = [
                        pair28_index(a, b),
                        pair28_index(c, d),
                        pair28_index(a, c),
                        pair28_index(b, d),
                        pair28_index(a, d),
                        pair28_index(b, c),
                    ];
                    idx += 1;
                }
            }
        }
    }
    out
}

/// Lexicographic quadratic monomials `(i <= j)` for `0 <= i <= j < k`.
pub(crate) fn mon2_list(k: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::with_capacity(k * (k + 1) / 2);
    for i in 0..k {
        for j in i..k {
            out.push((i, j));
        }
    }
    out
}

/// Index of `(i <= j)` in `mon2_list(k)`.
#[inline]
pub(crate) fn mon2_index(k: usize, i: usize, j: usize) -> usize {
    let (a, b) = if i <= j { (i, j) } else { (j, i) };
    a * k - a * (a.saturating_sub(1)) / 2 + (b - a)
}

/// Lexicographic cubic monomials `(i <= j <= l)` for `0 <= i <= j <= l < k`.
pub(crate) fn mon3_list(k: usize) -> Vec<[usize; 3]> {
    let mut out = Vec::with_capacity(k * (k + 1) * (k + 2) / 6);
    for i in 0..k {
        for j in i..k {
            for l in j..k {
                out.push([i, j, l]);
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Exact S = 10^14 certifier primitives (matching verify_pluecker.py & verify_trace_cubic.py)
// ---------------------------------------------------------------------------

/// Outward product `ceil(x * y / S)` for `x, y >= 0` (exact `BigInt` overflow-safe).
pub(crate) fn up_s(x: i128, y: i128) -> Result<i128, String> {
    if x < 0 || y < 0 {
        return Err(format!(
            "up_s requires non-negative operands, got ({x}, {y})"
        ));
    }
    if let Some(prod) = x.checked_mul(y) {
        if let Some(num) = prod.checked_add(S_SCALE - 1) {
            return Ok(num / S_SCALE);
        }
    }
    let s = BigInt::from(S_SCALE);
    let q = (BigInt::from(x) * BigInt::from(y) + (&s - BigInt::one())) / s;
    q.to_i128()
        .ok_or_else(|| "Overflow: i128 overflow in up_s output".to_string())
}

/// Outward quotient `ceil(x * S / y)` for `x >= 0, y > 0` (exact `BigInt` overflow-safe).
pub(crate) fn div_up_s(x: i128, y: i128) -> Result<i128, String> {
    if x < 0 || y <= 0 {
        return Err(format!(
            "div_up_s requires x >= 0 and y > 0, got ({x}, {y})"
        ));
    }
    if let Some(prod) = x.checked_mul(S_SCALE) {
        if let Some(num) = prod.checked_add(y - 1) {
            return Ok(num / y);
        }
    }
    let y_bi = BigInt::from(y);
    let q = (BigInt::from(x) * BigInt::from(S_SCALE) + (&y_bi - BigInt::one())) / y_bi;
    q.to_i128()
        .ok_or_else(|| "Overflow: i128 overflow in div_up_s output".to_string())
}

/// Exact floor-divided scale-`S` complex matrix product `floor((A * B) / S)`.
pub(crate) fn mul_s(a: &CMatrixS, b: &CMatrixS) -> Result<CMatrixS, String> {
    if a.cols != b.rows {
        return Err(format!(
            "mul_s shape mismatch: ({}x{}) * ({}x{})",
            a.rows, a.cols, b.rows, b.cols
        ));
    }
    let mut out = CMatrixS::zeros(a.rows, b.cols);
    let s_bi = BigInt::from(S_SCALE);
    for i in 0..a.rows {
        for j in 0..b.cols {
            let mut acc_re: Option<i128> = Some(0);
            let mut acc_im: Option<i128> = Some(0);
            for t in 0..a.cols {
                let (xr, xi) = a.get(i, t);
                let (yr, yi) = b.get(t, j);
                if let (Some(ar), Some(ai)) = (acc_re, acc_im) {
                    let dr = xr
                        .checked_mul(yr)
                        .and_then(|p1| xi.checked_mul(yi).and_then(|p2| p1.checked_sub(p2)));
                    let di = xr
                        .checked_mul(yi)
                        .and_then(|p1| xi.checked_mul(yr).and_then(|p2| p1.checked_add(p2)));
                    acc_re = dr.and_then(|v| ar.checked_add(v));
                    acc_im = di.and_then(|v| ai.checked_add(v));
                }
            }
            let (re_val, im_val) = match (acc_re, acc_im) {
                (Some(ar), Some(ai)) => (ar.div_euclid(S_SCALE), ai.div_euclid(S_SCALE)),
                _ => {
                    let mut br = BigInt::zero();
                    let mut bi = BigInt::zero();
                    for t in 0..a.cols {
                        let (xr, xi) = a.get(i, t);
                        let (yr, yi) = b.get(t, j);
                        br += BigInt::from(xr) * BigInt::from(yr)
                            - BigInt::from(xi) * BigInt::from(yi);
                        bi += BigInt::from(xr) * BigInt::from(yi)
                            + BigInt::from(xi) * BigInt::from(yr);
                    }
                    let qr = div_floor_bigint(&br, &s_bi)
                        .to_i128()
                        .ok_or("Overflow: i128 overflow in mul_s re")?;
                    let qi = div_floor_bigint(&bi, &s_bi)
                        .to_i128()
                        .ok_or("Overflow: i128 overflow in mul_s im")?;
                    (qr, qi)
                }
            };
            out.set(i, j, re_val, im_val);
        }
    }
    Ok(out)
}

/// Strict outward Frobenius norm in `1/S` units: `floor(sqrt(sum |X_ij|^2)) + 1`.
pub(crate) fn nf_s(x: &CMatrixS) -> Result<i128, String> {
    let mut sum_u128: Option<u128> = Some(0);
    for idx in 0..x.re.len() {
        if let Some(acc) = sum_u128 {
            let r = x.re[idx].unsigned_abs();
            let im = x.im[idx].unsigned_abs();
            sum_u128 = r
                .checked_mul(r)
                .and_then(|r2| im.checked_mul(im).and_then(|i2| r2.checked_add(i2)))
                .and_then(|t| acc.checked_add(t));
        }
    }
    let root = match sum_u128 {
        Some(s) => i128::try_from(isqrt_u128(s)).map_err(|_| "Overflow: i128 overflow in nf_s")?,
        None => {
            let mut sum_bi = BigInt::zero();
            for idx in 0..x.re.len() {
                let r = BigInt::from(x.re[idx]);
                let im = BigInt::from(x.im[idx]);
                sum_bi += &r * &r + &im * &im;
            }
            sum_bi
                .sqrt()
                .to_i128()
                .ok_or("Overflow: i128 overflow in nf_s BigInt")?
        }
    };
    root.checked_add(1)
        .ok_or_else(|| "Overflow: i128 overflow in nf_s + 1".to_string())
}

/// Exact outward residual `nf(mul_s(a, b) - identity*S) + 2*max(rows, cols)`.
pub(crate) fn residual_s(a: &CMatrixS, b: &CMatrixS, identity: bool) -> Result<i128, String> {
    let mut prod = mul_s(a, b)?;
    if identity {
        if prod.rows != prod.cols {
            return Err("residual_s(identity=true) requires square product".to_string());
        }
        for i in 0..prod.rows {
            let (re, im) = prod.get(i, i);
            let diag_re = re.checked_sub(S_SCALE).ok_or_else(|| {
                "Overflow: i128 underflow in residual_s diagonal subtraction".to_string()
            })?;
            prod.set(i, i, diag_re, im);
        }
    }
    let f = nf_s(&prod)?;
    let pad = (prod.rows.max(prod.cols) as i128)
        .checked_mul(2)
        .ok_or_else(|| "Overflow: i128 overflow in residual_s padding".to_string())?;
    f.checked_add(pad)
        .ok_or_else(|| "Overflow: i128 overflow in residual_s".to_string())
}

/// Certified scale-`S` kernel result from `certify_kernel_with_proposals_s`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CertifiedKernelS {
    pub basis: CMatrixS,
    pub error: i128,
    pub norm_upper: i128,
    pub gram_defect: i128,
    pub pinv_norm: i128,
    pub right_inv_defect: i128,
}

/// Independently verify proposed kernel `N` and right inverse `P` against `A` with
/// true perturbation `||A' - A||_2 <= delta / S` (`verify_pluecker.py::exact_kernel`).
pub(crate) fn certify_kernel_with_proposals_s(
    a: &CMatrixS,
    delta: i128,
    n_mat: CMatrixS,
    p_mat: &CMatrixS,
    strict_tenth: bool,
) -> Result<CertifiedKernelS, String> {
    if delta < 0 {
        return Err(format!("InvalidPerturbation: delta={delta} < 0"));
    }
    if a.rows >= a.cols {
        return Err("certify_kernel requires m < n".to_string());
    }
    let m = a.rows;
    let n = a.cols;
    if n_mat.rows != n || n_mat.cols != n - m {
        return Err("kernel proposal shape mismatch".to_string());
    }
    if p_mat.rows != n || p_mat.cols != m {
        return Err("right inverse proposal shape mismatch".to_string());
    }
    let pn = nf_s(p_mat)?;
    let gram = residual_s(&n_mat.adj()?, &n_mat, true)?;
    if gram >= S_SCALE / 100 {
        return Err(format!("KernelGramDefectTooLarge: gram={gram} >= S/100"));
    }
    let nn = S_SCALE
        .checked_add(gram)
        .ok_or_else(|| "Overflow: i128 overflow in certify_kernel nn".to_string())?;
    let v = residual_s(a, p_mat, true)?
        .checked_add(up_s(delta, pn)?)
        .ok_or_else(|| {
            "Overflow: i128 overflow in certify_kernel right inverse defect v".to_string()
        })?;
    if v >= S_SCALE {
        return Err(format!("RightInverseDefectTooLarge: v={v} >= S"));
    }
    let b = residual_s(a, &n_mat, false)?
        .checked_add(up_s(delta, nn)?)
        .ok_or_else(|| "Overflow: i128 overflow in certify_kernel residual b".to_string())?;
    let denom = S_SCALE
        .checked_sub(v)
        .ok_or_else(|| "Overflow: i128 underflow in certify_kernel S - v".to_string())?;
    let e = div_up_s(up_s(pn, b)?, denom)?;
    let limit = if strict_tenth {
        S_SCALE / 10
    } else {
        S_SCALE / 2
    };
    if e >= limit {
        return Err(format!("KernelErrorTooLarge: e={e} >= limit={limit}"));
    }
    Ok(CertifiedKernelS {
        basis: n_mat,
        error: e,
        norm_upper: nn,
        gram_defect: gram,
        pinv_norm: pn,
        right_inv_defect: v,
    })
}

/// Exact `48x12` measurement bra matrix `M` at scale `S = 10^14` (`verify_pluecker.py`).
pub(crate) fn exact_measurements_s() -> CMatrixS {
    let s_u = S_SCALE as u128;
    let s3: i128 = (isqrt_u128(3 * s_u * s_u) / 2) as i128;
    let half_s: i128 = S_SCALE / 2;
    let powers = [(S_SCALE, 0), (-half_s, s3), (-half_s, -s3)];

    let mut m = CMatrixS::zeros(48, 12);
    let place = |mat: &mut CMatrixS, l: usize, k: usize, a: (i128, i128), b: (i128, i128)| {
        let (u, v) = a;
        let (r, s) = b;
        mat.set(2 * l, k, u, -v);
        mat.set(2 * l, k + 6, r, s);
        mat.set(2 * l + 1, k, -r, s);
        mat.set(2 * l + 1, k + 6, u, v);
    };

    for k in 0..6 {
        place(&mut m, k, k, (S_SCALE, 0), (0, 0));
    }
    for t in 0..3 {
        for c in 0..3 {
            for si in 0..2 {
                let sg: i128 = 1 - 2 * (si as i128);
                let l = 6 + 6 * t + 2 * c + si;
                for r in 0..3 {
                    let (a, b) = powers[(t * r * r + c * r) % 3];
                    place(&mut m, l, 2 * r, (a, b), (0, 0));
                    let v = (sg * a, sg * b);
                    match t {
                        0 => place(&mut m, l, 2 * r + 1, v, (0, 0)),
                        1 => place(&mut m, l, 2 * r + 1, (-v.1, v.0), (0, 0)),
                        2 => place(&mut m, l, 2 * r + 1, (0, 0), v),
                        _ => unreachable!(),
                    }
                }
            }
        }
    }
    m
}

/// Build the `20x28` unbiasedness constraint matrix `H` using Noah's floor-division convention.
pub(crate) fn form_unbiasedness_h_s(w: &CMatrixS, meas: &CMatrixS) -> Result<CMatrixS, String> {
    if meas.rows != 48 || meas.cols != 12 || w.rows != 12 || w.cols != 8 {
        return Err(format!(
            "form_unbiasedness_h_s shape mismatch: meas=({}x{}), w=({}x{})",
            meas.rows, meas.cols, w.rows, w.cols
        ));
    }
    let c_mat = mul_s(meas, w)?; // 48 x 8
    let p28 = pairs28();
    let mut r_re = vec![[0i128; 28]; 24];
    let mut r_im = vec![[0i128; 28]; 24];
    let cmul_checked = |a: (i128, i128), b: (i128, i128)| -> Result<(i128, i128), String> {
        let re =
            a.0.checked_mul(b.0)
                .and_then(|p1| a.1.checked_mul(b.1).and_then(|p2| p1.checked_sub(p2)))
                .ok_or("i128 overflow in form_unbiasedness_h_s re")?;
        let im =
            a.0.checked_mul(b.1)
                .and_then(|p1| a.1.checked_mul(b.0).and_then(|p2| p1.checked_add(p2)))
                .ok_or("i128 overflow in form_unbiasedness_h_s im")?;
        Ok((re, im))
    };
    for l in 0..24 {
        for (p_idx, &(i, j)) in p28.iter().enumerate() {
            let p1 = cmul_checked(c_mat.get(2 * l, i), c_mat.get(2 * l + 1, j))?;
            let p2 = cmul_checked(c_mat.get(2 * l, j), c_mat.get(2 * l + 1, i))?;
            let dr =
                p1.0.checked_sub(p2.0)
                    .ok_or("i128 overflow in form_unbiasedness_h_s dr")?;
            let di =
                p1.1.checked_sub(p2.1)
                    .ok_or("i128 overflow in form_unbiasedness_h_s di")?;
            r_re[l][p_idx] = dr.div_euclid(S_SCALE);
            r_im[l][p_idx] = di.div_euclid(S_SCALE);
        }
    }
    let mut tr_re = [0i128; 28];
    let mut tr_im = [0i128; 28];
    for l in 0..6 {
        for p in 0..28 {
            tr_re[p] = tr_re[p]
                .checked_add(r_re[l][p])
                .ok_or("i128 overflow in trace sum")?;
            tr_im[p] = tr_im[p]
                .checked_add(r_im[l][p])
                .ok_or("i128 overflow in trace sum")?;
        }
    }
    let mut h = CMatrixS::zeros(20, 28);
    for basis in 0..4 {
        for col in 0..5 {
            let src_l = 6 * basis + col;
            let dst_r = 5 * basis + col;
            for p in 0..28 {
                let (re, im) = if basis == 0 {
                    (
                        r_re[src_l][p]
                            .checked_mul(6)
                            .and_then(|v| v.checked_sub(tr_re[p]))
                            .ok_or("i128 overflow in H basis 0")?,
                        r_im[src_l][p]
                            .checked_mul(6)
                            .and_then(|v| v.checked_sub(tr_im[p]))
                            .ok_or("i128 overflow in H basis 0")?,
                    )
                } else {
                    (
                        r_re[src_l][p]
                            .checked_sub(tr_re[p])
                            .ok_or("i128 overflow in H basis >0")?,
                        r_im[src_l][p]
                            .checked_sub(tr_im[p])
                            .ok_or("i128 overflow in H basis >0")?,
                    )
                };
                h.set(dst_r, p, re, im);
            }
        }
    }
    Ok(h)
}

/// Conservative Noah `d_H` perturbation bound (`45 * up(ew, 2*nw + ew) + 200_000`).
pub(crate) fn dh_bound_noah_s(ew: i128, nw: i128) -> Result<i128, String> {
    if ew < 0 || nw < 0 {
        return Err(format!(
            "InvalidPerturbation: dh_bound_noah_s requires non-negative ew and nw, got ({ew}, {nw})"
        ));
    }
    let two_nw_plus_ew = nw
        .checked_mul(2)
        .and_then(|v| v.checked_add(ew))
        .ok_or_else(|| "Overflow: i128 overflow in dh_bound_noah_s (2*nw + ew)".to_string())?;
    let prod = up_s(ew, two_nw_plus_ew)?;
    prod.checked_mul(45)
        .and_then(|v| v.checked_add(200_000))
        .ok_or_else(|| "Overflow: i128 overflow in dh_bound_noah_s".to_string())
}

/// Build the `70 x m2` raw symmetrized Plücker quadric matrix `Q_raw` (floor-division).
pub(crate) fn build_pluecker_q_raw_s(v: &CMatrixS) -> Result<CMatrixS, String> {
    if v.rows != 28 {
        return Err(format!(
            "build_pluecker_q_raw_s expects 28 rows, got {}",
            v.rows
        ));
    }
    let k = v.cols;
    let m2 = mon2_list(k);
    let q_idx = pluecker_quadric_indices();
    let mut q = CMatrixS::zeros(70, m2.len());

    let cmul = |a: (i128, i128), b: (i128, i128)| -> Result<(i128, i128), String> {
        let re =
            a.0.checked_mul(b.0)
                .and_then(|p1| a.1.checked_mul(b.1).and_then(|p2| p1.checked_sub(p2)))
                .ok_or("i128 overflow in Q cmul re")?;
        let im =
            a.0.checked_mul(b.1)
                .and_then(|p1| a.1.checked_mul(b.0).and_then(|p2| p1.checked_add(p2)))
                .ok_or("i128 overflow in Q cmul im")?;
        Ok((re, im))
    };
    for (r, &[p0, p1, p2, p3, p4, p5]) in q_idx.iter().enumerate() {
        for (col_idx, &(i, j)) in m2.iter().enumerate() {
            let g_ij = {
                let a = cmul(v.get(p0, i), v.get(p1, j))?;
                let b = cmul(v.get(p2, i), v.get(p3, j))?;
                let c = cmul(v.get(p4, i), v.get(p5, j))?;
                (
                    a.0.checked_sub(b.0)
                        .and_then(|x| x.checked_add(c.0))
                        .ok_or("i128 overflow in g_ij re")?,
                    a.1.checked_sub(b.1)
                        .and_then(|x| x.checked_add(c.1))
                        .ok_or("i128 overflow in g_ij im")?,
                )
            };
            let g_ji = if i == j {
                g_ij
            } else {
                let a = cmul(v.get(p0, j), v.get(p1, i))?;
                let b = cmul(v.get(p2, j), v.get(p3, i))?;
                let c = cmul(v.get(p4, j), v.get(p5, i))?;
                (
                    a.0.checked_sub(b.0)
                        .and_then(|x| x.checked_add(c.0))
                        .ok_or("i128 overflow in g_ji re")?,
                    a.1.checked_sub(b.1)
                        .and_then(|x| x.checked_add(c.1))
                        .ok_or("i128 overflow in g_ji im")?,
                )
            };
            let sr = g_ij
                .0
                .checked_add(g_ji.0)
                .ok_or("i128 overflow in Q sum re")?;
            let si = g_ij
                .1
                .checked_add(g_ji.1)
                .ok_or("i128 overflow in Q sum im")?;
            q.set(r, col_idx, sr.div_euclid(S_SCALE), si.div_euclid(S_SCALE));
        }
    }
    Ok(q)
}

/// Scale off-diagonal columns of `Q_raw` by `2` to get unweighted monomial coefficients `2 P_r(z)`.
pub(crate) fn scale_q_raw_to_cubic_s(q_raw: &CMatrixS, k: usize) -> Result<CMatrixS, String> {
    let m2 = mon2_list(k);
    if q_raw.cols != m2.len() {
        return Err(format!(
            "scale_q_raw_to_cubic_s column mismatch: got {}, expected {}",
            q_raw.cols,
            m2.len()
        ));
    }
    let mut q = q_raw.clone();
    for (col_idx, &(i, j)) in m2.iter().enumerate() {
        if i != j {
            for r in 0..q.rows {
                let (re, im) = q.get(r, col_idx);
                let re2 = re.checked_mul(2).ok_or_else(|| {
                    "Overflow: i128 overflow in scale_q_raw_to_cubic_s re".to_string()
                })?;
                let im2 = im.checked_mul(2).ok_or_else(|| {
                    "Overflow: i128 overflow in scale_q_raw_to_cubic_s im".to_string()
                })?;
                q.set(r, col_idx, re2, im2);
            }
        }
    }
    Ok(q)
}

pub(crate) fn dq_quad_bound_s(ev: i128, nv: i128, m2: usize) -> Result<i128, String> {
    if ev < 0 || nv < 0 {
        return Err(format!(
            "InvalidPerturbation: dq_quad_bound_s requires non-negative ev and nv, got ({ev}, {nv})"
        ));
    }
    let two_nv_plus_ev = nv
        .checked_mul(2)
        .and_then(|v| v.checked_add(ev))
        .ok_or_else(|| "Overflow: i128 overflow in dq_quad_bound_s (2*nv + ev)".to_string())?;
    let t = up_s(ev, two_nv_plus_ev)?;
    let pad = (70usize.max(m2) as i128)
        .checked_mul(2)
        .ok_or_else(|| "Overflow: i128 overflow in dq_quad_bound_s pad".to_string())?;
    t.checked_mul(3)
        .and_then(|v| v.checked_add(pad))
        .ok_or_else(|| "Overflow: i128 overflow in dq_quad_bound_s".to_string())
}

pub(crate) fn dq_cubic_bound_noah_s(ev: i128, nv: i128, m2: usize) -> Result<i128, String> {
    dq_quad_bound_s(ev, nv, m2)?
        .checked_mul(2)
        .ok_or_else(|| "Overflow: i128 overflow in dq_cubic_bound_noah_s".to_string())
}

/// Physical-trace covector `T` (`1 x k`, scale `S`) matching `verify_trace_cubic.py`.
pub(crate) fn trace_covector_s(w: &CMatrixS, v: &CMatrixS) -> Result<CMatrixS, String> {
    if w.rows != 12 || w.cols != 8 || v.rows != 28 {
        return Err(format!(
            "trace_covector_s shape mismatch: w=({}x{}), v=({}x{})",
            w.rows, w.cols, v.rows, v.cols
        ));
    }
    let p28 = pairs28();
    let mut t28 = CMatrixS::zeros(1, 28);
    let cmul = |a: (i128, i128), b: (i128, i128)| -> Result<(i128, i128), String> {
        let re =
            a.0.checked_mul(b.0)
                .and_then(|p1| a.1.checked_mul(b.1).and_then(|p2| p1.checked_sub(p2)))
                .ok_or("i128 overflow in trace_covector_s re")?;
        let im =
            a.0.checked_mul(b.1)
                .and_then(|p1| a.1.checked_mul(b.0).and_then(|p2| p1.checked_add(p2)))
                .ok_or("i128 overflow in trace_covector_s im")?;
        Ok((re, im))
    };
    for (p_idx, &(i, j)) in p28.iter().enumerate() {
        let mut sr = 0i128;
        let mut si = 0i128;
        for r in 0..6 {
            let p1 = cmul(w.get(r, i), w.get(6 + r, j))?;
            let p2 = cmul(w.get(r, j), w.get(6 + r, i))?;
            sr = sr
                .checked_add(p1.0.checked_sub(p2.0).ok_or("i128 overflow in t28 dr")?)
                .ok_or("i128 overflow in t28 sr")?;
            si = si
                .checked_add(p1.1.checked_sub(p2.1).ok_or("i128 overflow in t28 di")?)
                .ok_or("i128 overflow in t28 si")?;
        }
        t28.set(0, p_idx, sr.div_euclid(S_SCALE), si.div_euclid(S_SCALE));
    }
    mul_s(&t28, v)
}

pub(crate) fn dt_bound_noah_s(ew: i128, nw: i128, ev: i128, nv: i128) -> Result<i128, String> {
    if ew < 0 || nw < 0 || ev < 0 || nv < 0 {
        return Err(format!(
            "InvalidPerturbation: dt_bound_noah_s requires non-negative perturbations and norms, got ({ew}, {nw}, {ev}, {nv})"
        ));
    }
    let two_nw_plus_ew = nw
        .checked_mul(2)
        .and_then(|v| v.checked_add(ew))
        .ok_or_else(|| "Overflow: i128 overflow in dt_bound_noah_s (2*nw + ew)".to_string())?;
    let nv_plus_ev = nv
        .checked_add(ev)
        .ok_or_else(|| "Overflow: i128 overflow in dt_bound_noah_s (nv + ev)".to_string())?;
    let t1 = up_s(up_s(ew, two_nw_plus_ew)?, nv_plus_ev)?;
    let t2 = up_s(up_s(nw, nw)?, ev)?;
    t1.checked_add(t2)
        .and_then(|s| s.checked_mul(3))
        .and_then(|v| v.checked_add(100))
        .ok_or_else(|| "Overflow: i128 overflow in dt_bound_noah_s".to_string())
}

/// Exact `S^3`-scaled Euclidean norm squared `n2` (exact `BigInt`) of the cubic polynomial
/// residual `(Tz)^3 - sum_{h, r} L[h, r] z_h (Q_cub m_2(z))_r`.
pub(crate) fn residual_cube_norm_sq_s3(
    t_cov: &CMatrixS,
    l_mat: &CMatrixS,
    q_cub: &CMatrixS,
    k: usize,
) -> Result<BigInt, String> {
    let expected_m2 = k
        .checked_mul(k.saturating_add(1))
        .map(|v| v / 2)
        .ok_or_else(|| "Overflow: k too large in residual_cube_norm_sq_s3".to_string())?;
    if t_cov.rows != 1
        || t_cov.cols != k
        || l_mat.rows != k
        || l_mat.cols != q_cub.rows
        || q_cub.cols != expected_m2
    {
        return Err("residual_cube shape mismatch".to_string());
    }
    let m2_len = q_cub.cols;
    // Exact unscaled product C_LQ = L * Q_cub at exact scale S^2 (checked i128 with BigInt fallback).
    let mut c_re: Vec<BigInt> = vec![BigInt::zero(); k * m2_len];
    let mut c_im: Vec<BigInt> = vec![BigInt::zero(); k * m2_len];
    for h in 0..k {
        for col in 0..m2_len {
            let mut ar_opt: Option<i128> = Some(0);
            let mut ai_opt: Option<i128> = Some(0);
            for r in 0..q_cub.rows {
                if let (Some(ar), Some(ai)) = (ar_opt, ai_opt) {
                    let (lr, li) = l_mat.get(h, r);
                    let (qr, qi) = q_cub.get(r, col);
                    let dr = lr
                        .checked_mul(qr)
                        .and_then(|p1| li.checked_mul(qi).and_then(|p2| p1.checked_sub(p2)));
                    let di = lr
                        .checked_mul(qi)
                        .and_then(|p1| li.checked_mul(qr).and_then(|p2| p1.checked_add(p2)));
                    ar_opt = dr.and_then(|v| ar.checked_add(v));
                    ai_opt = di.and_then(|v| ai.checked_add(v));
                }
            }
            match (ar_opt, ai_opt) {
                (Some(ar), Some(ai)) => {
                    c_re[h * m2_len + col] = BigInt::from(ar);
                    c_im[h * m2_len + col] = BigInt::from(ai);
                }
                _ => {
                    let mut ar = BigInt::zero();
                    let mut ai = BigInt::zero();
                    for r in 0..q_cub.rows {
                        let (lr, li) = l_mat.get(h, r);
                        let (qr, qi) = q_cub.get(r, col);
                        let lr_b = BigInt::from(lr);
                        let li_b = BigInt::from(li);
                        let qr_b = BigInt::from(qr);
                        let qi_b = BigInt::from(qi);
                        ar += &lr_b * &qr_b - &li_b * &qi_b;
                        ai += &lr_b * &qi_b + &li_b * &qr_b;
                    }
                    c_re[h * m2_len + col] = ar;
                    c_im[h * m2_len + col] = ai;
                }
            }
        }
    }

    let s_bi = BigInt::from(S_SCALE);
    let t_re: Vec<BigInt> = (0..k).map(|i| BigInt::from(t_cov.get(0, i).0)).collect();
    let t_im: Vec<BigInt> = (0..k).map(|i| BigInt::from(t_cov.get(0, i).1)).collect();

    let mut n2 = BigInt::zero();
    for [i, j, l] in mon3_list(k) {
        // T[i] * T[j] * T[l]
        let r1 = &t_re[i] * &t_re[j] - &t_im[i] * &t_im[j];
        let i1 = &t_re[i] * &t_im[j] + &t_im[i] * &t_re[j];
        let mut vr = &r1 * &t_re[l] - &i1 * &t_im[l];
        let mut vi = &r1 * &t_im[l] + &i1 * &t_re[l];
        let multi: i64 = if i == j && j == l {
            1
        } else if i == j || j == l {
            3
        } else {
            6
        };
        vr *= multi;
        vi *= multi;

        // Distinct indices in {i, j, l} (already sorted i <= j <= l).
        let distinct: Vec<(usize, usize, usize)> = if i == j && j == l {
            vec![(i, j, l)]
        } else if i == j {
            vec![(i, j, l), (l, i, j)]
        } else if j == l {
            vec![(i, j, l), (j, i, l)]
        } else {
            vec![(i, j, l), (j, i, l), (l, i, j)]
        };
        for (t_idx, r0, r1) in distinct {
            let col = mon2_index(k, r0, r1);
            vr -= &s_bi * &c_re[t_idx * m2_len + col];
            vi -= &s_bi * &c_im[t_idx * m2_len + col];
        }
        n2 += &vr * &vr + &vi * &vi;
    }
    Ok(n2)
}

/// Outward Euclidean cubic residual in `1/S` units matching `verify_trace_cubic.py::residual_cube`.
pub(crate) fn residual_cube_s(
    t_cov: &CMatrixS,
    l_mat: &CMatrixS,
    q_cub: &CMatrixS,
    k: usize,
) -> Result<i128, String> {
    let n2 = residual_cube_norm_sq_s3(t_cov, l_mat, q_cub, k)?;
    let s2 = BigInt::from(S_SCALE) * BigInt::from(S_SCALE);
    let rem = (n2.sqrt() + BigInt::one() + &s2 - BigInt::one()) / s2;
    rem.to_i128()
        .ok_or_else(|| "Overflow: i128 overflow in residual_cube_s".to_string())
}

/// Certify quadratic full column rank `||I - L Q'||_2 < 1` (`lhs < S`).
pub(crate) fn certify_quadratic_with_l_s(
    q_raw: &CMatrixS,
    l_mat: &CMatrixS,
    dq: i128,
) -> Result<i128, String> {
    if dq < 0 {
        return Err(format!("InvalidPerturbation: dq={dq} < 0"));
    }
    let res = residual_s(l_mat, q_raw, true)?;
    let pert = up_s(nf_s(l_mat)?, dq)?;
    let lhs = res
        .checked_add(pert)
        .ok_or_else(|| "Overflow: i128 overflow in certify_quadratic_with_l_s lhs".to_string())?;
    if lhs >= S_SCALE {
        return Err(format!("QuadraticResidualTooLarge: lhs={lhs} >= S"));
    }
    Ok(lhs)
}

/// Certified cubic physical-trace output at scale `S = 10^14`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CertifiedCubicS {
    pub multiplier_norm: i128,
    pub residual: i128,
    pub cube_upper_scaled: i128,
}

/// Certify cubic physical-trace exclusion `2 * dt < S / 2` and
/// `8 * (rem + up(nf(L), dq_cub)) < S * threshold_num / threshold_den` (strict!).
pub(crate) fn certify_cubic_with_l_s(
    t_cov: &CMatrixS,
    q_cub: &CMatrixS,
    l_mat: &CMatrixS,
    k: usize,
    dt: i128,
    dq_cub: i128,
    threshold_num: i128,
    threshold_den: i128,
) -> Result<CertifiedCubicS, String> {
    if dt < 0 {
        return Err(format!("InvalidPerturbation: dt={dt} < 0"));
    }
    if dq_cub < 0 {
        return Err(format!("InvalidPerturbation: dq_cub={dq_cub} < 0"));
    }
    if threshold_num <= 0 || threshold_den <= 0 {
        return Err(format!(
            "InvalidThreshold: threshold_num={threshold_num}, threshold_den={threshold_den} must both be positive"
        ));
    }
    let two_dt = dt
        .checked_mul(2)
        .ok_or_else(|| "Overflow: i128 overflow in certify_cubic_with_l_s 2*dt".to_string())?;
    if two_dt >= S_SCALE / 2 {
        return Err(format!("TraceErrorNotStrict: 2*dt={two_dt} >= S/2"));
    }
    let norm = nf_s(l_mat)?;
    let rem = residual_cube_s(t_cov, l_mat, q_cub, k)?;
    let pert = up_s(norm, dq_cub)?;
    let inner = rem.checked_add(pert).ok_or_else(|| {
        "Overflow: i128 overflow in certify_cubic_with_l_s rem + pert".to_string()
    })?;
    let bound = inner.checked_mul(8).ok_or_else(|| {
        "Overflow: i128 overflow in certify_cubic_with_l_s 8*(rem + pert)".to_string()
    })?;
    if BigInt::from(bound) * BigInt::from(threshold_den)
        >= BigInt::from(S_SCALE) * BigInt::from(threshold_num)
    {
        return Err(format!(
            "CubicThresholdNotStrict: bound={bound} >= {threshold_num}/{threshold_den} * S"
        ));
    }
    Ok(CertifiedCubicS {
        multiplier_norm: norm,
        residual: rem,
        cube_upper_scaled: bound,
    })
}

// ---------------------------------------------------------------------------
// Exact single-rounding BigInt/BigRational primitives (for Target B2 tight bounds)
// ---------------------------------------------------------------------------

/// Exact rational upper bound on `||X||_F` for a scale-`S` matrix `X`.
pub(crate) fn exact_frob_upper_rat(x: &CMatrixS) -> Result<BigRational, String> {
    let mut sum_sq = BigInt::zero();
    for idx in 0..x.re.len() {
        let r = BigInt::from(x.re[idx]);
        let im = BigInt::from(x.im[idx]);
        sum_sq += &r * &r + &im * &im;
    }
    let root = ceil_sqrt_bigint(&sum_sq)?;
    Ok(BigRational::new(root, BigInt::from(S_SCALE)))
}

/// Exact rational upper bound on `||A B - identity * I||_F` computed at denominator `S^2`
/// with ZERO intermediate truncation.
pub(crate) fn exact_matmul_residual_upper_rat(
    a: &CMatrixS,
    b: &CMatrixS,
    identity: bool,
) -> Result<BigRational, String> {
    if a.cols != b.rows {
        return Err("exact_matmul_residual_upper_rat shape mismatch".to_string());
    }
    if identity && a.rows != b.cols {
        return Err("exact_matmul_residual_upper_rat(identity=true) requires square".to_string());
    }
    let s2 = BigInt::from(S_SCALE) * BigInt::from(S_SCALE);
    let mut sum_sq = BigInt::zero();
    for i in 0..a.rows {
        for j in 0..b.cols {
            let mut ar = BigInt::zero();
            let mut ai = BigInt::zero();
            for t in 0..a.cols {
                let (xr, xi) = a.get(i, t);
                let (yr, yi) = b.get(t, j);
                let xr_b = BigInt::from(xr);
                let xi_b = BigInt::from(xi);
                let yr_b = BigInt::from(yr);
                let yi_b = BigInt::from(yi);
                ar += &xr_b * &yr_b - &xi_b * &yi_b;
                ai += &xr_b * &yi_b + &xi_b * &yr_b;
            }
            if identity && i == j {
                ar -= &s2;
            }
            sum_sq += &ar * &ar + &ai * &ai;
        }
    }
    let root = ceil_sqrt_bigint(&sum_sq)?;
    Ok(BigRational::new(root, s2))
}

/// Exact rational upper bound on `||P_A||_2 <= sqrt(1/6 + ||P_A^* P_A - (1/6) I_4||_F)`.
pub(crate) fn exact_pa_op_norm_upper_rat(pa: &CMatrixS) -> Result<BigRational, String> {
    if pa.cols != 4 {
        return Err(format!("expected 4-column P_A, got {} cols", pa.cols));
    }
    let s_bi = BigInt::from(S_SCALE);
    let s2 = &s_bi * &s_bi;
    let six = BigInt::from(6);
    let mut sum_sq_6s2 = BigInt::zero();
    for i in 0..4 {
        for j in 0..4 {
            let mut ar = BigInt::zero();
            let mut ai = BigInt::zero();
            for t in 0..pa.rows {
                let (xr, xi) = pa.get(t, i);
                let (yr, yi) = pa.get(t, j);
                // conj(x) * y
                let xr_b = BigInt::from(xr);
                let xi_b = BigInt::from(xi);
                let yr_b = BigInt::from(yr);
                let yi_b = BigInt::from(yi);
                ar += &xr_b * &yr_b + &xi_b * &yi_b;
                ai += &xr_b * &yi_b - &xi_b * &yr_b;
            }
            let mut dr = &six * ar;
            let di = &six * ai;
            if i == j {
                dr -= &s2;
            }
            sum_sq_6s2 += &dr * &dr + &di * &di;
        }
    }
    let g_pa_num = ceil_sqrt_bigint(&sum_sq_6s2)?;
    // 1/6 + g_PA <= (S^2 + g_pa_num) / (6 S^2) = 6 * (S^2 + g_pa_num) / (6 S)^2
    let rad_num = &six * (&s2 + &g_pa_num);
    let op_num = ceil_sqrt_bigint(&rad_num)?;
    Ok(BigRational::new(op_num, six * s_bi))
}

/// Form `H_20` in exact `BigInt` at denominator `S^4`, then round ONCE via `rounddiv_bigint`
/// by `S^3` (Frobenius rounding error `<= sqrt(280)/S < 17/S`).
pub(crate) fn form_h_single_round_s(w: &CMatrixS, meas: &CMatrixS) -> Result<CMatrixS, String> {
    if meas.rows != 48 || meas.cols != 12 || w.rows != 12 || w.cols != 8 {
        return Err(format!(
            "form_h_single_round_s shape mismatch: meas=({}x{}), w=({}x{})",
            meas.rows, meas.cols, w.rows, w.cols
        ));
    }
    let s_bi = BigInt::from(S_SCALE);
    let s3 = &s_bi * &s_bi * &s_bi;
    // Exact unscaled C = meas * W at denominator S^2 (48 x 8).
    let mut c_re = vec![BigInt::zero(); 48 * 8];
    let mut c_im = vec![BigInt::zero(); 48 * 8];
    for r in 0..48 {
        for j in 0..8 {
            let mut ar = BigInt::zero();
            let mut ai = BigInt::zero();
            for t in 0..12 {
                let (mr, mi) = meas.get(r, t);
                let (wr, wi) = w.get(t, j);
                if mr != 0 || mi != 0 {
                    let mr_b = BigInt::from(mr);
                    let mi_b = BigInt::from(mi);
                    let wr_b = BigInt::from(wr);
                    let wi_b = BigInt::from(wi);
                    ar += &mr_b * &wr_b - &mi_b * &wi_b;
                    ai += &mr_b * &wi_b + &mi_b * &wr_b;
                }
            }
            c_re[r * 8 + j] = ar;
            c_im[r * 8 + j] = ai;
        }
    }
    let p28 = pairs28();
    let mut r_re = vec![vec![BigInt::zero(); 28]; 24];
    let mut r_im = vec![vec![BigInt::zero(); 28]; 24];
    for l in 0..24 {
        let row0 = (2 * l) * 8;
        let row1 = (2 * l + 1) * 8;
        for (p_idx, &(i, j)) in p28.iter().enumerate() {
            let dr = (&c_re[row0 + i] * &c_re[row1 + j] - &c_im[row0 + i] * &c_im[row1 + j])
                - (&c_re[row0 + j] * &c_re[row1 + i] - &c_im[row0 + j] * &c_im[row1 + i]);
            let di = (&c_re[row0 + i] * &c_im[row1 + j] + &c_im[row0 + i] * &c_re[row1 + j])
                - (&c_re[row0 + j] * &c_im[row1 + i] + &c_im[row0 + j] * &c_re[row1 + i]);
            r_re[l][p_idx] = dr;
            r_im[l][p_idx] = di;
        }
    }
    let mut tr_re = vec![BigInt::zero(); 28];
    let mut tr_im = vec![BigInt::zero(); 28];
    for l in 0..6 {
        for p in 0..28 {
            tr_re[p] += &r_re[l][p];
            tr_im[p] += &r_im[l][p];
        }
    }
    let six = BigInt::from(6);
    let mut h = CMatrixS::zeros(20, 28);
    for basis in 0..4 {
        for col in 0..5 {
            let src_l = 6 * basis + col;
            let dst_r = 5 * basis + col;
            for p in 0..28 {
                let (num_r, num_i) = if basis == 0 {
                    (
                        &six * &r_re[src_l][p] - &tr_re[p],
                        &six * &r_im[src_l][p] - &tr_im[p],
                    )
                } else {
                    (&r_re[src_l][p] - &tr_re[p], &r_im[src_l][p] - &tr_im[p])
                };
                let qr = rounddiv_bigint(&num_r, &s3)
                    .to_i128()
                    .ok_or("i128 overflow in form_h_single_round_s re")?;
                let qi = rounddiv_bigint(&num_i, &s3)
                    .to_i128()
                    .ok_or("i128 overflow in form_h_single_round_s im")?;
                h.set(dst_r, p, qr, qi);
            }
        }
    }
    Ok(h)
}

/// Evaluate `tau(wedge^2 W) V` in exact `BigInt` at denominator `S^3`, rounding ONCE
/// via `rounddiv_bigint` by `S^2` (error `<= sqrt(k/2)/S < 3/S` for `k = 12`).
pub(crate) fn trace_covector_single_round_s(
    w: &CMatrixS,
    v: &CMatrixS,
) -> Result<CMatrixS, String> {
    if w.rows != 12 || w.cols != 8 || v.rows != 28 {
        return Err(format!(
            "trace_covector_single_round_s shape mismatch: w=({}x{}), v=({}x{})",
            w.rows, w.cols, v.rows, v.cols
        ));
    }
    let p28 = pairs28();
    let mut t28_re = vec![BigInt::zero(); 28];
    let mut t28_im = vec![BigInt::zero(); 28];
    for (p_idx, &(i, j)) in p28.iter().enumerate() {
        let mut sr = BigInt::zero();
        let mut si = BigInt::zero();
        for r in 0..6 {
            let (a0, b0) = w.get(r, i);
            let (a1, b1) = w.get(6 + r, j);
            let (c0, d0) = w.get(r, j);
            let (c1, d1) = w.get(6 + r, i);
            sr += BigInt::from(a0) * BigInt::from(a1)
                - BigInt::from(b0) * BigInt::from(b1)
                - (BigInt::from(c0) * BigInt::from(c1) - BigInt::from(d0) * BigInt::from(d1));
            si += BigInt::from(a0) * BigInt::from(b1) + BigInt::from(b0) * BigInt::from(a1)
                - (BigInt::from(c0) * BigInt::from(d1) + BigInt::from(d0) * BigInt::from(c1));
        }
        t28_re[p_idx] = sr;
        t28_im[p_idx] = si;
    }
    let s2 = BigInt::from(S_SCALE) * BigInt::from(S_SCALE);
    let k = v.cols;
    let mut t_out = CMatrixS::zeros(1, k);
    for col in 0..k {
        let mut ar = BigInt::zero();
        let mut ai = BigInt::zero();
        for p in 0..28 {
            let (vr, vi) = v.get(p, col);
            let vr_b = BigInt::from(vr);
            let vi_b = BigInt::from(vi);
            ar += &t28_re[p] * &vr_b - &t28_im[p] * &vi_b;
            ai += &t28_re[p] * &vi_b + &t28_im[p] * &vr_b;
        }
        let qr = rounddiv_bigint(&ar, &s2)
            .to_i128()
            .ok_or("i128 overflow in trace_covector_single_round_s re")?;
        let qi = rounddiv_bigint(&ai, &s2)
            .to_i128()
            .ok_or("i128 overflow in trace_covector_single_round_s im")?;
        t_out.set(0, col, qr, qi);
    }
    Ok(t_out)
}

/// Evaluate `Q_cub(V)` (unweighted coefficients of `2 P_q(z)`) in exact `BigInt` at denominator
/// `S^2`, rounding ONCE via `rounddiv_bigint` by `S` (error `<= sqrt(2730)/S < 53/S`).
pub(crate) fn pluecker_quadrics_cubic_single_round_s(v: &CMatrixS) -> Result<CMatrixS, String> {
    if v.rows != 28 {
        return Err(format!(
            "pluecker_quadrics_cubic_single_round_s expects 28 rows, got {}",
            v.rows
        ));
    }
    let k = v.cols;
    let m2 = mon2_list(k);
    let q_idx = pluecker_quadric_indices();
    let s_bi = BigInt::from(S_SCALE);
    let mut q = CMatrixS::zeros(70, m2.len());
    let cmul_bi = |a: (i128, i128), b: (i128, i128)| -> (BigInt, BigInt) {
        let a0 = BigInt::from(a.0);
        let a1 = BigInt::from(a.1);
        let b0 = BigInt::from(b.0);
        let b1 = BigInt::from(b.1);
        (&a0 * &b0 - &a1 * &b1, &a0 * &b1 + &a1 * &b0)
    };
    for (r, &[p0, p1, p2, p3, p4, p5]) in q_idx.iter().enumerate() {
        for (col_idx, &(i, j)) in m2.iter().enumerate() {
            let g_ij = {
                let a = cmul_bi(v.get(p0, i), v.get(p1, j));
                let b = cmul_bi(v.get(p2, i), v.get(p3, j));
                let c = cmul_bi(v.get(p4, i), v.get(p5, j));
                (a.0 - b.0 + c.0, a.1 - b.1 + c.1)
            };
            let (sr, si) = if i == j {
                (BigInt::from(2) * g_ij.0, BigInt::from(2) * g_ij.1)
            } else {
                let a = cmul_bi(v.get(p0, j), v.get(p1, i));
                let b = cmul_bi(v.get(p2, j), v.get(p3, i));
                let c = cmul_bi(v.get(p4, j), v.get(p5, i));
                let g_ji = (a.0 - b.0 + c.0, a.1 - b.1 + c.1);
                // Factor 2 for off-diagonal unweighted monomial z_i z_j.
                (
                    BigInt::from(2) * (g_ij.0 + g_ji.0),
                    BigInt::from(2) * (g_ij.1 + g_ji.1),
                )
            };
            let qr = rounddiv_bigint(&sr, &s_bi)
                .to_i128()
                .ok_or("i128 overflow in pluecker_quadrics_cubic_single_round_s re")?;
            let qi = rounddiv_bigint(&si, &s_bi)
                .to_i128()
                .ok_or("i128 overflow in pluecker_quadrics_cubic_single_round_s im")?;
            q.set(r, col_idx, qr, qi);
        }
    }
    Ok(q)
}

/// Exact rational upper bound `e >= ||coeff(R)||_2` at exact denominator `S^3`.
pub(crate) fn residual_cube_exact_rat(
    t_cov: &CMatrixS,
    l_mat: &CMatrixS,
    q_cub: &CMatrixS,
    k: usize,
) -> Result<BigRational, String> {
    let n2 = residual_cube_norm_sq_s3(t_cov, l_mat, q_cub, k)?;
    let root = ceil_sqrt_bigint(&n2)?;
    let s3 = BigInt::from(S_SCALE).pow(3);
    Ok(BigRational::new(root, s3))
}

// ---------------------------------------------------------------------------
// Zero-float proposal engine at binary scale B = 2^52 (checked i128 + BigInt fallback)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct CFixedB(i128, i128);

impl CFixedB {
    const ZERO: Self = Self(0, 0);
    const ONE: Self = Self(B_SCALE, 0);

    #[inline]
    fn add(self, o: Self) -> Self {
        Self(self.0 + o.0, self.1 + o.1)
    }
    #[inline]
    fn sub(self, o: Self) -> Self {
        Self(self.0 - o.0, self.1 - o.1)
    }
    #[inline]
    fn conj(self) -> Self {
        Self(self.0, -self.1)
    }
}

#[inline]
fn rshift_round_b(x: i128) -> i128 {
    let mag = x.unsigned_abs();
    let q = ((mag + (B_HALF as u128)) >> B_SHIFT) as i128;
    if x >= 0 {
        q
    } else {
        -q
    }
}

#[inline]
fn rdiv_sym_i128(num: i128, den: i128) -> i128 {
    debug_assert!(den > 0);
    let mag = num.unsigned_abs();
    let den_u = den as u128;
    let q = (mag + (den_u >> 1)) / den_u;
    if num >= 0 {
        q as i128
    } else {
        q.wrapping_neg() as i128
    }
}

fn rdiv_sym_bigint_to_i128(num: &BigInt, den: &BigInt) -> Result<i128, String> {
    let half = den >> 1usize;
    let q = if num.is_negative() {
        -(((-num) + &half) / den)
    } else {
        (num + &half) / den
    };
    q.to_i128()
        .ok_or_else(|| "i128 overflow in rdiv_sym_bigint_to_i128".to_string())
}

#[inline]
fn cmul_b(a: CFixedB, b: CFixedB) -> Result<CFixedB, String> {
    let re_opt =
        a.0.checked_mul(b.0)
            .and_then(|p1| a.1.checked_mul(b.1).and_then(|p2| p1.checked_sub(p2)));
    let im_opt =
        a.0.checked_mul(b.1)
            .and_then(|p1| a.1.checked_mul(b.0).and_then(|p2| p1.checked_add(p2)));
    if let (Some(re), Some(im)) = (re_opt, im_opt) {
        return Ok(CFixedB(rshift_round_b(re), rshift_round_b(im)));
    }
    let a0 = BigInt::from(a.0);
    let a1 = BigInt::from(a.1);
    let b0 = BigInt::from(b.0);
    let b1 = BigInt::from(b.1);
    let b_bi = BigInt::from(B_SCALE);
    let re = rdiv_sym_bigint_to_i128(&(&a0 * &b0 - &a1 * &b1), &b_bi)?;
    let im = rdiv_sym_bigint_to_i128(&(&a0 * &b1 + &a1 * &b0), &b_bi)?;
    Ok(CFixedB(re, im))
}

#[inline]
fn cdiv_real_b(a: CFixedB, r: i128) -> Result<CFixedB, String> {
    if r <= 0 {
        return Err(format!("cdiv_real_b requires r > 0, got {r}"));
    }
    if let (Some(nr), Some(ni)) = (a.0.checked_mul(B_SCALE), a.1.checked_mul(B_SCALE)) {
        return Ok(CFixedB(rdiv_sym_i128(nr, r), rdiv_sym_i128(ni, r)));
    }
    let b_bi = BigInt::from(B_SCALE);
    let r_bi = BigInt::from(r);
    let qr = rdiv_sym_bigint_to_i128(&(BigInt::from(a.0) * &b_bi), &r_bi)?;
    let qi = rdiv_sym_bigint_to_i128(&(BigInt::from(a.1) * &b_bi), &r_bi)?;
    Ok(CFixedB(qr, qi))
}

#[inline]
fn scale_s_to_b(x: i128) -> Result<i128, String> {
    if let Some(num) = x.checked_mul(B_SCALE) {
        return Ok(rdiv_sym_i128(num, S_SCALE));
    }
    rdiv_sym_bigint_to_i128(
        &(BigInt::from(x) * BigInt::from(B_SCALE)),
        &BigInt::from(S_SCALE),
    )
}

#[inline]
fn scale_b_to_s(x: i128) -> Result<i128, String> {
    if let Some(num) = x.checked_mul(S_SCALE) {
        return Ok(rshift_round_b(num));
    }
    rdiv_sym_bigint_to_i128(
        &(BigInt::from(x) * BigInt::from(S_SCALE)),
        &BigInt::from(B_SCALE),
    )
}

fn cmat_s_to_b(a: &CMatrixS) -> Result<Vec<CFixedB>, String> {
    let mut out = Vec::with_capacity(a.re.len());
    for idx in 0..a.re.len() {
        out.push(CFixedB(scale_s_to_b(a.re[idx])?, scale_s_to_b(a.im[idx])?));
    }
    Ok(out)
}

/// Complex inner product `<u, v> = sum conj(u_i) * v_i / B` at scale `B`.
fn dot_b(u: &[CFixedB], v: &[CFixedB]) -> Result<CFixedB, String> {
    let mut ar_opt: Option<i128> = Some(0);
    let mut ai_opt: Option<i128> = Some(0);
    for (x, y) in u.iter().zip(v.iter()) {
        if let (Some(ar), Some(ai)) = (ar_opt, ai_opt) {
            let dr =
                x.0.checked_mul(y.0)
                    .and_then(|p1| x.1.checked_mul(y.1).and_then(|p2| p1.checked_add(p2)));
            let di =
                x.0.checked_mul(y.1)
                    .and_then(|p1| x.1.checked_mul(y.0).and_then(|p2| p1.checked_sub(p2)));
            ar_opt = dr.and_then(|d| ar.checked_add(d));
            ai_opt = di.and_then(|d| ai.checked_add(d));
        }
    }
    if let (Some(ar), Some(ai)) = (ar_opt, ai_opt) {
        return Ok(CFixedB(rshift_round_b(ar), rshift_round_b(ai)));
    }
    let mut br = BigInt::zero();
    let mut bi = BigInt::zero();
    for (x, y) in u.iter().zip(v.iter()) {
        let x0 = BigInt::from(x.0);
        let x1 = BigInt::from(x.1);
        let y0 = BigInt::from(y.0);
        let y1 = BigInt::from(y.1);
        br += &x0 * &y0 + &x1 * &y1;
        bi += &x0 * &y1 - &x1 * &y0;
    }
    let b_bi = BigInt::from(B_SCALE);
    Ok(CFixedB(
        rdiv_sym_bigint_to_i128(&br, &b_bi)?,
        rdiv_sym_bigint_to_i128(&bi, &b_bi)?,
    ))
}

/// Euclidean norm `||u||_2` at scale `B` (`floor(sqrt(sum |u_i|^2))`).
fn norm_b(u: &[CFixedB]) -> Result<i128, String> {
    let mut acc_opt: Option<u128> = Some(0);
    for x in u {
        if let Some(acc) = acc_opt {
            let r = x.0.unsigned_abs();
            let i = x.1.unsigned_abs();
            acc_opt = r
                .checked_mul(r)
                .and_then(|r2| i.checked_mul(i).and_then(|i2| r2.checked_add(i2)))
                .and_then(|t| acc.checked_add(t));
        }
    }
    match acc_opt {
        Some(s) => i128::try_from(isqrt_u128(s)).map_err(|_| "i128 overflow in norm_b".to_string()),
        None => {
            let mut sum_bi = BigInt::zero();
            for x in u {
                let r = BigInt::from(x.0);
                let i = BigInt::from(x.1);
                sum_bi += &r * &r + &i * &i;
            }
            sum_bi
                .sqrt()
                .to_i128()
                .ok_or_else(|| "i128 overflow in norm_b BigInt".to_string())
        }
    }
}

/// Subtract `coeff * basis_vec` from `target_vec` in place.
fn axpy_sub_b(target: &mut [CFixedB], coeff: CFixedB, basis: &[CFixedB]) -> Result<(), String> {
    for (t, &b) in target.iter_mut().zip(basis.iter()) {
        let p = cmul_b(coeff, b)?;
        *t = t.sub(p);
    }
    Ok(())
}

/// Zero-float pivoted MGS2 row selection on `H` (`rows x cols`).
/// Stops when the largest remaining row norm drops below `B >> 20` (~`9.54e-7`,
/// sitting squarely inside the 12-order-of-magnitude pivot canyon `[2.7e-13, 0.0958]`).
pub(crate) fn select_rows_zero_float(h: &CMatrixS) -> Result<Vec<usize>, String> {
    let h_b = cmat_s_to_b(h)?;
    let m = h.rows;
    let n = h.cols;
    let mut rem: Vec<Vec<CFixedB>> = (0..m).map(|r| h_b[r * n..(r + 1) * n].to_vec()).collect();
    let mut used = vec![false; m];
    let mut q_basis: Vec<Vec<CFixedB>> = Vec::with_capacity(m);
    let mut selected = Vec::with_capacity(m);
    let threshold = B_SCALE >> 20;

    for _ in 0..m {
        let mut best_row: Option<usize> = None;
        let mut best_norm: i128 = 0;
        for r in 0..m {
            if used[r] {
                continue;
            }
            let nr = norm_b(&rem[r])?;
            if nr > best_norm {
                best_norm = nr;
                best_row = Some(r);
            }
        }
        let Some(r_idx) = best_row else {
            break;
        };
        if best_norm < threshold {
            break;
        }
        used[r_idx] = true;
        selected.push(r_idx);
        let mut v = rem[r_idx].clone();
        // Two MGS passes against existing orthonormal basis for full precision.
        for _ in 0..2 {
            for qb in &q_basis {
                let c = dot_b(qb, &v)?;
                axpy_sub_b(&mut v, c, qb)?;
            }
        }
        let nv = norm_b(&v)?;
        if nv < threshold {
            selected.pop();
            break;
        }
        for entry in &mut v {
            *entry = cdiv_real_b(*entry, nv)?;
        }
        // Deflate all remaining rows against new basis vector v.
        for r in 0..m {
            if !used[r] {
                let c = dot_b(&v, &rem[r])?;
                axpy_sub_b(&mut rem[r], c, &v)?;
            }
        }
        q_basis.push(v);
    }
    Ok(selected)
}

/// Zero-float MGS2 QR factorization of `cols` vectors of length `rows` (column-major input).
/// Returns `(Q_cols, R_upper)` where `R[i][j]` for `i <= j` has positive real diagonal.
fn mgs2_qr_b(cols: &[Vec<CFixedB>]) -> Result<(Vec<Vec<CFixedB>>, Vec<Vec<CFixedB>>), String> {
    let k = cols.len();
    let mut q_cols: Vec<Vec<CFixedB>> = Vec::with_capacity(k);
    let mut r_mat: Vec<Vec<CFixedB>> = vec![vec![CFixedB::ZERO; k]; k];
    for j in 0..k {
        let mut v = cols[j].clone();
        for pass in 0..2 {
            for i in 0..j {
                let c = dot_b(&q_cols[i], &v)?;
                if pass == 0 {
                    r_mat[i][j] = c;
                } else {
                    r_mat[i][j] = r_mat[i][j].add(c);
                }
                axpy_sub_b(&mut v, c, &q_cols[i])?;
            }
        }
        let nv = norm_b(&v)?;
        if nv <= 0 {
            return Err(format!("rank-deficient column {j} in mgs2_qr_b"));
        }
        r_mat[j][j] = CFixedB(nv, 0);
        for entry in &mut v {
            *entry = cdiv_real_b(*entry, nv)?;
        }
        q_cols.push(v);
    }
    Ok((q_cols, r_mat))
}

/// Zero-float proposal of orthonormal kernel `N` (`n x (n-m)`) and right inverse `P` (`n x m`)
/// for a full-row-rank matrix `A` (`m x n`, `m < n`) via MGS2 QR on `A^*`.
pub(crate) fn propose_kernel_and_pinv_s(a: &CMatrixS) -> Result<(CMatrixS, CMatrixS), String> {
    let m = a.rows;
    let n = a.cols;
    if m == 0 || m >= n {
        return Err(format!(
            "invalid dimensions ({m} x {n}) for kernel proposal"
        ));
    }
    let a_b = cmat_s_to_b(a)?;
    // Columns of A^* (length n, count m).
    let mut a_star_cols: Vec<Vec<CFixedB>> = Vec::with_capacity(m);
    for row in 0..m {
        let mut col = Vec::with_capacity(n);
        for c in 0..n {
            col.push(a_b[row * n + c].conj());
        }
        a_star_cols.push(col);
    }

    let (q_a, r_a) = mgs2_qr_b(&a_star_cols)?;

    // Forward solve R_A^* Y = I_m (Y is m x m).
    // (R_A^*)[i][k] = conj(R_A[k][i]), diagonal R_A[i][i] is real positive.
    let mut y_mat = vec![vec![CFixedB::ZERO; m]; m];
    for col_j in 0..m {
        for i in col_j..m {
            let mut sum = if i == col_j {
                CFixedB::ONE
            } else {
                CFixedB::ZERO
            };
            for k in col_j..i {
                let l_ik = r_a[k][i].conj();
                let prod = cmul_b(l_ik, y_mat[k][col_j])?;
                sum = sum.sub(prod);
            }
            y_mat[i][col_j] = cdiv_real_b(sum, r_a[i][i].0)?;
        }
    }

    // P_B = Q_A * Y (n x m).
    let mut p_s = CMatrixS::zeros(n, m);
    for r in 0..n {
        for c in 0..m {
            let mut acc = CFixedB::ZERO;
            for k in 0..m {
                acc = acc.add(cmul_b(q_a[k][r], y_mat[k][c])?);
            }
            p_s.set(r, c, scale_b_to_s(acc.0)?, scale_b_to_s(acc.1)?);
        }
    }

    // Orthonormal kernel N_B (n x (n - m)) by pivoted MGS2 completion of standard basis.
    let mut candidates: Vec<Vec<CFixedB>> = Vec::with_capacity(n);
    for e in 0..n {
        let mut v = vec![CFixedB::ZERO; n];
        v[e] = CFixedB::ONE;
        for _ in 0..2 {
            for qb in &q_a {
                let c = dot_b(qb, &v)?;
                axpy_sub_b(&mut v, c, qb)?;
            }
        }
        candidates.push(v);
    }

    let mut all_basis: Vec<Vec<CFixedB>> = q_a;
    let mut n_cols: Vec<Vec<CFixedB>> = Vec::with_capacity(n - m);
    let mut used = vec![false; n];
    for _ in 0..(n - m) {
        let mut best_e = 0usize;
        let mut best_norm = -1i128;
        for e in 0..n {
            if used[e] {
                continue;
            }
            let nr = norm_b(&candidates[e])?;
            if nr > best_norm {
                best_norm = nr;
                best_e = e;
            }
        }
        if best_norm <= 0 {
            return Err("failed to complete kernel basis in propose_kernel_and_pinv_s".to_string());
        }
        used[best_e] = true;
        let mut v = candidates[best_e].clone();
        for _ in 0..2 {
            for qb in &all_basis {
                let c = dot_b(qb, &v)?;
                axpy_sub_b(&mut v, c, qb)?;
            }
        }
        let nv = norm_b(&v)?;
        if nv <= 0 {
            return Err("zero norm after kernel reorthogonalization".to_string());
        }
        for entry in &mut v {
            *entry = cdiv_real_b(*entry, nv)?;
        }
        for e in 0..n {
            if !used[e] {
                let c = dot_b(&v, &candidates[e])?;
                axpy_sub_b(&mut candidates[e], c, &v)?;
            }
        }
        all_basis.push(v.clone());
        n_cols.push(v);
    }

    let mut n_s = CMatrixS::zeros(n, n - m);
    for col in 0..(n - m) {
        for r in 0..n {
            let entry = n_cols[col][r];
            n_s.set(r, col, scale_b_to_s(entry.0)?, scale_b_to_s(entry.1)?);
        }
    }

    Ok((n_s, p_s))
}

/// Zero-float proposal of left inverse `L` (`m2 x 70`) for full-column-rank `Q_raw` (`70 x m2`)
/// via MGS2 QR factorization `Q_B = Q_1 R_1` and back-substitution `R_1 L_B = Q_1^*`.
pub(crate) fn propose_left_inv_s(q_raw: &CMatrixS) -> Result<CMatrixS, String> {
    let rows = q_raw.rows;
    let m2 = q_raw.cols;
    let q_b = cmat_s_to_b(q_raw)?;
    let mut cols: Vec<Vec<CFixedB>> = Vec::with_capacity(m2);
    for c in 0..m2 {
        let mut col = Vec::with_capacity(rows);
        for r in 0..rows {
            col.push(q_b[r * m2 + c]);
        }
        cols.push(col);
    }
    let (q1, r1) = mgs2_qr_b(&cols)?;

    // Back-solve R_1 L_B = Q_1^* (L_B is m2 x rows).
    let mut l_b = vec![vec![CFixedB::ZERO; rows]; m2];
    for c in 0..rows {
        for i in (0..m2).rev() {
            let mut sum = q1[i][c].conj();
            for j in (i + 1)..m2 {
                let prod = cmul_b(r1[i][j], l_b[j][c])?;
                sum = sum.sub(prod);
            }
            l_b[i][c] = cdiv_real_b(sum, r1[i][i].0)?;
        }
    }

    let mut l_s = CMatrixS::zeros(m2, rows);
    for i in 0..m2 {
        for c in 0..rows {
            let entry = l_b[i][c];
            l_s.set(i, c, scale_b_to_s(entry.0)?, scale_b_to_s(entry.1)?);
        }
    }
    Ok(l_s)
}

/// Zero-float Sparse `K`-Gram + Tikhonov Cholesky (`lambda = 2^-32`) cubic multiplier solver
/// with 1-step exact iterative refinement.
///
/// Works identically for `k = 11` (`pairs`: `m2 = 66, N3 = 286`) and `k = 12`
/// (`circles` / Target B2: `m2 = 78, N3 = 364`) without ever materializing `N3 x 70k`.
pub(crate) fn propose_cubic_l_s(
    t_cov: &CMatrixS,
    q_cub: &CMatrixS,
    k: usize,
) -> Result<CMatrixS, String> {
    let q_rows = q_cub.rows; // 70
    let m2 = q_cub.cols;
    let q_b = cmat_s_to_b(q_cub)?;
    let t_b = cmat_s_to_b(t_cov)?;

    // 1. Form m2 x m2 Hermitian K = Q_B^T * conj(Q_B) (scaled by B).
    let mut k_mat = vec![CFixedB::ZERO; m2 * m2];
    for p in 0..m2 {
        for q in p..m2 {
            let mut ar: i128 = 0;
            let mut ai: i128 = 0;
            for r in 0..q_rows {
                let x = q_b[r * m2 + p];
                let y = q_b[r * m2 + q];
                // x * conj(y) = (x0*y0 + x1*y1) + i*(x1*y0 - x0*y1)
                let dr =
                    x.0.checked_mul(y.0)
                        .and_then(|p1| x.1.checked_mul(y.1).and_then(|p2| p1.checked_add(p2)))
                        .ok_or("Overflow: i128 overflow in K-gram mul re")?;
                let di =
                    x.1.checked_mul(y.0)
                        .and_then(|p1| x.0.checked_mul(y.1).and_then(|p2| p1.checked_sub(p2)))
                        .ok_or("Overflow: i128 overflow in K-gram mul im")?;
                ar = ar
                    .checked_add(dr)
                    .ok_or("Overflow: i128 overflow in K-gram re")?;
                ai = ai
                    .checked_add(di)
                    .ok_or("Overflow: i128 overflow in K-gram im")?;
            }
            let val = CFixedB(rshift_round_b(ar), rshift_round_b(ai));
            k_mat[p * m2 + q] = val;
            k_mat[q * m2 + p] = val.conj();
        }
    }

    // 2. Build cubic monomial index tables.
    let mon3 = mon3_list(k);
    let n3 = mon3.len();
    // For each cubic monomial d, store its distinct (h, mon2_idx(d \ {h})) pairs (1 to 3 items).
    let mut d_terms: Vec<([(usize, usize); 3], usize)> = Vec::with_capacity(n3);
    // Also map (h, mon2_idx) -> d_idx for fast recovery L = U Q_B^* and refinement!
    let mut hm2_to_d = vec![0usize; k * m2];
    let mut d_lookup = vec![0usize; k * k * k];
    for (d_idx, &[i, j, l]) in mon3.iter().enumerate() {
        d_lookup[i * k * k + j * k + l] = d_idx;
        let (arr, len) = if i == j && j == l {
            ([(i, mon2_index(k, j, l)), (0, 0), (0, 0)], 1)
        } else if i == j {
            (
                [(i, mon2_index(k, j, l)), (l, mon2_index(k, i, j)), (0, 0)],
                2,
            )
        } else if j == l {
            (
                [(i, mon2_index(k, j, l)), (j, mon2_index(k, i, l)), (0, 0)],
                2,
            )
        } else {
            (
                [
                    (i, mon2_index(k, j, l)),
                    (j, mon2_index(k, i, l)),
                    (l, mon2_index(k, i, j)),
                ],
                3,
            )
        };
        d_terms.push((arr, len));
    }
    let m2_pairs = mon2_list(k);
    for h in 0..k {
        for (p_idx, &(a, b)) in m2_pairs.iter().enumerate() {
            let mut tri = [h, a, b];
            tri.sort_unstable();
            hm2_to_d[h * m2 + p_idx] = d_lookup[tri[0] * k * k + tri[1] * k + tri[2]];
        }
    }

    // 3. Form lower triangle of G_lambda = A_lin A_lin^* + lambda I (contiguous storage).
    let tri_idx = |i: usize, j: usize| -> usize { i * (i + 1) / 2 + j };
    let mut l_chol = vec![CFixedB::ZERO; n3 * (n3 + 1) / 2];
    for i in 0..n3 {
        let (ti, li) = d_terms[i];
        for j in 0..=i {
            let (tj, lj) = d_terms[j];
            let mut sum = if i == j {
                CFixedB(TIKHONOV_LAMBDA_B, 0)
            } else {
                CFixedB::ZERO
            };
            for a in 0..li {
                for b in 0..lj {
                    if ti[a].0 == tj[b].0 {
                        sum = sum.add(k_mat[ti[a].1 * m2 + tj[b].1]);
                    }
                }
            }
            l_chol[tri_idx(i, j)] = sum;
        }
    }

    // 4. In-place Hermitian Cholesky factorization G_lambda = L_c L_c^* (scale B), checked i128.
    let acc_mul_conj =
        |sr: &mut i128, si: &mut i128, a: CFixedB, b: CFixedB| -> Result<(), String> {
            let dr =
                a.0.checked_mul(b.0)
                    .and_then(|p1| a.1.checked_mul(b.1).and_then(|p2| p1.checked_add(p2)))
                    .ok_or("i128 overflow in Cholesky mul_conj re")?;
            let di =
                a.1.checked_mul(b.0)
                    .and_then(|p1| a.0.checked_mul(b.1).and_then(|p2| p1.checked_sub(p2)))
                    .ok_or("i128 overflow in Cholesky mul_conj im")?;
            *sr = sr
                .checked_add(dr)
                .ok_or("i128 overflow in Cholesky sum re")?;
            *si = si
                .checked_add(di)
                .ok_or("i128 overflow in Cholesky sum im")?;
            Ok(())
        };
    let acc_mul = |sr: &mut i128, si: &mut i128, a: CFixedB, b: CFixedB| -> Result<(), String> {
        let dr =
            a.0.checked_mul(b.0)
                .and_then(|p1| a.1.checked_mul(b.1).and_then(|p2| p1.checked_sub(p2)))
                .ok_or("i128 overflow in Cholesky mul re")?;
        let di =
            a.0.checked_mul(b.1)
                .and_then(|p1| a.1.checked_mul(b.0).and_then(|p2| p1.checked_add(p2)))
                .ok_or("i128 overflow in Cholesky mul im")?;
        *sr = sr
            .checked_add(dr)
            .ok_or("i128 overflow in Cholesky sum re")?;
        *si = si
            .checked_add(di)
            .ok_or("i128 overflow in Cholesky sum im")?;
        Ok(())
    };

    for i in 0..n3 {
        let row_i = i * (i + 1) / 2;
        for j in 0..i {
            let row_j = j * (j + 1) / 2;
            let mut sum_r: i128 = 0;
            let mut sum_i: i128 = 0;
            for t in 0..j {
                acc_mul_conj(&mut sum_r, &mut sum_i, l_chol[row_i + t], l_chol[row_j + t])?;
            }
            let diff = l_chol[row_i + j].sub(CFixedB(rshift_round_b(sum_r), rshift_round_b(sum_i)));
            let diag_j = l_chol[row_j + j].0;
            l_chol[row_i + j] = cdiv_real_b(diff, diag_j)?;
        }
        let mut diag_sum: i128 = 0;
        for t in 0..i {
            let lit = l_chol[row_i + t];
            let term = lit
                .0
                .checked_mul(lit.0)
                .and_then(|p1| lit.1.checked_mul(lit.1).and_then(|p2| p1.checked_add(p2)))
                .ok_or("i128 overflow in Cholesky diag sq")?;
            diag_sum = diag_sum
                .checked_add(term)
                .ok_or("i128 overflow in Cholesky diag sum")?;
        }
        let diag_val = l_chol[row_i + i].0 - rshift_round_b(diag_sum);
        if diag_val <= 0 {
            return Err(format!(
                "Cholesky pivot non-positive at row {i}: diag_val={diag_val}"
            ));
        }
        let scaled_diag = (diag_val as u128)
            .checked_mul(B_SCALE as u128)
            .map(isqrt_u128)
            .map(|r| r as i128)
            .unwrap_or_else(|| {
                (BigInt::from(diag_val) * BigInt::from(B_SCALE))
                    .sqrt()
                    .to_i128()
                    .unwrap_or(0)
            });
        if scaled_diag <= 0 {
            return Err(format!("Cholesky sqrt pivot zero at row {i}"));
        }
        l_chol[row_i + i] = CFixedB(scaled_diag, 0);
    }

    // Helper: solve L_c L_c^* y = rhs.
    let solve_chol = |rhs: &[CFixedB]| -> Result<Vec<CFixedB>, String> {
        let mut w = vec![CFixedB::ZERO; n3];
        for i in 0..n3 {
            let row_i = i * (i + 1) / 2;
            let mut sr: i128 = 0;
            let mut si: i128 = 0;
            for t in 0..i {
                acc_mul(&mut sr, &mut si, l_chol[row_i + t], w[t])?;
            }
            let diff = rhs[i].sub(CFixedB(rshift_round_b(sr), rshift_round_b(si)));
            w[i] = cdiv_real_b(diff, l_chol[row_i + i].0)?;
        }
        let mut y = vec![CFixedB::ZERO; n3];
        for i in (0..n3).rev() {
            let mut sr: i128 = 0;
            let mut si: i128 = 0;
            for t in (i + 1)..n3 {
                let lti = l_chol[tri_idx(t, i)];
                // conj(lti) * y[t] = (y[t] * conj(lti))
                acc_mul_conj(&mut sr, &mut si, y[t], lti)?;
            }
            let diff = w[i].sub(CFixedB(rshift_round_b(sr), rshift_round_b(si)));
            y[i] = cdiv_real_b(diff, l_chol[tri_idx(i, i)].0)?;
        }
        Ok(y)
    };

    // Helper: apply A_lin^* y -> L_B (k x 70).
    let apply_a_star = |y: &[CFixedB]| -> Result<Vec<CFixedB>, String> {
        let mut l_b = vec![CFixedB::ZERO; k * q_rows];
        for h in 0..k {
            for r in 0..q_rows {
                let mut sr: i128 = 0;
                let mut si: i128 = 0;
                for p in 0..m2 {
                    acc_mul_conj(&mut sr, &mut si, y[hm2_to_d[h * m2 + p]], q_b[r * m2 + p])?;
                }
                l_b[h * q_rows + r] = CFixedB(rshift_round_b(sr), rshift_round_b(si));
            }
        }
        Ok(l_b)
    };

    // 5. Build RHS b_B[d] = mu(d) * T_B[i] * T_B[j] * T_B[l] and solve initial L_B.
    let mut b_b = vec![CFixedB::ZERO; n3];
    for (d_idx, &[i, j, l]) in mon3.iter().enumerate() {
        let p = cmul_b(cmul_b(t_b[i], t_b[j])?, t_b[l])?;
        let multi: i128 = if i == j && j == l {
            1
        } else if i == j || j == l {
            3
        } else {
            6
        };
        b_b[d_idx] = CFixedB(p.0 * multi, p.1 * multi);
    }

    let y0 = solve_chol(&b_b)?;
    let mut l_b = apply_a_star(&y0)?;

    // 6. One exact iterative refinement step at scale S -> drops cubic residual to ~10^-12!
    let mut l_s = CMatrixS::zeros(k, q_rows);
    for h in 0..k {
        for r in 0..q_rows {
            let entry = l_b[h * q_rows + r];
            l_s.set(h, r, scale_b_to_s(entry.0)?, scale_b_to_s(entry.1)?);
        }
    }

    // Compute exact S^3 residual of l_s, map to scale B, solve G_lambda dy = r, update l_b.
    let mut c_re_s2 = vec![BigInt::zero(); k * m2];
    let mut c_im_s2 = vec![BigInt::zero(); k * m2];
    for h in 0..k {
        for col in 0..m2 {
            let mut ar_opt: Option<i128> = Some(0);
            let mut ai_opt: Option<i128> = Some(0);
            for r in 0..q_rows {
                if let (Some(ar), Some(ai)) = (ar_opt, ai_opt) {
                    let (lr, li) = l_s.get(h, r);
                    let (qr, qi) = q_cub.get(r, col);
                    let dr = lr
                        .checked_mul(qr)
                        .and_then(|p1| li.checked_mul(qi).and_then(|p2| p1.checked_sub(p2)));
                    let di = lr
                        .checked_mul(qi)
                        .and_then(|p1| li.checked_mul(qr).and_then(|p2| p1.checked_add(p2)));
                    ar_opt = dr.and_then(|v| ar.checked_add(v));
                    ai_opt = di.and_then(|v| ai.checked_add(v));
                }
            }
            match (ar_opt, ai_opt) {
                (Some(ar), Some(ai)) => {
                    c_re_s2[h * m2 + col] = BigInt::from(ar);
                    c_im_s2[h * m2 + col] = BigInt::from(ai);
                }
                _ => {
                    let mut ar = BigInt::zero();
                    let mut ai = BigInt::zero();
                    for r in 0..q_rows {
                        let (lr, li) = l_s.get(h, r);
                        let (qr, qi) = q_cub.get(r, col);
                        ar += BigInt::from(lr) * BigInt::from(qr)
                            - BigInt::from(li) * BigInt::from(qi);
                        ai += BigInt::from(lr) * BigInt::from(qi)
                            + BigInt::from(li) * BigInt::from(qr);
                    }
                    c_re_s2[h * m2 + col] = ar;
                    c_im_s2[h * m2 + col] = ai;
                }
            }
        }
    }
    let s_bi = BigInt::from(S_SCALE);
    let s3_bi = s_bi.pow(3);
    let b_bi = BigInt::from(B_SCALE);
    let t_re_bi: Vec<BigInt> = (0..k).map(|i| BigInt::from(t_cov.get(0, i).0)).collect();
    let t_im_bi: Vec<BigInt> = (0..k).map(|i| BigInt::from(t_cov.get(0, i).1)).collect();
    let mut res_b = vec![CFixedB::ZERO; n3];
    let mut n2_before = BigInt::zero();
    for (d_idx, &[i, j, l]) in mon3.iter().enumerate() {
        let r1 = &t_re_bi[i] * &t_re_bi[j] - &t_im_bi[i] * &t_im_bi[j];
        let i1 = &t_re_bi[i] * &t_im_bi[j] + &t_im_bi[i] * &t_re_bi[j];
        let mut vr = &r1 * &t_re_bi[l] - &i1 * &t_im_bi[l];
        let mut vi = &r1 * &t_im_bi[l] + &i1 * &t_re_bi[l];
        let multi: i64 = if i == j && j == l {
            1
        } else if i == j || j == l {
            3
        } else {
            6
        };
        vr *= multi;
        vi *= multi;
        let (arr, len) = d_terms[d_idx];
        for idx in 0..len {
            let (h, p_idx) = arr[idx];
            vr -= &s_bi * &c_re_s2[h * m2 + p_idx];
            vi -= &s_bi * &c_im_s2[h * m2 + p_idx];
        }
        n2_before += &vr * &vr + &vi * &vi;
        res_b[d_idx] = CFixedB(
            rdiv_sym_bigint_to_i128(&(vr * &b_bi), &s3_bi)?,
            rdiv_sym_bigint_to_i128(&(vi * &b_bi), &s3_bi)?,
        );
    }
    let dy = solve_chol(&res_b)?;
    let dl_b = apply_a_star(&dy)?;
    for idx in 0..l_b.len() {
        l_b[idx] = l_b[idx].add(dl_b[idx]);
    }
    let mut l_s_refined = CMatrixS::zeros(k, q_rows);
    for h in 0..k {
        for r in 0..q_rows {
            let entry = l_b[h * q_rows + r];
            l_s_refined.set(h, r, scale_b_to_s(entry.0)?, scale_b_to_s(entry.1)?);
        }
    }
    // Keep refined L iff it strictly improves the exact S^3 residual (guaranteed fail-safe).
    let n2_after = residual_cube_norm_sq_s3(t_cov, &l_s_refined, q_cub, k)?;
    Ok(if n2_after < n2_before {
        l_s_refined
    } else {
        l_s
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn neg_controls_cubic_certifier_overflow_and_invalid_inputs_fail_closed() {
        // Minimal k = 1 setup: T = [S], Q_cub = [S] (1x1), L = [S - 1] (so nf_s(L) == S_SCALE).
        let mut t_cov = CMatrixS::zeros(1, 1);
        t_cov.set(0, 0, S_SCALE, 0);
        let mut q_cub = CMatrixS::zeros(1, 1);
        q_cub.set(0, 0, S_SCALE, 0);
        let mut l_mat = CMatrixS::zeros(1, 1);
        l_mat.set(0, 0, S_SCALE - 1, 0);
        assert_eq!(nf_s(&l_mat).unwrap(), S_SCALE);

        // Witness 1a: negative dt rejected fail-closed.
        let err = certify_cubic_with_l_s(&t_cov, &q_cub, &l_mat, 1, -1, 0, 1, 8).unwrap_err();
        assert!(err.contains("InvalidPerturbation"), "unexpected err: {err}");

        // Witness 1b: 2 * dt wraparound dt = (1 << 126) + 1 rejected fail-closed with Overflow.
        let dt_wrap: i128 = (1i128 << 126) + 1;
        let err = certify_cubic_with_l_s(&t_cov, &q_cub, &l_mat, 1, dt_wrap, 0, 1, 8).unwrap_err();
        assert!(err.contains("Overflow"), "unexpected err: {err}");

        // Negative dq_cub rejected fail-closed.
        let err = certify_cubic_with_l_s(&t_cov, &q_cub, &l_mat, 1, 0, -1, 1, 8).unwrap_err();
        assert!(err.contains("InvalidPerturbation"), "unexpected err: {err}");

        // Witness 1c: 8 * (rem + up_s(norm, dq_cub)) wraparound dq_cub = (1 << 124) + 1000.
        let dq_wrap: i128 = (1i128 << 124) + 1000;
        let err = certify_cubic_with_l_s(&t_cov, &q_cub, &l_mat, 1, 0, dq_wrap, 1, 8).unwrap_err();
        assert!(err.contains("Overflow"), "unexpected err: {err}");

        // Non-positive threshold_num / threshold_den rejected fail-closed.
        let err = certify_cubic_with_l_s(&t_cov, &q_cub, &l_mat, 1, 0, 0, 0, 8).unwrap_err();
        assert!(err.contains("InvalidThreshold"), "unexpected err: {err}");
        let err = certify_cubic_with_l_s(&t_cov, &q_cub, &l_mat, 1, 0, 0, 1, 0).unwrap_err();
        assert!(err.contains("InvalidThreshold"), "unexpected err: {err}");
        let err = certify_cubic_with_l_s(&t_cov, &q_cub, &l_mat, 1, 0, 0, 1, -8).unwrap_err();
        assert!(err.contains("InvalidThreshold"), "unexpected err: {err}");
        let err = certify_cubic_with_l_s(&t_cov, &q_cub, &l_mat, 1, 0, 0, -1, 8).unwrap_err();
        assert!(err.contains("InvalidThreshold"), "unexpected err: {err}");
    }

    #[test]
    fn neg_controls_quadratic_and_kernel_certifier_overflow_fail_closed() {
        let ten_38: i128 = 100_000_000_000_000_000_000_000_000_000_000_000_000;

        // Quadratic: negative dq rejected fail-closed.
        let mut q_raw = CMatrixS::zeros(1, 1);
        q_raw.set(0, 0, ten_38, 0);
        let mut l_mat = CMatrixS::zeros(1, 1);
        l_mat.set(0, 0, S_SCALE - 1, 0);
        let err = certify_quadratic_with_l_s(&q_raw, &l_mat, -1).unwrap_err();
        assert!(err.contains("InvalidPerturbation"), "unexpected err: {err}");

        // Witness 1d: residual_s (~10^38) + up_s(S_SCALE, 10^38) (~10^38) overflows i128::MAX.
        let err = certify_quadratic_with_l_s(&q_raw, &l_mat, ten_38).unwrap_err();
        assert!(err.contains("Overflow"), "unexpected err: {err}");

        // Kernel: negative delta rejected fail-closed.
        let mut a = CMatrixS::zeros(1, 2);
        a.set(0, 0, ten_38, 0);
        let mut n_mat = CMatrixS::zeros(2, 1);
        n_mat.set(1, 0, S_SCALE, 0);
        let mut p_mat = CMatrixS::zeros(2, 1);
        p_mat.set(0, 0, S_SCALE - 1, 0);
        let err = certify_kernel_with_proposals_s(&a, -1, n_mat.clone(), &p_mat, true).unwrap_err();
        assert!(err.contains("InvalidPerturbation"), "unexpected err: {err}");

        // Witness 1e: right-inverse defect v = residual_s(~10^38) + up_s(10^38, S_SCALE) overflows.
        let err =
            certify_kernel_with_proposals_s(&a, ten_38, n_mat.clone(), &p_mat, true).unwrap_err();
        assert!(err.contains("Overflow"), "unexpected err: {err}");

        // Residual b overflow when v < S_SCALE: A = [S, i128::MAX - 10], P = [S, 0]^T, N = [0, S]^T.
        let mut a_b = CMatrixS::zeros(1, 2);
        a_b.set(0, 0, S_SCALE, 0);
        a_b.set(0, 1, i128::MAX - 10, 0);
        let mut p_b = CMatrixS::zeros(2, 1);
        p_b.set(0, 0, S_SCALE, 0);
        let err = certify_kernel_with_proposals_s(&a_b, 100, n_mat, &p_b, true).unwrap_err();
        assert!(err.contains("Overflow"), "unexpected err: {err}");

        // Helper overflow checks: dh_bound_noah_s, dq_quad_bound_s, dt_bound_noah_s, scale_q_raw_to_cubic_s.
        let err = dh_bound_noah_s(1, i128::MAX).unwrap_err();
        assert!(err.contains("Overflow"), "unexpected err: {err}");
        let err = dq_quad_bound_s(1, i128::MAX, 66).unwrap_err();
        assert!(err.contains("Overflow"), "unexpected err: {err}");
        let err = dt_bound_noah_s(1, i128::MAX, 1, S_SCALE).unwrap_err();
        assert!(err.contains("Overflow"), "unexpected err: {err}");
        let mut q_big = CMatrixS::zeros(1, 3);
        q_big.set(0, 1, i128::MAX, 0);
        let err = scale_q_raw_to_cubic_s(&q_big, 2).unwrap_err();
        assert!(err.contains("Overflow"), "unexpected err: {err}");
    }

    #[test]
    fn neg_control_cmatrix_adj_i128_min_witness_a_fails_closed() {
        // Challenger 2_1 Witness A (W2-C1): m = 2, n = 3, delta = 1000, strict_tenth = true.
        // Without checked_neg in CMatrixS::adj(), --release wraps -i128::MIN -> i128::MIN,
        // cancelling (i128::MIN)^2 in N^* N and falsely certifying a 2.406e24-norm matrix!
        let q: i128 = ((1u128 << 127) / (S_SCALE as u128)) as i128;
        let mut a = CMatrixS::zeros(2, 3);
        a.set(0, 0, S_SCALE, 0);
        a.set(0, 1, 0, S_SCALE);
        a.set(1, 0, 1, 0);
        a.set(1, 2, q, 0);

        let mut n_mat = CMatrixS::zeros(3, 1);
        n_mat.set(0, 0, i128::MIN, 0);
        n_mat.set(1, 0, 0, i128::MIN);
        n_mat.set(2, 0, S_SCALE, 0);

        let mut p_mat = CMatrixS::zeros(3, 2);
        p_mat.set(1, 0, 0, -S_SCALE);
        p_mat.set(2, 1, 5877, 0);

        // Direct adj() check fails closed on i128::MIN imaginary part.
        let adj_err = n_mat.adj().unwrap_err();
        assert!(
            adj_err.contains("Overflow"),
            "expected Overflow from CMatrixS::adj on i128::MIN, got: {adj_err}"
        );

        // Full certify_kernel_with_proposals_s rejects Witness A fail-closed with Overflow.
        let cert_err =
            certify_kernel_with_proposals_s(&a, 1000, n_mat.clone(), &p_mat, true).unwrap_err();
        assert!(
            cert_err.contains("Overflow"),
            "expected Overflow on Witness A in certify_kernel_with_proposals_s, got: {cert_err}"
        );

        // Sweep check: nf_s fails closed on i128::MIN (exceeds i128), exact_pa_op_norm_upper_rat stays exact.
        let nf_err = nf_s(&n_mat).unwrap_err();
        assert!(
            nf_err.contains("Overflow"),
            "expected Overflow from nf_s on i128::MIN, got: {nf_err}"
        );
        let mut pa_min = CMatrixS::zeros(1, 4);
        pa_min.set(0, 0, 0, i128::MIN);
        let op_bound = exact_pa_op_norm_upper_rat(&pa_min)
            .expect("exact_pa_op_norm_upper_rat uses BigInt and handles i128::MIN exactly");
        assert!(
            op_bound > BigRational::from_integer(BigInt::from(10u64).pow(18)),
            "exact_pa_op_norm_upper_rat must not wrap on i128::MIN, got {op_bound}"
        );
    }

    #[test]
    fn neg_controls_bound_helpers_negative_norm_and_perturbation_fail_closed() {
        // Challenger 2_1 W2-C3: negative nw / nv must not cancel positive ew / ev to zero.
        let err = dh_bound_noah_s(2 * S_SCALE, -S_SCALE).unwrap_err();
        assert!(
            err.contains("InvalidPerturbation"),
            "expected InvalidPerturbation from dh_bound_noah_s(2S, -S), got: {err}"
        );
        let err = dh_bound_noah_s(-1, S_SCALE).unwrap_err();
        assert!(
            err.contains("InvalidPerturbation"),
            "expected InvalidPerturbation from dh_bound_noah_s(-1, S), got: {err}"
        );

        let err = dq_quad_bound_s(2 * S_SCALE, -S_SCALE, 66).unwrap_err();
        assert!(
            err.contains("InvalidPerturbation"),
            "expected InvalidPerturbation from dq_quad_bound_s(2S, -S, 66), got: {err}"
        );
        let err = dq_quad_bound_s(-1, S_SCALE, 66).unwrap_err();
        assert!(
            err.contains("InvalidPerturbation"),
            "expected InvalidPerturbation from dq_quad_bound_s(-1, S, 66), got: {err}"
        );

        let err = dq_cubic_bound_noah_s(2 * S_SCALE, -S_SCALE, 66).unwrap_err();
        assert!(
            err.contains("InvalidPerturbation"),
            "expected InvalidPerturbation from dq_cubic_bound_noah_s(2S, -S, 66), got: {err}"
        );

        let err = dt_bound_noah_s(S_SCALE, 0, S_SCALE, -S_SCALE).unwrap_err();
        assert!(
            err.contains("InvalidPerturbation"),
            "expected InvalidPerturbation from dt_bound_noah_s(S, 0, S, -S), got: {err}"
        );
        let err = dt_bound_noah_s(2 * S_SCALE, -S_SCALE, S_SCALE, S_SCALE).unwrap_err();
        assert!(
            err.contains("InvalidPerturbation"),
            "expected InvalidPerturbation from dt_bound_noah_s(2S, -S, S, S), got: {err}"
        );
        let err = dt_bound_noah_s(-1, S_SCALE, S_SCALE, S_SCALE).unwrap_err();
        assert!(
            err.contains("InvalidPerturbation"),
            "expected InvalidPerturbation from dt_bound_noah_s(-1, S, S, S), got: {err}"
        );
        let err = dt_bound_noah_s(S_SCALE, S_SCALE, -1, S_SCALE).unwrap_err();
        assert!(
            err.contains("InvalidPerturbation"),
            "expected InvalidPerturbation from dt_bound_noah_s(S, S, -1, S), got: {err}"
        );
    }
}
