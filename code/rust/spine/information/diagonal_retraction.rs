//! DER-12400. Diagonal retraction on matrices over the Gaussian integers.
//!
//! Lean module mirrored: `BornObserver.DiagonalRetraction`
//! (`lean4/BornObserver/DiagonalRetraction.lean`): `dephase`, `incl`, `cexp`, `sandwich`,
//! `dconj`, `quadRe`, `mmulG`, `hadG`, `adH`.
//!
//! Legacy source: new. The phase-sum identity it builds on is DER-263
//! (`WitnessedDifference.ShadowPhaseBlindDescent.phase_average_dephases`).
//!
//! Integers only (`i64` inputs/outputs, checked `i128` / `BigInt` intermediates), no division
//! and no floats: an average over `|G|^n` phases is kept as a sum with its count beside it.
//! Out-of-range outputs and non-square or mismatched dimensions panic instead of wrapping or
//! truncating. A mechanised mirror on finite instances, not a proof.

use num_bigint::BigInt;

const OUT_OF_RANGE: &str =
    "diagonal_retraction: exact value out of the i64 range (no verdict)";
const BAD_DIM: &str =
    "diagonal_retraction: non-square matrix or mismatched dimensions (no verdict)";

fn ck<T>(x: Option<T>) -> T {
    x.expect(OUT_OF_RANGE)
}

fn check_square(m: &Mat) -> usize {
    let n = m.len();
    assert!(m.iter().all(|row| row.len() == n), "{BAD_DIM}");
    n
}

/// A Gaussian integer `re + i im`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct G {
    pub re: i64,
    pub im: i64,
}

pub const ZERO: G = G { re: 0, im: 0 };
pub const ONE: G = G { re: 1, im: 0 };

impl G {
    pub const fn new(re: i64, im: i64) -> Self {
        G { re, im }
    }
    pub fn add(self, w: G) -> G {
        G::new(ck(self.re.checked_add(w.re)), ck(self.im.checked_add(w.im)))
    }
    pub fn mul(self, w: G) -> G {
        let (ar, ai, br, bi) = (
            self.re as i128,
            self.im as i128,
            w.re as i128,
            w.im as i128,
        );
        let re = (ar * br)
            .checked_sub(ai * bi)
            .and_then(|v| i64::try_from(v).ok());
        let im = (ar * bi)
            .checked_add(ai * br)
            .and_then(|v| i64::try_from(v).ok());
        G::new(ck(re), ck(im))
    }
    pub fn conj(self) -> G {
        G::new(self.re, ck(self.im.checked_neg()))
    }
    pub fn norm(self) -> i64 {
        let r2 = (self.re.unsigned_abs() as u128) * (self.re.unsigned_abs() as u128);
        let i2 = (self.im.unsigned_abs() as u128) * (self.im.unsigned_abs() as u128);
        ck(r2.checked_add(i2).and_then(|v| i64::try_from(v).ok()))
    }
    pub fn scale(self, c: i64) -> G {
        G::new(ck(c.checked_mul(self.re)), ck(c.checked_mul(self.im)))
    }
}

fn g_from_i128(re: i128, im: i128) -> G {
    G::new(ck(i64::try_from(re).ok()), ck(i64::try_from(im).ok()))
}

fn g_from_big(re: BigInt, im: BigInt) -> G {
    G::new(ck(i64::try_from(re).ok()), ck(i64::try_from(im).ok()))
}

fn mul3_i128(a: G, b: G, cr: i128, ci: i128) -> Option<(i128, i128)> {
    let (ar, ai, br, bi) = (a.re as i128, a.im as i128, b.re as i128, b.im as i128);
    let ab_r = (ar * br).checked_sub(ai * bi)?;
    let ab_i = (ar * bi).checked_add(ai * br)?;
    let r = ab_r.checked_mul(cr)?.checked_sub(ab_i.checked_mul(ci)?)?;
    let i = ab_r.checked_mul(ci)?.checked_add(ab_i.checked_mul(cr)?)?;
    Some((r, i))
}

fn mul3_big(a: G, b: G, cr: i128, ci: i128) -> (BigInt, BigInt) {
    let (ar, ai) = (BigInt::from(a.re), BigInt::from(a.im));
    let (br, bi) = (BigInt::from(b.re), BigInt::from(b.im));
    let (cr, ci) = (BigInt::from(cr), BigInt::from(ci));
    let ab_r = &ar * &br - &ai * &bi;
    let ab_i = &ar * &bi + &ai * &br;
    (&ab_r * &cr - &ab_i * &ci, &ab_r * &ci + &ab_i * &cr)
}

fn mul3_to_g(a: G, b: G, cr: i128, ci: i128) -> G {
    match mul3_i128(a, b, cr, ci) {
        Some((r, i)) => g_from_i128(r, i),
        None => {
            let (r, i) = mul3_big(a, b, cr, ci);
            g_from_big(r, i)
        }
    }
}

/// Square matrix, row major.
pub type Mat = Vec<Vec<G>>;

/// Lean `dephase`: the diagonal.
pub fn dephase(rho: &Mat) -> Vec<G> {
    let n = check_square(rho);
    (0..n).map(|j| rho[j][j]).collect()
}

/// Lean `incl`: the diagonal matrix of a population vector.
pub fn incl(p: &[G]) -> Mat {
    let n = p.len();
    (0..n).map(|j| (0..n).map(|k| if j == k { p[j] } else { ZERO }).collect()).collect()
}

/// Lean `cexp = incl ∘ dephase`.
pub fn cexp(rho: &Mat) -> Mat {
    incl(&dephase(rho))
}

/// Lean `sandwich a b rho = diag(a) rho diag(b)`.
pub fn sandwich(a: &[G], b: &[G], rho: &Mat) -> Mat {
    let n = check_square(rho);
    assert!(a.len() == n && b.len() == n, "{BAD_DIM}");
    (0..n)
        .map(|j| {
            (0..n)
                .map(|k| mul3_to_g(a[j], rho[j][k], b[k].re as i128, b[k].im as i128))
                .collect()
        })
        .collect()
}

/// Lean `dconj g rho = D rho D*` for `D = diag(g)`.
pub fn dconj(g: &[G], rho: &Mat) -> Mat {
    let n = check_square(rho);
    assert!(g.len() == n, "{BAD_DIM}");
    (0..n)
        .map(|j| {
            (0..n)
                .map(|k| mul3_to_g(g[j], rho[j][k], g[k].re as i128, -(g[k].im as i128)))
                .collect()
        })
        .collect()
}

fn mmul_cell(a: &Mat, b: &Mat, n: usize, j: usize, k: usize) -> G {
    let fast: Option<(i128, i128)> = (0..n).try_fold((0i128, 0i128), |(sr, si), l| {
        let (ar, ai) = (a[j][l].re as i128, a[j][l].im as i128);
        let (br, bi) = (b[l][k].re as i128, b[l][k].im as i128);
        let pr = (ar * br).checked_sub(ai * bi)?;
        let pi = (ar * bi).checked_add(ai * br)?;
        Some((sr.checked_add(pr)?, si.checked_add(pi)?))
    });
    match fast {
        Some((sr, si)) => g_from_i128(sr, si),
        None => {
            let (mut sr, mut si) = (BigInt::from(0), BigInt::from(0));
            for l in 0..n {
                let (ar, ai) = (BigInt::from(a[j][l].re), BigInt::from(a[j][l].im));
                let (br, bi) = (BigInt::from(b[l][k].re), BigInt::from(b[l][k].im));
                sr += &ar * &br - &ai * &bi;
                si += &ar * &bi + &ai * &br;
            }
            g_from_big(sr, si)
        }
    }
}

/// Lean `mmulG`.
pub fn mmul(a: &Mat, b: &Mat) -> Mat {
    let n = check_square(a);
    assert!(check_square(b) == n, "{BAD_DIM}");
    (0..n)
        .map(|j| (0..n).map(|k| mmul_cell(a, b, n, j, k)).collect())
        .collect()
}

/// Conjugate transpose.
pub fn adjoint(a: &Mat) -> Mat {
    let n = check_square(a);
    (0..n).map(|j| (0..n).map(|k| a[k][j].conj()).collect()).collect()
}

/// Lean `quadRe rho v = Re sum_jk conj(v_j) rho_jk v_k`.
pub fn quad_re(rho: &Mat, v: &[G]) -> i64 {
    let n = check_square(rho);
    assert!(v.len() == n, "{BAD_DIM}");
    let fast: Option<i128> = (0..n).try_fold(0i128, |acc_j, j| {
        (0..n).try_fold(acc_j, |acc, k| {
            let (term_re, _) =
                mul3_i128(rho[j][k], v[k], v[j].re as i128, -(v[j].im as i128))?;
            acc.checked_add(term_re)
        })
    });
    match fast {
        Some(total) => ck(i64::try_from(total).ok()),
        None => {
            let mut total = BigInt::from(0);
            for j in 0..n {
                for k in 0..n {
                    let (term_re, _) =
                        mul3_big(rho[j][k], v[k], v[j].re as i128, -(v[j].im as i128));
                    total += term_re;
                }
            }
            ck(i64::try_from(total).ok())
        }
    }
}

/// The phase list `{1, i, -1, -i}`.
pub fn mu4() -> Vec<G> {
    vec![G::new(1, 0), G::new(0, 1), G::new(-1, 0), G::new(0, -1)]
}

/// The phase list `{1, -1}`.
pub fn mu2() -> Vec<G> {
    vec![G::new(1, 0), G::new(-1, 0)]
}

/// Every phase vector of length `n` with entries in `list` (`|list|^n` of them).
pub fn phase_vectors(list: &[G], n: usize) -> Vec<Vec<G>> {
    let mut out = vec![Vec::new()];
    for _ in 0..n {
        let mut next = Vec::new();
        for v in &out {
            for t in list {
                let mut w = v.clone();
                w.push(*t);
                next.push(w);
            }
        }
        out = next;
    }
    out
}

/// The sum of `D rho D*` over every phase vector from `list`, and the count of terms.
pub fn phase_sum(list: &[G], rho: &Mat) -> (Mat, i64) {
    let n = check_square(rho);
    if n > 0 && list.len() > 1 {
        let exp = ck(u32::try_from(n).ok());
        let expected = (list.len() as u128)
            .checked_pow(exp)
            .and_then(|c| i64::try_from(c).ok());
        let _ = ck(expected);
    }
    let vectors = phase_vectors(list, n);
    let count = ck(i64::try_from(vectors.len()).ok());
    let mut acc = vec![vec![ZERO; n]; n];
    for j in 0..n {
        for k in 0..n {
            let fast: Option<(i128, i128)> =
                vectors.iter().try_fold((0i128, 0i128), |(sr, si), g| {
                    let (tr, ti) =
                        mul3_i128(g[j], rho[j][k], g[k].re as i128, -(g[k].im as i128))?;
                    Some((sr.checked_add(tr)?, si.checked_add(ti)?))
                });
            acc[j][k] = match fast {
                Some((sr, si)) => g_from_i128(sr, si),
                None => {
                    let (mut sr, mut si) = (BigInt::from(0), BigInt::from(0));
                    for g in &vectors {
                        let (tr, ti) =
                            mul3_big(g[j], rho[j][k], g[k].re as i128, -(g[k].im as i128));
                        sr += tr;
                        si += ti;
                    }
                    g_from_big(sr, si)
                }
            };
        }
    }
    (acc, count)
}

/// Lean `hadG`: the integer Hadamard `[[1,1],[1,-1]]`.
pub fn hadamard() -> Mat {
    vec![vec![ONE, ONE], vec![ONE, G::new(-1, 0)]]
}

/// Lean `adH rho = H rho H`.
pub fn ad_h(rho: &Mat) -> Mat {
    assert!(check_square(rho) == 2, "{BAD_DIM}");
    let h = hadamard();
    mmul(&mmul(&h, rho), &h)
}
