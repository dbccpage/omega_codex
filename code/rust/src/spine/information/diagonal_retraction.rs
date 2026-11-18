//! DER-12400. Diagonal retraction on matrices over the Gaussian integers.
//!
//! Lean module mirrored: `BornObserver.DiagonalRetraction`
//! (`lean4/BornObserver/DiagonalRetraction.lean`): `dephase`, `incl`, `cexp`, `sandwich`,
//! `dconj`, `quadRe`, `mmulG`, `hadG`, `adH`.
//!
//! Legacy source: new. The phase-sum identity it builds on is DER-263
//! (`WitnessedDifference.ShadowPhaseBlindDescent.phase_average_dephases`).
//!
//! Integers only (`i64`), no division and no floats: an average over `|G|^n` phases is kept
//! as a sum with its count beside it. A mechanised mirror on finite instances, not a proof.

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
        G::new(self.re + w.re, self.im + w.im)
    }
    pub fn mul(self, w: G) -> G {
        G::new(self.re * w.re - self.im * w.im, self.re * w.im + self.im * w.re)
    }
    pub fn conj(self) -> G {
        G::new(self.re, -self.im)
    }
    pub fn norm(self) -> i64 {
        self.re * self.re + self.im * self.im
    }
    pub fn scale(self, c: i64) -> G {
        G::new(c * self.re, c * self.im)
    }
}

/// Square matrix, row major.
pub type Mat = Vec<Vec<G>>;

/// Lean `dephase`: the diagonal.
pub fn dephase(rho: &Mat) -> Vec<G> {
    (0..rho.len()).map(|j| rho[j][j]).collect()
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
    let n = rho.len();
    (0..n).map(|j| (0..n).map(|k| a[j].mul(rho[j][k]).mul(b[k])).collect()).collect()
}

/// Lean `dconj g rho = D rho D*` for `D = diag(g)`.
pub fn dconj(g: &[G], rho: &Mat) -> Mat {
    let n = rho.len();
    (0..n).map(|j| (0..n).map(|k| g[j].mul(rho[j][k]).mul(g[k].conj())).collect()).collect()
}

/// Lean `mmulG`.
pub fn mmul(a: &Mat, b: &Mat) -> Mat {
    let n = a.len();
    (0..n)
        .map(|j| (0..n).map(|k| (0..n).fold(ZERO, |s, l| s.add(a[j][l].mul(b[l][k])))).collect())
        .collect()
}

/// Conjugate transpose.
pub fn adjoint(a: &Mat) -> Mat {
    let n = a.len();
    (0..n).map(|j| (0..n).map(|k| a[k][j].conj()).collect()).collect()
}

/// Lean `quadRe rho v = Re sum_jk conj(v_j) rho_jk v_k`.
pub fn quad_re(rho: &Mat, v: &[G]) -> i64 {
    let n = rho.len();
    let mut s = 0;
    for j in 0..n {
        for k in 0..n {
            s += v[j].conj().mul(rho[j][k]).mul(v[k]).re;
        }
    }
    s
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
    let n = rho.len();
    let mut acc: Mat = vec![vec![ZERO; n]; n];
    let mut count = 0;
    for g in phase_vectors(list, n) {
        let t = dconj(&g, rho);
        for j in 0..n {
            for k in 0..n {
                acc[j][k] = acc[j][k].add(t[j][k]);
            }
        }
        count += 1;
    }
    (acc, count)
}

/// Lean `hadG`: the integer Hadamard `[[1,1],[1,-1]]`.
pub fn hadamard() -> Mat {
    vec![vec![ONE, ONE], vec![ONE, G::new(-1, 0)]]
}

/// Lean `adH rho = H rho H`.
pub fn ad_h(rho: &Mat) -> Mat {
    let h = hadamard();
    mmul(&mmul(&h, rho), &h)
}
