// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Invariant Systems
// Ported to Rust from the Apache-2.0 Python `verify_global_certificate.py` (modified per Apache-2.0 License section 4(b)).
//! Independent verifier of the global-wall PSD certificate (the upper bound
//! `max_{|v|=1} f(v) <= W = (88+3*sqrt6)/100`).
//!
//! Q is LOADED, never rebuilt. The canonical triple is rebuilt from first
//! principles here so the verifier shares no construction code with the
//! certificate pipeline. This module hosts the triple + bidegree-(p,p) form
//! algebra + the RHS `G_hom*|v|^4`; the artifact loaders ([A]), the identity
//! ([B]), and the PSD checks ([C]) extend it in later tasks.

use std::collections::HashMap;
use std::io::Read;
use std::path::Path;

use serde::Deserialize;
use serde_json::value::RawValue;

use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::exact::cyclotomic::rq;
use crate::exact::f4::{Cf4, F4, F4_MULT};

/// Dimension of the lift / the certificate matrix Q.
pub const N_LIFT: usize = 441;

// --- the canonical triple, rebuilt over complex-F4 ------------------------

fn inv_s2() -> Cf4 {
    // 1/sqrt2 = sqrt2/2
    Cf4::new(
        F4::from_comps([rq(0, 1), rq(1, 2), rq(0, 1), rq(0, 1)]),
        F4::zero(),
    )
}
fn inv_s3() -> Cf4 {
    // 1/sqrt3 = sqrt3/3
    Cf4::new(
        F4::from_comps([rq(0, 1), rq(0, 1), rq(1, 3), rq(0, 1)]),
        F4::zero(),
    )
}
fn imag() -> Cf4 {
    Cf4::new(F4::zero(), F4::int(1, 0, 0, 0))
}
fn omega() -> Cf4 {
    // e^{2 pi i/3} = -1/2 + i sqrt3/2
    Cf4::new(
        F4::from_comps([rq(-1, 2), rq(0, 1), rq(0, 1), rq(0, 1)]),
        F4::from_comps([rq(0, 1), rq(0, 1), rq(1, 2), rq(0, 1)]),
    )
}
fn omega_pow(k: usize) -> Cf4 {
    let mut out = Cf4::one();
    for _ in 0..(k % 3) {
        out = out.mul(&omega());
    }
    out
}

/// The 18 columns (3 bases x 6) of the canonical triple `{Z2xZ3, X2xQ0, Y2xQ1}`,
/// each a list of 6 `Cf4` entries.
pub fn build_triple() -> Vec<Vec<Cf4>> {
    let one = Cf4::one();
    let zero = Cf4::zero();
    let is2 = inv_s2();
    let is3 = inv_s3();
    let neg1 = Cf4::new(F4::int(-1, 0, 0, 0), F4::zero());

    let z2 = vec![
        vec![one.clone(), zero.clone()],
        vec![zero.clone(), one.clone()],
    ];
    let x2 = vec![
        vec![is2.clone(), is2.clone()],
        vec![is2.clone(), neg1.mul(&is2)],
    ];
    let minus_i = neg1.mul(&imag());
    let y2 = vec![
        vec![is2.clone(), is2.clone()],
        vec![imag().mul(&is2), minus_i.mul(&is2)],
    ];
    let z3: Vec<Vec<Cf4>> = (0..3)
        .map(|j| {
            (0..3)
                .map(|m| if j == m { one.clone() } else { zero.clone() })
                .collect()
        })
        .collect();
    let q0: Vec<Vec<Cf4>> = (0..3)
        .map(|j| (0..3).map(|m| omega_pow(j * m).mul(&is3)).collect())
        .collect();
    let q1: Vec<Vec<Cf4>> = (0..3)
        .map(|j| (0..3).map(|m| omega_pow(j * j + m * j).mul(&is3)).collect())
        .collect();

    let bases: [(&Vec<Vec<Cf4>>, &Vec<Vec<Cf4>>); 3] = [(&z2, &z3), (&x2, &q0), (&y2, &q1)];
    let mut cols = Vec::new();
    for (b2, b3) in bases {
        for m2 in 0..2 {
            for m3 in 0..3 {
                let mut col = Vec::with_capacity(6);
                for j2 in 0..2 {
                    for j3 in 0..3 {
                        col.push(b2[j2][m2].mul(&b3[j3][m3]));
                    }
                }
                cols.push(col);
            }
        }
    }
    assert_eq!(cols.len(), 18);
    cols
}

/// `<u, w> = sum_i conj(u_i) w_i`.
fn inner(u: &[Cf4], w: &[Cf4]) -> Cf4 {
    let mut acc = Cf4::zero();
    for i in 0..6 {
        acc = acc.add(&u[i].conj().mul(&w[i]));
    }
    acc
}

/// Exact orthonormality of each basis + `|<a,b>|^2 = 1/6` across bases.
pub fn check_triple_is_mub(cols: &[Vec<Cf4>]) -> Result<(), String> {
    let one = Cf4::one();
    let zero = Cf4::zero();
    for b in 0..3 {
        for m in 0..6 {
            for mm in m..6 {
                let ip = inner(&cols[6 * b + m], &cols[6 * b + mm]);
                let want = if m == mm { &one } else { &zero };
                if &ip != want {
                    return Err(format!("orthonormality failed (basis {b}, {m},{mm})"));
                }
            }
        }
    }
    let sixth = F4::from_comps([rq(1, 6), rq(0, 1), rq(0, 1), rq(0, 1)]);
    for b1 in 0..3 {
        for b2 in (b1 + 1)..3 {
            for m in 0..6 {
                for mm in 0..6 {
                    let ip = inner(&cols[6 * b1 + m], &cols[6 * b2 + mm]);
                    let mod2 = ip.mul(&ip.conj());
                    if !mod2.im.is_zero() || mod2.re != sixth {
                        return Err(format!("unbiasedness failed (bases {b1},{b2}, {m},{mm})"));
                    }
                }
            }
        }
    }
    Ok(())
}

// --- bidegree-(p,p) forms on C^6 ------------------------------------------
// key (alpha, beta): sorted index tuples for the monomial v^alpha conj(v)^beta.

pub type Form = HashMap<(Vec<usize>, Vec<usize>), Cf4>;

pub fn form_mul(f: &Form, g: &Form) -> Form {
    let mut out: Form = HashMap::new();
    for ((a1, b1), c1) in f {
        for ((a2, b2), c2) in g {
            let mut a = a1.clone();
            a.extend_from_slice(a2);
            a.sort_unstable();
            let mut b = b1.clone();
            b.extend_from_slice(b2);
            b.sort_unstable();
            let prod = c1.mul(c2);
            let entry = out.entry((a, b)).or_insert_with(Cf4::zero);
            *entry = entry.add(&prod);
        }
    }
    out
}

pub fn form_add_inplace(f: &mut Form, g: &Form, scale: Option<&Cf4>) {
    for (key, c) in g {
        let v = match scale {
            Some(s) => s.mul(c),
            None => c.clone(),
        };
        let entry = f.entry(key.clone()).or_insert_with(Cf4::zero);
        *entry = entry.add(&v);
    }
}

/// `G_hom(v) * |v|^4` as a bidegree-(4,4) form, where
/// `G_hom(v) = sum_j (|<w_j,v>|^2 - |v|^2/6)^2 - c |v|^4`, `c = (4-sqrt6)/40`.
pub fn build_rhs_form(cols: &[Vec<Cf4>]) -> Form {
    let mut norm2: Form = HashMap::new();
    for i in 0..6 {
        norm2.insert((vec![i], vec![i]), Cf4::one()); // |v|^2
    }
    let n4 = form_mul(&norm2, &norm2); // |v|^4

    let mut g: Form = HashMap::new();
    for w in cols {
        let mut bj: Form = HashMap::new();
        for i in 0..6 {
            for k in 0..6 {
                let c = w[i].conj().mul(&w[k]);
                if !c.is_zero() {
                    bj.insert((vec![i], vec![k]), c);
                }
            }
        }
        for i in 0..6 {
            // - |v|^2 / 6
            let dec = Cf4::new(
                F4::from_comps([rq(-1, 6), rq(0, 1), rq(0, 1), rq(0, 1)]),
                F4::zero(),
            );
            let entry = bj.entry((vec![i], vec![i])).or_insert_with(Cf4::zero);
            *entry = entry.add(&dec);
        }
        let bj2 = form_mul(&bj, &bj);
        form_add_inplace(&mut g, &bj2, None);
    }
    // - c |v|^4,  c = (4 - sqrt6)/40 = 1/10 - sqrt6/40  -> minus_c = (-1/10, 0, 0, 1/40)
    let minus_c = Cf4::new(
        F4::from_comps([rq(-1, 10), rq(0, 1), rq(0, 1), rq(1, 40)]),
        F4::zero(),
    );
    form_add_inplace(&mut g, &n4, Some(&minus_c));

    form_mul(&g, &n4) // G_hom * |v|^4
}

// --- stored artifacts + [A] well-formedness -------------------------------

/// The stored exact certificate matrix Q over Q(sqrt2,sqrt3): upper-triangle
/// entries `(i, j, [c0,c1,c2,c3])` with one common positive integer denominator.
#[derive(Clone, Debug)]
pub struct QArtifact {
    pub n: usize,
    pub den: BigInt,
    pub tri: Vec<(usize, usize, [BigInt; 4])>,
}

impl QArtifact {
    /// [A] well-formedness: positive denominator; every stored entry is upper
    /// triangle, in range, unique, and non-zero.
    pub fn well_formed(&self) -> Result<(), String> {
        if self.den <= BigInt::zero() {
            return Err("denominator must be positive".into());
        }
        let mut seen = std::collections::HashSet::new();
        for (i, j, comps) in &self.tri {
            if !(*i <= *j && *j < self.n) {
                return Err(format!("index out of range ({i},{j})"));
            }
            if !seen.insert((*i, *j)) {
                return Err(format!("duplicate entry ({i},{j})"));
            }
            if comps.iter().all(|x| x.is_zero()) {
                return Err(format!("explicit zero entry ({i},{j})"));
            }
        }
        Ok(())
    }
}

/// The PSD witness: the congruence block W (`n` x 370 integers) and the 71 exact
/// kernel columns K (8 components each, over Q(sqrt2,...,sqrt30)) with per-column
/// positive denominators.
#[derive(Clone, Debug)]
pub struct PsdWitness {
    pub w: Vec<Vec<BigInt>>,
    pub k: Vec<Vec<[BigInt; 8]>>,
    pub dens: Vec<BigInt>,
}

impl PsdWitness {
    pub fn well_formed(&self, n: usize) -> Result<(), String> {
        if self.w.len() != n || self.w.iter().any(|r| r.len() != 370) {
            return Err("W shape".into());
        }
        if self.k.len() != n || self.k.iter().any(|r| r.len() != 71) {
            return Err("K shape".into());
        }
        if self.dens.len() != 71 || self.dens.iter().any(|d| *d <= BigInt::zero()) {
            return Err("kernel dens".into());
        }
        Ok(())
    }
}

// --- [B] identity: ztilde^T Q ztilde = G_hom*|v|^4 ------------------------

const LHS_SCALE: i64 = 4;

/// The 21 symmetric index pairs `(i,j)` (`i<=j`) labelling `s_p = v_i v_j`.
fn pairs21() -> Vec<(usize, usize)> {
    let mut v = Vec::with_capacity(21);
    for i in 0..6 {
        for j in i..6 {
            v.push((i, j));
        }
    }
    v
}

/// The 210 strictly-upper index pairs in `0..21`.
fn iu21() -> Vec<(usize, usize)> {
    let mut v = Vec::with_capacity(210);
    for i in 0..21 {
        for j in (i + 1)..21 {
            v.push((i, j));
        }
    }
    v
}

/// `ztilde_a` as a sparse combination `sum L_a[(p,q)] s_p conj(s_q)`:
///   `a < 21`:    `{(a,a): 1}`
///   `a = 21+k`:  `{(i,j): sqrt2/2, (j,i): sqrt2/2}`        `(i,j) = IU21[k]`
///   `a = 231+k`: `{(i,j): -i sqrt2/2, (j,i): +i sqrt2/2}`
fn build_ztilde_terms() -> Vec<Vec<(usize, usize, Cf4)>> {
    let half_s2_re = Cf4::new(
        F4::from_comps([rq(0, 1), rq(1, 2), rq(0, 1), rq(0, 1)]),
        F4::zero(),
    );
    let minus_i_half_s2 = Cf4::new(
        F4::zero(),
        F4::from_comps([rq(0, 1), rq(-1, 2), rq(0, 1), rq(0, 1)]),
    );
    let plus_i_half_s2 = Cf4::new(
        F4::zero(),
        F4::from_comps([rq(0, 1), rq(1, 2), rq(0, 1), rq(0, 1)]),
    );
    let mut terms: Vec<Vec<(usize, usize, Cf4)>> =
        (0..21).map(|a| vec![(a, a, Cf4::one())]).collect();
    let iu = iu21();
    for &(i, j) in &iu {
        terms.push(vec![(i, j, half_s2_re.clone()), (j, i, half_s2_re.clone())]);
    }
    for &(i, j) in &iu {
        terms.push(vec![
            (i, j, minus_i_half_s2.clone()),
            (j, i, plus_i_half_s2.clone()),
        ]);
    }
    assert_eq!(terms.len(), N_LIFT);
    terms
}

/// Expand `sum_{a,b} Q_ab ztilde_a ztilde_b` on the monomial basis. Returns
/// `{(alpha, beta): [re0..3, im0..3] BigInts}`; the true coefficient is
/// `ints / (LHS_SCALE * den)`.
pub fn build_lhs_form(qa: &QArtifact) -> HashMap<(Vec<usize>, Vec<usize>), [BigInt; 8]> {
    let terms = build_ztilde_terms();
    let pairs = pairs21();
    let e2: Vec<usize> = pairs
        .iter()
        .map(|&(i, j)| if i == j { 0 } else { 1 })
        .collect();
    let mut out: HashMap<(Vec<usize>, Vec<usize>), [BigInt; 8]> = HashMap::new();
    for (a, b, comps) in &qa.tri {
        let mult: i64 = if a == b { 1 } else { 2 }; // Q symmetric
        for (p, q, ca) in &terms[*a] {
            for (r, t, cb) in &terms[*b] {
                let w = ca.mul(cb);
                let e = e2[*p] + e2[*r] + e2[*q] + e2[*t];
                // weight scale sq = sqrt2^e * mult * LHS_SCALE, as an F4 element
                let mut sq_arr: [BigRational; 4] = std::array::from_fn(|_| BigRational::zero());
                let val = (BigInt::one() << (e / 2)) * BigInt::from(mult * LHS_SCALE);
                sq_arr[e % 2] = BigRational::from_integer(val);
                let sq = F4::from_comps(sq_arr);
                let wre = if !w.re.is_zero() {
                    Some(w.re.mul(&sq))
                } else {
                    None
                };
                let wim = if !w.im.is_zero() {
                    Some(w.im.mul(&sq))
                } else {
                    None
                };
                let mut alpha = vec![pairs[*p].0, pairs[*p].1, pairs[*r].0, pairs[*r].1];
                alpha.sort_unstable();
                let mut beta = vec![pairs[*q].0, pairs[*q].1, pairs[*t].0, pairs[*t].1];
                beta.sort_unstable();
                let acc = out
                    .entry((alpha, beta))
                    .or_insert_with(|| std::array::from_fn(|_| BigInt::zero()));
                for (wpart, off) in [(&wre, 0usize), (&wim, 4usize)] {
                    if let Some(wp) = wpart {
                        for cw in 0..4 {
                            let x = &wp.0[cw];
                            if x.is_zero() {
                                continue;
                            }
                            assert!(x.is_integer(), "[B] weight scale broken (non-integer)");
                            let xi = x.to_integer();
                            for cq in 0..4 {
                                let nq = &comps[cq];
                                if !nq.is_zero() {
                                    let (k, m) = F4_MULT[cq][cw];
                                    acc[off + k] += nq * &xi * BigInt::from(m);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

/// Exact coefficient-by-coefficient comparison: LHS ints over `LHS_SCALE*den`
/// vs RHS `Cf4` rationals. Returns the number of monomials compared, or the
/// first mismatch.
pub fn check_identity(
    lhs: &HashMap<(Vec<usize>, Vec<usize>), [BigInt; 8]>,
    rhs: &Form,
    den: &BigInt,
) -> Result<usize, String> {
    let den_l = den * BigInt::from(LHS_SCALE);
    let mut keys: std::collections::HashSet<&(Vec<usize>, Vec<usize>)> =
        std::collections::HashSet::new();
    keys.extend(lhs.keys());
    keys.extend(rhs.keys());
    let zero8: [BigInt; 8] = std::array::from_fn(|_| BigInt::zero());
    for key in &keys {
        let li = lhs.get(*key).unwrap_or(&zero8);
        let rvals: [BigRational; 8] = match rhs.get(*key) {
            Some(rc) => std::array::from_fn(|c| {
                if c < 4 {
                    rc.re.0[c].clone()
                } else {
                    rc.im.0[c - 4].clone()
                }
            }),
            None => std::array::from_fn(|_| BigRational::zero()),
        };
        for c in 0..8 {
            let rv = &rvals[c];
            // li[c]/den_l == rv  <=>  li[c]*rv.den == rv.num*den_l
            if &li[c] * rv.denom() != rv.numer() * &den_l {
                return Err(format!(
                    "identity coefficient mismatch at {key:?} component {c}"
                ));
            }
        }
    }
    Ok(keys.len())
}

// --- [C] PSD: packed big-integer linear algebra --------------------------
// The 4 F4 components of each Q entry are packed into one integer
//   P = n0 + n1*2^sh + n2*2^(2 sh) + n3*2^(3 sh)
// recovered by balanced base-2^sh digit extraction (exact integer arithmetic,
// laid out to cut per-element overhead).

fn pack4(comps: &[BigInt; 4], sh: usize) -> BigInt {
    &comps[0] + (&comps[1] << sh) + (&comps[2] << (2 * sh)) + (&comps[3] << (3 * sh))
}

fn unpack4(x: &BigInt, sh: usize) -> [BigInt; 4] {
    let base = BigInt::one() << sh;
    let half = BigInt::one() << (sh - 1);
    let mut x = x.clone();
    let mut out: [BigInt; 4] = std::array::from_fn(|_| BigInt::zero());
    for slot in out.iter_mut().take(3) {
        let mut r = ((&x % &base) + &base) % &base; // [0, base)
        if r >= half {
            r -= &base; // balance into [-half, half)
        }
        x = (&x - &r) / &base;
        *slot = r;
    }
    assert!(x.abs() < half, "unpack4 overflow (digit too large)");
    out[3] = x;
    out
}

/// Dense N_LIFT x N_LIFT packed Q (symmetric).
pub fn build_packed_q(qa: &QArtifact, sh: usize) -> Vec<Vec<BigInt>> {
    let n = qa.n;
    let mut rows: Vec<Vec<BigInt>> = (0..n)
        .map(|_| (0..n).map(|_| BigInt::zero()).collect())
        .collect();
    for (i, j, comps) in &qa.tri {
        let v = pack4(comps, sh);
        rows[*j][*i] = v.clone();
        rows[*i][*j] = v;
    }
    rows
}

fn arr_to_rat(a: &[BigInt; 4]) -> [BigRational; 4] {
    std::array::from_fn(|i| BigRational::from_integer(a[i].clone()))
}

/// [C1] `Q K = 0` exactly for every stored kernel column.
pub fn check_kernel(
    prows: &[Vec<BigInt>],
    kmat: &[Vec<[BigInt; 8]>],
    sh: usize,
) -> Result<(), String> {
    let n = N_LIFT;
    for col in 0..71 {
        let mut acc: Vec<[BigInt; 8]> = (0..n)
            .map(|_| std::array::from_fn(|_| BigInt::zero()))
            .collect();
        for half in 0..2 {
            for cj in 0..4 {
                let kvec: Vec<BigInt> = (0..n)
                    .map(|b| kmat[b][col][4 * half + cj].clone())
                    .collect();
                if kvec.iter().all(|x| x.is_zero()) {
                    continue;
                }
                for a in 0..n {
                    let mut dot = BigInt::zero();
                    for b in 0..n {
                        if !prows[a][b].is_zero() && !kvec[b].is_zero() {
                            dot += &prows[a][b] * &kvec[b];
                        }
                    }
                    if !dot.is_zero() {
                        let digits = unpack4(&dot, sh);
                        for cq in 0..4 {
                            if !digits[cq].is_zero() {
                                let (k, m) = F4_MULT[cq][cj];
                                acc[a][4 * half + k] += &digits[cq] * BigInt::from(m);
                            }
                        }
                    }
                }
            }
        }
        for (a, row) in acc.iter().enumerate() {
            if row.iter().any(|x| !x.is_zero()) {
                return Err(format!("Q K != 0 (kernel column {col}, row {a})"));
            }
        }
    }
    Ok(())
}

/// [C2] `S = W^T Q W` exactly: symmetric, strict positive diagonal, strict
/// diagonal dominance via exact `F4` sign. Returns the worst (margin, diag, row).
pub fn compute_s_and_gershgorin(
    prows: &[Vec<BigInt>],
    wmat: &[Vec<BigInt>],
    sh: usize,
) -> Result<(F4, F4, usize), String> {
    let n = N_LIFT;
    let wcols: Vec<Vec<BigInt>> = (0..370)
        .map(|j| (0..n).map(|b| wmat[b][j].clone()).collect())
        .collect();
    let mut s_mat: Vec<Vec<[BigInt; 4]>> = (0..370)
        .map(|_| {
            (0..370)
                .map(|_| std::array::from_fn(|_| BigInt::zero()))
                .collect()
        })
        .collect();
    for j in 0..370 {
        let wj = &wcols[j];
        let tcol: Vec<BigInt> = (0..n)
            .map(|a| {
                let mut s = BigInt::zero();
                for b in 0..n {
                    if !prows[a][b].is_zero() && !wj[b].is_zero() {
                        s += &prows[a][b] * &wj[b];
                    }
                }
                s
            })
            .collect();
        for i in 0..370 {
            let mut sp = BigInt::zero();
            for a in 0..n {
                if !wcols[i][a].is_zero() && !tcol[a].is_zero() {
                    sp += &wcols[i][a] * &tcol[a];
                }
            }
            s_mat[i][j] = unpack4(&sp, sh);
        }
    }
    for i in 0..370 {
        for j in (i + 1)..370 {
            if s_mat[i][j] != s_mat[j][i] {
                return Err(format!("S not symmetric ({i},{j})"));
            }
        }
    }
    let mut worst: Option<(F4, F4, usize)> = None;
    for i in 0..370 {
        let diag = F4::from_comps(arr_to_rat(&s_mat[i][i]));
        if diag.sign() != 1 {
            return Err(format!("diagonal not positive (row {i})"));
        }
        let mut row_abs = [
            BigInt::zero(),
            BigInt::zero(),
            BigInt::zero(),
            BigInt::zero(),
        ];
        for j in 0..370 {
            if j == i {
                continue;
            }
            let sgn = F4::from_comps(arr_to_rat(&s_mat[i][j])).sign();
            if sgn != 0 {
                for c in 0..4 {
                    row_abs[c] += &s_mat[i][j][c] * BigInt::from(sgn as i64);
                }
            }
        }
        let margin_comps: [BigInt; 4] = std::array::from_fn(|c| &s_mat[i][i][c] - &row_abs[c]);
        let margin = F4::from_comps(arr_to_rat(&margin_comps));
        if margin.sign() != 1 {
            return Err(format!("diagonal dominance fails (row {i})"));
        }
        let is_new_worst = match &worst {
            None => true,
            // margin/diag < wm/wd  <=>  sign(margin*wd - wm*diag) == -1
            Some((wm, wd, _)) => margin.mul(wd).sub(&wm.mul(&diag)).sign() == -1,
        };
        if is_new_worst {
            worst = Some((margin, diag, i));
        }
    }
    worst.ok_or_else(|| "S has no rows".to_string())
}

// --- [C3] det([W | K]) != 0 via an embedding into F_p --------------------

fn mod_u64(x: &BigInt, p: u64) -> u64 {
    let mut r = x % BigInt::from(p);
    if r.sign() == Sign::Minus {
        r += BigInt::from(p);
    }
    r.to_u64().expect("residue fits u64")
}

fn mulmod(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % p as u128) as u64
}

fn powmod(a: u64, mut e: u64, p: u64) -> u64 {
    let mut r: u64 = 1;
    let mut a = a % p;
    while e > 0 {
        if e & 1 == 1 {
            r = mulmod(r, a, p);
        }
        a = mulmod(a, a, p);
        e >>= 1;
    }
    r
}

fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    for q in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n % q == 0 {
            return n == q;
        }
    }
    let mut d = n - 1;
    let mut s = 0u32;
    while d % 2 == 0 {
        d /= 2;
        s += 1;
    }
    'witness: for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut x = powmod(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        for _ in 0..(s - 1) {
            x = mulmod(x, x, n);
            if x == n - 1 {
                continue 'witness;
            }
        }
        return false;
    }
    true
}

/// Primes `p == -1 (mod 120)`: then 2, 3, 5 are quadratic residues and
/// `p == 3 (mod 4)`, so `sqrt(a) = a^((p+1)/4) mod p`.
fn embedding_primes(count: usize, below: u64) -> Vec<u64> {
    let mut out = Vec::new();
    let mut n = below - (below % 120) - 1;
    while out.len() < count && n > 120 {
        if is_prime(n) {
            out.push(n);
        }
        n -= 120;
    }
    out
}

/// Forward elimination mod p; returns true iff the matrix is full rank
/// (no zero pivot encountered), i.e. `det != 0 mod p`.
fn gauss_full_rank_mod_p(mut rows: Vec<Vec<u64>>, p: u64) -> bool {
    let n = rows.len();
    for c in 0..n {
        let piv = (c..n).find(|&r| rows[r][c] != 0);
        let piv = match piv {
            Some(r) => r,
            None => return false,
        };
        if piv != c {
            rows.swap(piv, c);
        }
        let inv = powmod(rows[c][c], p - 2, p);
        for x in rows[c].iter_mut() {
            *x = mulmod(*x, inv, p);
        }
        for r in (c + 1)..n {
            let f = rows[r][c];
            if f != 0 {
                for cc in 0..n {
                    let sub = mulmod(f, rows[c][cc], p);
                    rows[r][cc] = (rows[r][cc] + p - sub) % p;
                }
            }
        }
    }
    true
}

/// `det([W | K]) != 0` over R, via Gaussian elimination on the 441x441 matrix
/// embedded into F_p (kernel entries `sum c_i basis_i` with `basis = sqrt`s).
pub fn det_nonzero_mod_p(
    wmat: &[Vec<BigInt>],
    kmat: &[Vec<[BigInt; 8]>],
    dens: &[BigInt],
    p: u64,
) -> bool {
    let exp = (p + 1) / 4;
    let (r2, r3, r5) = (powmod(2, exp, p), powmod(3, exp, p), powmod(5, exp, p));
    debug_assert!(
        mulmod(r2, r2, p) == 2 % p && mulmod(r3, r3, p) == 3 % p && mulmod(r5, r5, p) == 5 % p
    );
    // basis 1, sqrt2, sqrt3, sqrt6, sqrt5, sqrt10, sqrt15, sqrt30
    let base4 = [1u64, r2, r3, mulmod(r2, r3, p)];
    let mut bas = [0u64; 8];
    for i in 0..4 {
        bas[i] = base4[i];
        bas[i + 4] = mulmod(base4[i], r5, p);
    }
    let n = N_LIFT;
    let mut rows: Vec<Vec<u64>> = Vec::with_capacity(n);
    for b in 0..n {
        let mut row: Vec<u64> = wmat[b].iter().map(|x| mod_u64(x, p)).collect();
        for col in 0..71 {
            let dp = mod_u64(&dens[col], p);
            if dp == 0 {
                return false; // kernel denominator not invertible mod p
            }
            let mut v: u128 = 0;
            for cj in 0..8 {
                v += mod_u64(&kmat[b][col][cj], p) as u128 * bas[cj] as u128;
            }
            let v = (v % p as u128) as u64;
            row.push(mulmod(v, powmod(dp, p - 2, p), p));
        }
        rows.push(row);
    }
    gauss_full_rank_mod_p(rows, p)
}

// --- artifact loading (real JSON / .gz) + verifier entrypoint -------------

fn read_maybe_gz(path: &Path) -> Result<String, String> {
    if path.exists() {
        return std::fs::read_to_string(path).map_err(|e| e.to_string());
    }
    let gz = std::path::PathBuf::from(format!("{}.gz", path.display()));
    let f = std::fs::File::open(&gz).map_err(|e| format!("open {}: {e}", gz.display()))?;
    let mut s = String::new();
    flate2::read::GzDecoder::new(f)
        .read_to_string(&mut s)
        .map_err(|e| format!("gunzip {}: {e}", gz.display()))?;
    Ok(s)
}

fn raw_bigint(rv: &Box<RawValue>) -> Result<BigInt, String> {
    rv.get()
        .trim()
        .parse::<BigInt>()
        .map_err(|e| format!("bigint parse: {e}"))
}
fn raw_usize(rv: &RawValue) -> Result<usize, String> {
    rv.get()
        .trim()
        .parse::<usize>()
        .map_err(|e| format!("usize parse: {e}"))
}
fn bitlen(x: &BigInt) -> usize {
    x.bits() as usize
}

pub fn load_q_artifact(path: &Path) -> Result<QArtifact, String> {
    #[derive(Deserialize)]
    struct QJson {
        field: String,
        basis: Vec<String>,
        n: usize,
        denominator: String,
        entries: Vec<Vec<Box<RawValue>>>,
    }
    let text = read_maybe_gz(path)?;
    let qj: QJson = serde_json::from_str(&text).map_err(|e| e.to_string())?;
    if qj.field != "Q(sqrt2,sqrt3)" {
        return Err("unexpected field".into());
    }
    let basis: Vec<&str> = qj.basis.iter().map(|s| s.as_str()).collect();
    if basis != ["1", "sqrt2", "sqrt3", "sqrt6"] {
        return Err("basis order".into());
    }
    if qj.n != N_LIFT {
        return Err("dimension".into());
    }
    let den: BigInt = qj
        .denominator
        .trim()
        .parse()
        .map_err(|e| format!("den: {e}"))?;
    let mut tri = Vec::with_capacity(qj.entries.len());
    for e in &qj.entries {
        if e.len() != 6 {
            return Err("entry arity".into());
        }
        let i = raw_usize(&e[0])?;
        let j = raw_usize(&e[1])?;
        let comps = [
            raw_bigint(&e[2])?,
            raw_bigint(&e[3])?,
            raw_bigint(&e[4])?,
            raw_bigint(&e[5])?,
        ];
        tri.push((i, j, comps));
    }
    let qa = QArtifact { n: qj.n, den, tri };
    qa.well_formed()?;
    Ok(qa)
}

pub fn load_psd_witness(path: &Path) -> Result<PsdWitness, String> {
    #[derive(Deserialize)]
    struct WBlock {
        entries: Vec<Vec<Box<RawValue>>>,
    }
    #[derive(Deserialize)]
    struct KBlock {
        columns: Vec<Vec<Vec<Box<RawValue>>>>,
        dens: Vec<Box<RawValue>>,
        basis: Vec<String>,
    }
    #[derive(Deserialize)]
    struct PwJson {
        #[serde(rename = "W")]
        w: WBlock,
        kernel: KBlock,
    }
    let text = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
    let pj: PwJson = serde_json::from_str(&text).map_err(|e| e.to_string())?;
    let kbasis: Vec<&str> = pj.kernel.basis.iter().map(|s| s.as_str()).collect();
    if kbasis
        != [
            "1", "sqrt2", "sqrt3", "sqrt6", "sqrt5", "sqrt10", "sqrt15", "sqrt30",
        ]
    {
        return Err("kernel basis".into());
    }
    let mut w = Vec::with_capacity(pj.w.entries.len());
    for row in &pj.w.entries {
        let r: Result<Vec<BigInt>, String> = row.iter().map(raw_bigint).collect();
        w.push(r?);
    }
    let mut k = Vec::with_capacity(pj.kernel.columns.len());
    for row in &pj.kernel.columns {
        let mut krow = Vec::with_capacity(row.len());
        for col in row {
            if col.len() != 8 {
                return Err("kernel component count".into());
            }
            let mut arr: [BigInt; 8] = std::array::from_fn(|_| BigInt::zero());
            for (ci, rv) in col.iter().enumerate() {
                arr[ci] = raw_bigint(rv)?;
            }
            krow.push(arr);
        }
        k.push(krow);
    }
    let dens: Result<Vec<BigInt>, String> = pj.kernel.dens.iter().map(raw_bigint).collect();
    let pw = PsdWitness { w, k, dens: dens? };
    pw.well_formed(N_LIFT)?;
    Ok(pw)
}

/// Result of a successful certificate verification.
#[derive(Debug)]
pub struct Verdict {
    pub q_entries: usize,
    pub identity_monomials: usize,
    pub det_prime: u64,
}

/// Run the full independent verification (`[A]` -> `[B]` -> `[C]`) against the
/// evidence directory; on success this proves `max_{|v|=1} f(v) <= W`.
pub fn verify_global_certificate(evidence_dir: &Path) -> Result<Verdict, String> {
    // [A]
    let qa = load_q_artifact(&evidence_dir.join("global-wall-certificate-Q-exact.json"))?;
    let pw = load_psd_witness(&evidence_dir.join("global-wall-certificate-psd-witness.json"))?;

    // [B] identity ztilde^T Q ztilde = G_hom |v|^4
    let cols = build_triple();
    check_triple_is_mub(&cols)?;
    let rhs = build_rhs_form(&cols);
    let lhs = build_lhs_form(&qa);
    let identity_monomials = check_identity(&lhs, &rhs, &qa.den)?;
    drop(lhs);
    drop(rhs);

    // [C] exact PSD
    let max_comp = qa
        .tri
        .iter()
        .flat_map(|(_, _, c)| c.iter())
        .map(bitlen)
        .max()
        .unwrap_or(1);
    let w_bits = pw.w.iter().flatten().map(bitlen).max().unwrap_or(1);
    let k_bits =
        pw.k.iter()
            .flatten()
            .flatten()
            .map(bitlen)
            .max()
            .unwrap_or(1);
    let sh = max_comp + 2 * w_bits.max(k_bits) + 2 * 9 + 8;
    let prows = build_packed_q(&qa, sh);
    check_kernel(&prows, &pw.k, sh)?;
    let _gershgorin = compute_s_and_gershgorin(&prows, &pw.w, sh)?;

    let mut det_prime = 0u64;
    for p in embedding_primes(8, 1 << 26) {
        if det_nonzero_mod_p(&pw.w, &pw.k, &pw.dens, p) {
            det_prime = p;
            break;
        }
    }
    if det_prime == 0 {
        return Err("det [W|K] vanished mod 8 embedding primes".into());
    }

    Ok(Verdict {
        q_entries: qa.tri.len(),
        identity_monomials,
        det_prime,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn triple_is_mub_over_f4() {
        let cols = build_triple();
        assert_eq!(cols.len(), 18);
        check_triple_is_mub(&cols).expect("canonical triple is an exact MUB");
    }

    #[test]
    fn rhs_form_is_bidegree_4_4() {
        let cols = build_triple();
        let rhs = build_rhs_form(&cols);
        assert!(!rhs.is_empty(), "RHS form should have monomials");
        for (alpha, beta) in rhs.keys() {
            assert_eq!(alpha.len(), 4, "RHS must be bidegree (4,4) in v");
            assert_eq!(beta.len(), 4, "RHS must be bidegree (4,4) in conj(v)");
        }
    }

    fn bi(n: i64) -> BigInt {
        BigInt::from(n)
    }
    fn z8() -> [BigInt; 8] {
        std::array::from_fn(|_| BigInt::zero())
    }
    fn synthetic_q() -> QArtifact {
        QArtifact {
            n: 3,
            den: bi(1),
            tri: vec![
                (0, 0, [bi(1), bi(0), bi(0), bi(0)]),
                (0, 2, [bi(0), bi(1), bi(0), bi(0)]),
                (1, 1, [bi(2), bi(0), bi(0), bi(0)]),
            ],
        }
    }

    #[test]
    fn well_formed_accepts_synthetic_q() {
        assert!(synthetic_q().well_formed().is_ok());
    }

    #[test]
    fn well_formed_rejects_duplicate_entry() {
        let mut q = synthetic_q();
        q.tri.push((0, 0, [bi(5), bi(0), bi(0), bi(0)]));
        assert!(q.well_formed().is_err());
    }

    #[test]
    fn well_formed_rejects_out_of_range_zero_and_bad_den() {
        let mut q = synthetic_q();
        q.tri.push((1, 9, [bi(1), bi(0), bi(0), bi(0)]));
        assert!(q.well_formed().is_err(), "out-of-range index");

        let mut q2 = synthetic_q();
        q2.tri.push((2, 2, [bi(0), bi(0), bi(0), bi(0)]));
        assert!(q2.well_formed().is_err(), "explicit zero entry");

        let mut q3 = synthetic_q();
        q3.den = bi(0);
        assert!(q3.well_formed().is_err(), "non-positive denominator");
    }

    #[test]
    fn psd_witness_shape_check() {
        let pw = PsdWitness {
            w: vec![vec![bi(0); 370]; 3],
            k: vec![vec![z8(); 71]; 3],
            dens: vec![bi(1); 71],
        };
        assert!(pw.well_formed(3).is_ok());
        let mut bad = pw.clone();
        bad.w = vec![vec![bi(0); 5]; 3];
        assert!(bad.well_formed(3).is_err());
    }

    #[test]
    fn check_identity_accepts_equal_and_rejects_perturbed() {
        let key = (vec![0, 0, 0, 0], vec![0, 0, 0, 0]);
        let mut lhs: HashMap<(Vec<usize>, Vec<usize>), [BigInt; 8]> = HashMap::new();
        let mut arr: [BigInt; 8] = std::array::from_fn(|_| BigInt::zero());
        arr[0] = bi(4); // 4 / (LHS_SCALE*den = 4*1) = 1
        lhs.insert(key.clone(), arr);
        let mut rhs: Form = HashMap::new();
        rhs.insert(key.clone(), Cf4::new(F4::int(1, 0, 0, 0), F4::zero())); // value 1
        assert!(check_identity(&lhs, &rhs, &bi(1)).is_ok());

        let mut rhs2 = rhs.clone();
        rhs2.insert(key.clone(), Cf4::new(F4::int(2, 0, 0, 0), F4::zero())); // value 2 != 1
        assert!(check_identity(&lhs, &rhs2, &bi(1)).is_err());
    }

    #[test]
    fn build_lhs_form_is_bidegree_4_4() {
        let qa = QArtifact {
            n: N_LIFT,
            den: bi(1),
            tri: vec![(0, 0, [bi(1), bi(0), bi(0), bi(0)])],
        };
        let lhs = build_lhs_form(&qa);
        assert!(!lhs.is_empty());
        for (alpha, beta) in lhs.keys() {
            assert_eq!(alpha.len(), 4);
            assert_eq!(beta.len(), 4);
        }
    }

    #[test]
    fn pack_unpack_roundtrip() {
        let sh = 40;
        for comps in [
            [bi(1), bi(0), bi(0), bi(0)],
            [bi(3), bi(-5), bi(7), bi(-2)],
            [bi(-100), bi(100), bi(-1), bi(999)],
        ] {
            let packed = pack4(&comps, sh);
            assert_eq!(unpack4(&packed, sh), comps);
        }
    }

    #[test]
    fn is_prime_basic() {
        assert!(is_prime(2) && is_prime(3) && is_prime(97) && is_prime(7919));
        assert!(!is_prime(1) && !is_prime(4) && !is_prime(7917));
    }

    #[test]
    fn embedding_primes_are_minus1_mod_120() {
        let ps = embedding_primes(8, 1 << 26);
        assert_eq!(ps.len(), 8);
        for p in ps {
            assert!(is_prime(p));
            assert_eq!(p % 120, 119); // p == -1 (mod 120)
        }
    }

    #[test]
    fn gauss_full_rank_toy() {
        // [[1,2],[3,4]] over F7: det = -2 = 5 != 0 -> full rank
        assert!(gauss_full_rank_mod_p(vec![vec![1, 2], vec![3, 4]], 7));
        // [[1,2],[2,4]] singular -> not full rank
        assert!(!gauss_full_rank_mod_p(vec![vec![1, 2], vec![2, 4]], 7));
    }

    #[test]
    #[ignore = "loads the real ~86MB Q; place it in public-export/evidence/ or run the CLI against research/published"]
    fn real_d6_certificate() {
        let evdir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("public-export/evidence");
        let present = evdir.join("global-wall-certificate-Q-exact.json").exists()
            || evdir
                .join("global-wall-certificate-Q-exact.json.gz")
                .exists();
        if !present {
            eprintln!("real Q absent from crate evidence dir (gitignored); skipping");
            return;
        }
        let v = verify_global_certificate(&evdir).expect("real d6 certificate verifies");
        assert_eq!(v.det_prime % 120, 119);
    }
}
