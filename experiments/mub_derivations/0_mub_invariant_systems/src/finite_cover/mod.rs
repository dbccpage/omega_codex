// SPDX-License-Identifier: Apache-2.0
//! Exact finite-cover exclusion certificates for a fourth mutually unbiased
//! vector in dimension six.
//!
//! # What this computes
//!
//! Fix a mutually unbiased (MU) triple of orthonormal bases of `C^6` whose first
//! basis is the standard basis. Write the `18` basis vectors as `{e_i}` and, for
//! a candidate unit vector `v`, set
//!
//! ```text
//! w_i(v) = |<e_i, v>|^2 - 1/6,      S(v) = sum_i w_i(v)^2.
//! ```
//!
//! `v` extends the triple to a fourth MU basis vector exactly when `S(v) = 0`.
//! So a region of candidates contains no fourth MU vector as soon as we can
//! certify `S > 0` throughout it.
//!
//! Being unbiased to the standard basis pins every modulus, `|v_k|^2 = 1/6`, so
//! the candidate set is a torus; fixing the global phase (`v_0 = 1/sqrt6`, real
//! and positive) leaves a compact 5-torus. We enclose a region of that torus in
//! a box of exact rational intervals, bound `S` from below by interval
//! arithmetic over `Q(zeta_24)`, and branch-and-bound: a box with `S.lo > 0` is
//! *certified* (it holds no fourth MU vector), a box whose moduli cannot reach
//! `1/6` is *off-torus* (vacuous), and anything else is split.
//!
//! # Soundness
//!
//! Every bound is exact: interval endpoints are `BigRational`, the only
//! irrationals (`sqrt2, sqrt3, sqrt6`) enter through certified rational
//! enclosures, all rounding is outward, and the decision is the rational
//! comparison `S.lo > 0`. No floating point takes part in a certificate.
//!
//! # Scope (what a certificate does and does not say)
//!
//! A completed cover of a region is a *local, vector-level* statement: no fourth
//! mutually unbiased **vector** exists for **that fixed triple** within the
//! covered region. It is not a statement about a fourth mutually unbiased
//! **basis**, not a statement about other triples, and **not** a claim that
//! `MUB(6) = 3` — that question is open and nothing here bears on it.

pub mod enclosure;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde::Serialize;

use crate::exact::cyclotomic::{icyc, omega as cyc_omega, ri, rq, sqrt2, sqrt3, Cyc};
use crate::exact::interval::Interval;
use enclosure::{
    cyc_re_im, ival_excludes, ival_point, ival_round_out, ival_sq, ival_width, Radicals,
};

/// Dimension.
pub const D: usize = 6;
/// Number of basis vectors in a triple (`3 * 6`).
pub const N_VECTORS: usize = 18;

/// A box of candidate vectors: `[x_0, y_0, ..., x_5, y_5]` with `v_k = x_k + i y_k`.
pub type VectorBox = Vec<Interval>;

fn one_sixth() -> BigRational {
    BigRational::new(BigInt::one(), BigInt::from(6))
}

/// `1/sqrt2` as an exact field element.
fn inv_sqrt2() -> Cyc {
    sqrt2().mul_rat(&rq(1, 2))
}

/// `1/sqrt3` as an exact field element.
fn inv_sqrt3() -> Cyc {
    sqrt3().mul_rat(&rq(1, 3))
}

/// Columns of the qubit `X` eigenbasis: `(1, (-1)^s)/sqrt2`.
fn qubit_x(s: usize) -> [Cyc; 2] {
    let h = inv_sqrt2();
    let sign = if s == 0 { ri(1) } else { ri(-1) };
    [h.clone(), h.mul_rat(&sign)]
}

/// Columns of the qubit `Y` eigenbasis: `(1, (-1)^s i)/sqrt2`.
fn qubit_y(s: usize) -> [Cyc; 2] {
    let h = inv_sqrt2();
    let sign = if s == 0 { ri(1) } else { ri(-1) };
    [h.clone(), h.mul(&icyc()).mul_rat(&sign)]
}

/// Column `j` of the qutrit basis `Q_a`: components `(1/sqrt3) w^{a k^2 + j k}`,
/// `w = e^{2 pi i / 3}`.
fn qutrit(a: usize, j: usize) -> [Cyc; 3] {
    let h = inv_sqrt3();
    let w = cyc_omega();
    std::array::from_fn(|k| {
        let e = (a * k * k + j * k) % 3;
        let mut acc = h.clone();
        for _ in 0..e {
            acc = acc.mul(&w);
        }
        acc
    })
}

/// The canonical MU triple `{Z2 x Z3, X2 x Q0, Y2 x Q1}` of `C^6`, indexed
/// `i = 3a + k` (`a` the qubit index, `k` the qutrit index). Basis 0 is the
/// standard basis, which is what pins the candidate moduli to `1/6`.
pub fn canonical_triple() -> Vec<Vec<Vec<Cyc>>> {
    let mut bases: Vec<Vec<Vec<Cyc>>> = Vec::with_capacity(3);

    // B1: standard basis.
    let mut b1 = Vec::with_capacity(D);
    for i in 0..D {
        let mut col = vec![Cyc::zero(); D];
        col[i] = Cyc::rat(ri(1));
        b1.push(col);
    }
    bases.push(b1);

    // B2 = X2 (x) Q0, B3 = Y2 (x) Q1.
    for (which, a) in [(0usize, 0usize), (1, 1)] {
        let mut basis = Vec::with_capacity(D);
        for s in 0..2 {
            let qb = if which == 0 { qubit_x(s) } else { qubit_y(s) };
            for j in 0..3 {
                let qt = qutrit(a, j);
                let mut col = Vec::with_capacity(D);
                for ai in 0..2 {
                    for k in 0..3 {
                        col.push(qb[ai].mul(&qt[k]));
                    }
                }
                let _ = &col[0];
                basis.push(col);
            }
        }
        bases.push(basis);
    }
    bases
}

fn inner(u: &[Cyc], v: &[Cyc]) -> Cyc {
    let mut acc = Cyc::zero();
    for (a, b) in u.iter().zip(v.iter()) {
        acc = acc.add(&a.conj().mul(b));
    }
    acc
}

fn abs_sq(z: &Cyc) -> Cyc {
    z.mul(&z.conj())
}

/// Exactly verify that `canonical_triple()` really is a mutually unbiased
/// triple: each basis orthonormal, every cross-basis overlap `|<u,v>|^2 = 1/6`.
/// Pure field arithmetic — no numerics, no tolerance.
pub fn verify_triple_exact() -> Result<(), String> {
    let bases = canonical_triple();
    let one = Cyc::rat(ri(1));
    let zero = Cyc::zero();
    let sixth = Cyc::rat(one_sixth());

    for (bi, basis) in bases.iter().enumerate() {
        if basis.len() != D {
            return Err(format!("basis {bi} has {} columns", basis.len()));
        }
        for (i, u) in basis.iter().enumerate() {
            for (j, v) in basis.iter().enumerate() {
                let ip = inner(u, v);
                let want = if i == j { &one } else { &zero };
                if ip != *want {
                    return Err(format!("basis {bi} not orthonormal at ({i},{j})"));
                }
            }
        }
    }
    for bi in 0..bases.len() {
        for bj in (bi + 1)..bases.len() {
            for u in &bases[bi] {
                for v in &bases[bj] {
                    if abs_sq(&inner(u, v)) != sixth {
                        return Err(format!("bases {bi},{bj} not mutually unbiased"));
                    }
                }
            }
        }
    }
    Ok(())
}

/// Per-vector, per-component certified enclosures of `conj(e_k) = A + iB`.
pub struct TripleEnclosure {
    /// `[vector][component] -> (A, B)`.
    pub comps: Vec<Vec<(Interval, Interval)>>,
}

impl TripleEnclosure {
    pub fn new(prec: u32) -> Self {
        let rad = Radicals::new(prec);
        let mut comps = Vec::with_capacity(N_VECTORS);
        for basis in canonical_triple() {
            for col in basis {
                let row = col
                    .iter()
                    .map(|z| cyc_re_im(&z.conj(), &rad))
                    .collect::<Vec<_>>();
                comps.push(row);
            }
        }
        TripleEnclosure { comps }
    }
}

/// Outcome of examining one box.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoxVerdict {
    /// The box provably contains no fourth MU vector (`S.lo > 0`).
    Certified,
    /// The box contains no point of the candidate torus at all.
    OffTorus,
    /// Undecided at this resolution — must be split.
    Undecided,
}

/// Denominator grid used to keep interval endpoints from growing without bound.
fn grid() -> BigInt {
    BigInt::from(10u32).pow(24)
}

/// Certified enclosure of `S(v) = sum_i (|<e_i,v>|^2 - 1/6)^2` over a box, or
/// `None` when the box meets no point of the candidate torus.
///
/// The returned interval **contains** `S(v)` for every `v` in the box; that
/// containment is the soundness property the certificates rest on.
pub fn residual_interval(b: &VectorBox, enc: &TripleEnclosure) -> Option<Interval> {
    let g = grid();
    let sixth = one_sixth();

    // Off-torus prune: some coordinate's modulus cannot equal 1/6.
    for k in 0..D {
        let m = ival_sq(&b[2 * k]).add(&ival_sq(&b[2 * k + 1]));
        if ival_excludes(&m, &sixth) {
            return None;
        }
    }

    let mut acc = ival_point(BigRational::zero());
    for row in &enc.comps {
        let mut re = ival_point(BigRational::zero());
        let mut im = ival_point(BigRational::zero());
        for (k, (a, bb)) in row.iter().enumerate() {
            let x = &b[2 * k];
            let y = &b[2 * k + 1];
            re = re.add(&a.mul(x).sub(&bb.mul(y)));
            im = im.add(&a.mul(y).add(&bb.mul(x)));
        }
        re = ival_round_out(&re, &g);
        im = ival_round_out(&im, &g);
        let m = ival_sq(&re).add(&ival_sq(&im));
        let w = m.sub(&ival_point(sixth.clone()));
        acc = ival_round_out(&acc.add(&ival_sq(&w)), &g);
    }
    Some(acc)
}

/// Certified lower bound on `S` over a box, together with the box verdict.
pub fn residual_lower_bound(b: &VectorBox, enc: &TripleEnclosure) -> (BigRational, BoxVerdict) {
    match residual_interval(b, enc) {
        None => (BigRational::zero(), BoxVerdict::OffTorus),
        Some(acc) => {
            let verdict = if acc.lo > BigRational::zero() {
                BoxVerdict::Certified
            } else {
                BoxVerdict::Undecided
            };
            (acc.lo, verdict)
        }
    }
}

/// A completed (or budget-limited) cover run.
#[derive(Clone, Debug, Serialize)]
pub struct CoverReport {
    pub schema: &'static str,
    /// Boxes certified to contain no fourth MU vector.
    pub certified: u64,
    /// Boxes discarded because they meet no point of the candidate torus.
    pub off_torus: u64,
    /// Boxes left undecided at the depth/node budget. `0` means the region is
    /// completely covered.
    pub uncertified: u64,
    /// `true` only when `uncertified == 0` and the node budget was not hit.
    pub complete: bool,
    pub max_depth_reached: u32,
    pub depth_budget: u32,
    pub node_budget: u64,
    pub nodes_examined: u64,
    /// Smallest certified margin over all certified boxes (exact rational,
    /// rendered as a decimal string), or `null` if nothing was certified.
    pub min_gap: Option<String>,
    pub scope: &'static str,
    pub non_claims: Vec<&'static str>,
}

fn widest_free_coord(b: &VectorBox) -> Option<usize> {
    // Coordinates 0 and 1 are the gauge-fixed v_0; only 2..12 are free.
    let mut best: Option<(usize, BigRational)> = None;
    for (idx, iv) in b.iter().enumerate().skip(2) {
        let w = ival_width(iv);
        match &best {
            Some((_, bw)) if *bw >= w => {}
            _ => best = Some((idx, w)),
        }
    }
    best.map(|(i, _)| i)
}

fn approx_decimal(x: &BigRational, digits: u32) -> String {
    let scale = BigInt::from(10u32).pow(digits);
    let scaled = (x * BigRational::from_integer(scale)).floor().to_integer();
    let s = scaled.to_string();
    let neg = s.starts_with('-');
    let digs = if neg { &s[1..] } else { &s[..] };
    let d = digits as usize;
    let padded = if digs.len() <= d {
        format!("{}{}", "0".repeat(d + 1 - digs.len()), digs)
    } else {
        digs.to_string()
    };
    let (int_part, frac) = padded.split_at(padded.len() - d);
    format!("{}{}.{}", if neg { "-" } else { "" }, int_part, frac)
}

/// The full gauge-fixed candidate region: `v_0 = 1/sqrt6` real positive, every
/// other coordinate anywhere in the disc of radius `1/sqrt6 < 41/100`.
pub fn full_region(prec: u32) -> VectorBox {
    let r = enclosure::sqrt_enclosure(6, prec);
    // 1/sqrt6 enclosure: [1/hi, 1/lo].
    let inv_lo = BigRational::one() / r.hi.clone();
    let inv_hi = BigRational::one() / r.lo.clone();
    let bound = BigRational::new(41.into(), 100.into());
    let mut b: VectorBox = Vec::with_capacity(2 * D);
    b.push(Interval::new(inv_lo, inv_hi));
    b.push(ival_point(BigRational::zero()));
    for _ in 1..D {
        b.push(Interval::new(-bound.clone(), bound.clone()));
        b.push(Interval::new(-bound.clone(), bound.clone()));
    }
    b
}

/// Branch-and-bound cover of `region`. Returns an honest report: `complete` is
/// true only when every box was resolved within the budgets.
pub fn cover_region(
    region: VectorBox,
    enc: &TripleEnclosure,
    depth_budget: u32,
    node_budget: u64,
) -> CoverReport {
    let g = grid();
    let mut stack: Vec<(VectorBox, u32)> = vec![(region, 0)];
    let mut certified = 0u64;
    let mut off_torus = 0u64;
    let mut uncertified = 0u64;
    let mut nodes = 0u64;
    let mut max_depth = 0u32;
    let mut min_gap: Option<BigRational> = None;
    let mut budget_hit = false;

    while let Some((b, depth)) = stack.pop() {
        if nodes >= node_budget {
            budget_hit = true;
            uncertified += 1 + stack.len() as u64;
            break;
        }
        nodes += 1;
        if depth > max_depth {
            max_depth = depth;
        }
        let (gap, verdict) = residual_lower_bound(&b, enc);
        match verdict {
            BoxVerdict::OffTorus => off_torus += 1,
            BoxVerdict::Certified => {
                certified += 1;
                min_gap = Some(match min_gap {
                    Some(m) if m <= gap => m,
                    _ => gap,
                });
            }
            BoxVerdict::Undecided => {
                if depth >= depth_budget {
                    uncertified += 1;
                    continue;
                }
                let idx = match widest_free_coord(&b) {
                    Some(i) => i,
                    None => {
                        uncertified += 1;
                        continue;
                    }
                };
                let iv = b[idx].clone();
                let mid = ival_round_out(
                    &ival_point((&iv.lo + &iv.hi) / BigRational::from_integer(2.into())),
                    &g,
                )
                .lo;
                let mut left = b.clone();
                let mut right = b;
                left[idx] = Interval::new(iv.lo.clone(), mid.clone());
                right[idx] = Interval::new(mid, iv.hi.clone());
                stack.push((left, depth + 1));
                stack.push((right, depth + 1));
            }
        }
    }

    CoverReport {
        schema: "mub6.exact_vector_cover.v1",
        certified,
        off_torus,
        uncertified,
        complete: uncertified == 0 && !budget_hit,
        max_depth_reached: max_depth,
        depth_budget,
        node_budget,
        nodes_examined: nodes,
        min_gap: min_gap.as_ref().map(|g| approx_decimal(g, 12)),
        scope: "Local, vector-level exclusion for one fixed MU triple: no fourth mutually unbiased VECTOR exists inside the covered region.",
        non_claims: vec![
            "not a statement about a fourth mutually unbiased BASIS",
            "not a statement about other MU triples or the full moduli space",
            "not a proof that MUB(6) = 3, which remains open",
        ],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_triple_is_exactly_mutually_unbiased() {
        verify_triple_exact().expect("canonical triple must be exactly MU");
    }

    #[test]
    fn triple_has_eighteen_vectors_of_dimension_six() {
        let enc = TripleEnclosure::new(30);
        assert_eq!(enc.comps.len(), N_VECTORS);
        assert!(enc.comps.iter().all(|r| r.len() == D));
    }

    /// SOUNDNESS. The interval bound must *contain* the true value of `S` at
    /// every point of the box; certificates are only meaningful because of
    /// this. We use a point whose `S` is known exactly in closed form: a column
    /// `v` of the second basis. Its overlaps are `1` with itself, `0` with the
    /// five other columns of its own basis, and `1/6` with every vector of the
    /// other two bases, so
    ///   `S(v) = (1 - 1/6)^2 + 5*(0 - 1/6)^2 = 25/36 + 5/36 = 5/6`.
    #[test]
    fn interval_bound_contains_the_exact_residual() {
        let enc = TripleEnclosure::new(60);
        let bases = canonical_triple();
        let v = &bases[1][0];

        // Confirm the closed form from the exact field, not from assumption.
        let sixth = one_sixth();
        let mut exact_s = BigRational::zero();
        for basis in &bases {
            for e in basis {
                let m = abs_sq(&inner(e, v));
                assert!(
                    m.a[1..].iter().all(|c| c.is_zero()),
                    "an absolute square must be rational"
                );
                let w = &m.a[0] - &sixth;
                exact_s += &w * &w;
            }
        }
        assert_eq!(exact_s, BigRational::new(5.into(), 6.into()));

        // A box that certainly contains v.
        let rad = Radicals::new(60);
        let pad = BigRational::new(1.into(), 1_000_000.into());
        let mut b: VectorBox = Vec::with_capacity(2 * D);
        for comp in v.iter() {
            let (re, im) = cyc_re_im(comp, &rad);
            b.push(Interval::new(&re.lo - &pad, &re.hi + &pad));
            b.push(Interval::new(&im.lo - &pad, &im.hi + &pad));
        }

        let acc = residual_interval(&b, &enc).expect("v lies on the torus");
        assert!(
            acc.lo <= exact_s && exact_s <= acc.hi,
            "bound [{:?}, {:?}] must contain the exact S = 5/6",
            acc.lo,
            acc.hi
        );
    }

    #[test]
    fn far_off_torus_box_is_pruned() {
        let enc = TripleEnclosure::new(30);
        let mut b = full_region(30);
        // Force coordinate 1 to a tiny disc around the origin: |v_1|^2 cannot be 1/6.
        let tiny = BigRational::new(1.into(), 1000.into());
        b[2] = Interval::new(-tiny.clone(), tiny.clone());
        b[3] = Interval::new(-tiny.clone(), tiny);
        let (_g, verdict) = residual_lower_bound(&b, &enc);
        assert_eq!(verdict, BoxVerdict::OffTorus);
    }

    #[test]
    fn cover_of_an_off_torus_slab_completes_immediately() {
        let enc = TripleEnclosure::new(30);
        let mut b = full_region(30);
        let tiny = BigRational::new(1.into(), 1000.into());
        b[2] = Interval::new(-tiny.clone(), tiny.clone());
        b[3] = Interval::new(-tiny.clone(), tiny);
        let rep = cover_region(b, &enc, 4, 1000);
        assert!(rep.complete);
        assert_eq!(rep.off_torus, 1);
        assert_eq!(rep.uncertified, 0);
    }

    #[test]
    fn report_is_honest_about_budget_exhaustion() {
        let enc = TripleEnclosure::new(30);
        let rep = cover_region(full_region(30), &enc, 2, 3);
        // With a 3-node budget the full torus cannot be resolved.
        assert!(!rep.complete);
        assert!(rep.uncertified > 0);
    }
}
