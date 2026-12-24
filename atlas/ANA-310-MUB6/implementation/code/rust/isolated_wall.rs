//! Exact isolated $T_0$ complex MUB6 wall, attaining pure ray, mixed-state counterexample,
//! and PSD polynomial Gram verifier (Feature F04).
//!
//! Zero floating-point operations are used anywhere in this module. All algebraic relations
//! are verified over `Q(sqrt(6))`, `Q(zeta_24)`, `Q(zeta_24, sqrt(5))`, `Q(zeta_120)`,
//! `Z[sqrt(2), sqrt(3)]`, and splitting prime fields `F_p`.
//!
//! AuthorityEffect: None.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::arithmetic::cyclotomic::Cyc24;
use crate::arithmetic::cyclotomic120::{sqrt5_120, Cyc120};
use crate::arithmetic::quadratic::Quadratic;
use crate::arithmetic::rational::{ri, rq, Rational};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use serde::Serialize;

use crate::archive_io::{gunzip_bytes, mod_floor_bigint_u64, parse_json, sha256_hex, JsonValue};

pub const Q_EXACT_GZ_SHA256: &str =
    "116f8e63a0c1686f9be732f10ba45317e011030a7fc27cb5a700f77ec9a16725";
pub const Q_EXACT_JSON_SHA256: &str =
    "c6badfeb788871465aad04dbcea99e2f91ee6bac4e9e8a9f094550ed5a49f0b7";
pub const PSD_WITNESS_SHA256: &str =
    "7c39bc0cecc7682c301f54f16be3339f05523ca5e24eff9af25a48525b5fdcd1";
pub const ATTAINMENT_SCRIPT_SHA256: &str =
    "8b07d79b692bcdb2c662458042e47017baa6f5995c7a39718e0120543ceb404f";

const N_LIFT: usize = 441;
const N_COMP_PUBLISHED: usize = 370;
const N_KERN_PUBLISHED: usize = 71;
const LHS_SCALE: i64 = 4;

// ---------------------------------------------------------------------------
// Exact Z[sqrt(2), sqrt(3)] arithmetic (`F4Int`)
// ---------------------------------------------------------------------------

/// Exact element `v[0] + v[1]*sqrt(2) + v[2]*sqrt(3) + v[3]*sqrt(6)` in `Z[sqrt(2), sqrt(3)]`.
pub type F4Int = [BigInt; 4];

/// Basis multiplication table in `(1, sqrt(2), sqrt(3), sqrt(6))`:
/// `B[i] * B[j] = mult * B[idx]`.
#[inline]
pub(crate) fn f4_index_product(i: usize, j: usize) -> (usize, i64) {
    const SCALE: [i64; 4] = [1, 2, 3, 6];
    (i ^ j, SCALE[i & j])
}

pub(crate) fn f4_zero() -> F4Int {
    std::array::from_fn(|_| BigInt::zero())
}

#[allow(dead_code)]
pub(crate) fn f4_from_i64(vals: [i64; 4]) -> F4Int {
    std::array::from_fn(|i| BigInt::from(vals[i]))
}

pub(crate) fn f4_is_zero(v: &F4Int) -> bool {
    v.iter().all(BigInt::is_zero)
}

pub(crate) fn f4_add(a: &F4Int, b: &F4Int) -> F4Int {
    std::array::from_fn(|i| &a[i] + &b[i])
}

pub(crate) fn f4_sub(a: &F4Int, b: &F4Int) -> F4Int {
    std::array::from_fn(|i| &a[i] - &b[i])
}

#[allow(dead_code)]
pub(crate) fn f4_neg(a: &F4Int) -> F4Int {
    std::array::from_fn(|i| -&a[i])
}

pub(crate) fn f4_scale(a: &F4Int, k: &BigInt) -> F4Int {
    std::array::from_fn(|i| &a[i] * k)
}

pub(crate) fn f4_mul(a: &F4Int, b: &F4Int) -> F4Int {
    let mut out = f4_zero();
    for (i, ai) in a.iter().enumerate() {
        if ai.is_zero() {
            continue;
        }
        for (j, bj) in b.iter().enumerate() {
            if bj.is_zero() {
                continue;
            }
            let (idx, mult) = f4_index_product(i, j);
            let term = ai * bj;
            if mult == 1 {
                out[idx] += term;
            } else {
                out[idx] += term * mult;
            }
        }
    }
    out
}

/// Pure algebraic exact sign of `v[0] + v[1]*sqrt(2) + v[2]*sqrt(3) + v[3]*sqrt(6)`
/// via `Q(sqrt(2))` norm comparison (`(v0 + v1 sqrt(2))^2` vs `3*(v2 + v3 sqrt(2))^2`).
pub(crate) fn f4_exact_sign_quad2(v: &F4Int) -> Ordering {
    let x = Quadratic::<2>::new(
        Rational::from_integer(v[0].clone()),
        Rational::from_integer(v[1].clone()),
    );
    let y = Quadratic::<2>::new(
        Rational::from_integer(v[2].clone()),
        Rational::from_integer(v[3].clone()),
    );
    match (x.sign(), y.sign()) {
        (Ordering::Equal, Ordering::Equal) => Ordering::Equal,
        (Ordering::Greater, Ordering::Greater)
        | (Ordering::Greater, Ordering::Equal)
        | (Ordering::Equal, Ordering::Greater) => Ordering::Greater,
        (Ordering::Less, Ordering::Less)
        | (Ordering::Less, Ordering::Equal)
        | (Ordering::Equal, Ordering::Less) => Ordering::Less,
        (Ordering::Greater, Ordering::Less) => {
            let x2 = x.mul(&x);
            let three_y2 = y.mul(&y).scale(&ri(3));
            x2.sub(&three_y2).sign()
        }
        (Ordering::Less, Ordering::Greater) => {
            let x2 = x.mul(&x);
            let three_y2 = y.mul(&y).scale(&ri(3));
            three_y2.sub(&x2).sign()
        }
    }
}

/// Exact sign of an element of `Z[sqrt(2), sqrt(3)]` under the positive real embedding.
///
/// Uses a certified 64-bit `BigInt::sqrt()` interval fast path and falls back to exact
/// `Quadratic<2>` norm comparison on near-cancellation. Zero floats.
pub fn f4_exact_sign(v: &F4Int) -> Ordering {
    if f4_is_zero(v) {
        return Ordering::Equal;
    }
    // r_d = floor(2^64 * sqrt(d)) so r_d <= 2^64 * sqrt(d) < r_d + 1.
    // Exact constants verified by integer squaring in unit tests.
    let s = BigInt::one() << 64usize;
    let r2 = (BigInt::from(2u32) << 128usize).sqrt();
    let r3 = (BigInt::from(3u32) << 128usize).sqrt();
    let r6 = (BigInt::from(6u32) << 128usize).sqrt();
    let mut lo = &v[0] * &s;
    let mut hi = lo.clone();
    for (coeff, root) in [(&v[1], &r2), (&v[2], &r3), (&v[3], &r6)] {
        if coeff.is_zero() {
            continue;
        }
        let base = coeff * root;
        if coeff.is_positive() {
            lo += &base;
            hi += &base + coeff;
        } else {
            lo += &base + coeff;
            hi += &base;
        }
    }
    if lo.is_positive() {
        return Ordering::Greater;
    }
    if hi.is_negative() {
        return Ordering::Less;
    }
    f4_exact_sign_quad2(v)
}

pub(crate) fn pack4(comps: &F4Int, sh: usize) -> BigInt {
    &comps[0] + (&comps[1] << sh) + (&comps[2] << (2 * sh)) + (&comps[3] << (3 * sh))
}

pub(crate) fn unpack4(mut x: BigInt, sh: usize) -> Result<F4Int, String> {
    let base = BigInt::one() << sh;
    let half = BigInt::one() << (sh - 1);
    let mut out = f4_zero();
    for slot in out.iter_mut().take(3) {
        let mut r = (&x + &half) % &base;
        if r.is_negative() {
            r += &base;
        }
        let d = r - &half;
        x = (x - &d) >> sh;
        *slot = d;
    }
    if x.abs() >= half {
        return Err("packed F4 balanced-digit overflow".to_string());
    }
    out[3] = x;
    Ok(out)
}

// ---------------------------------------------------------------------------
// Exact Q(zeta_24, sqrt(5)) arithmetic (`L1`)
// ---------------------------------------------------------------------------

/// Element `p + q * sqrt(5)` in `Q(zeta_24, sqrt(5))`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct L1 {
    pub p: Cyc24,
    pub q: Cyc24,
}

impl L1 {
    pub(crate) fn zero() -> Self {
        Self {
            p: Cyc24::zero(),
            q: Cyc24::zero(),
        }
    }

    pub(crate) fn one() -> Self {
        Self::base(Cyc24::one())
    }

    pub(crate) fn base(p: Cyc24) -> Self {
        Self {
            p,
            q: Cyc24::zero(),
        }
    }

    pub(crate) fn new(p: Cyc24, q: Cyc24) -> Self {
        Self { p, q }
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.p.is_zero() && self.q.is_zero()
    }

    pub(crate) fn add(&self, other: &Self) -> Self {
        Self {
            p: self.p.add(&other.p),
            q: self.q.add(&other.q),
        }
    }

    pub(crate) fn sub(&self, other: &Self) -> Self {
        Self {
            p: self.p.sub(&other.p),
            q: self.q.sub(&other.q),
        }
    }

    pub(crate) fn mul(&self, other: &Self) -> Self {
        let five = ri(5);
        Self {
            p: self
                .p
                .mul(&other.p)
                .add(&self.q.mul(&other.q).mul_rat(&five)),
            q: self.p.mul(&other.q).add(&self.q.mul(&other.p)),
        }
    }

    pub(crate) fn mul_cyc(&self, factor: &Cyc24) -> Self {
        Self {
            p: self.p.mul(factor),
            q: self.q.mul(factor),
        }
    }

    pub(crate) fn conj(&self) -> Self {
        Self {
            p: self.p.conj(),
            q: self.q.conj(),
        }
    }

    pub(crate) fn to_cyc120(&self) -> Cyc120 {
        let lift_p = lift_cyc24_to_cyc120(&self.p);
        let lift_q = lift_cyc24_to_cyc120(&self.q);
        lift_p.add(&lift_q.mul(&sqrt5_120()))
    }
}

pub(crate) fn lift_cyc24_to_cyc120(value: &Cyc24) -> Cyc120 {
    let mut acc = Cyc120::zero();
    for (idx, coeff) in value.a.iter().enumerate() {
        if !coeff.is_zero() {
            acc = acc.add(&Cyc120::zeta(5 * idx as i32).mul_rat(coeff));
        }
    }
    acc
}

fn sqrt6_cyc24() -> Cyc24 {
    Cyc24::sqrt2().mul(&Cyc24::sqrt3())
}

fn inv_sqrt3_cyc24() -> Cyc24 {
    Cyc24::sqrt3().mul_rat(&rq(1, 3))
}

fn phase_sum_cyc24(terms: &[(i64, i32)]) -> Cyc24 {
    let mut sum = Cyc24::zero();
    for &(coeff, pow) in terms {
        sum = sum.add(&Cyc24::zeta24(pow).mul_rat(&ri(coeff)));
    }
    sum
}

pub(crate) fn inner_cyc24(u: &[Cyc24; 6], v: &[Cyc24; 6]) -> Cyc24 {
    let mut acc = Cyc24::zero();
    for i in 0..6 {
        acc = acc.add(&u[i].conj().mul(&v[i]));
    }
    acc
}

// ---------------------------------------------------------------------------
// Canonical isolated triple T0 & attaining pure-state witness
// ---------------------------------------------------------------------------

/// Canonical isolated triple `T0 = {Z2 x Z3, X2 x Q0, Y2 x Q1}` as 18 columns in `C^6`.
pub(crate) fn canonical_triple_t0() -> [[Cyc24; 6]; 18] {
    let inv_s2 = Cyc24::inv_sqrt2();
    let inv_s3 = inv_sqrt3_cyc24();
    let imag = Cyc24::i();
    let neg_imag = imag.neg();
    let neg_inv_s2 = inv_s2.neg();

    let z2 = [[Cyc24::one(), Cyc24::zero()], [Cyc24::zero(), Cyc24::one()]];
    let x2 = [[inv_s2.clone(), inv_s2.clone()], [inv_s2.clone(), neg_inv_s2]];
    let y2 = [
        [inv_s2.clone(), inv_s2.clone()],
        [imag.mul(&inv_s2), neg_imag.mul(&inv_s2)],
    ];

    let z3: [[Cyc24; 3]; 3] = std::array::from_fn(|j| {
        std::array::from_fn(|m| if j == m { Cyc24::one() } else { Cyc24::zero() })
    });
    let q0: [[Cyc24; 3]; 3] = std::array::from_fn(|j| {
        std::array::from_fn(|m| Cyc24::zeta3_pow((j * m) as i32).mul(&inv_s3))
    });
    let q1: [[Cyc24; 3]; 3] = std::array::from_fn(|j| {
        std::array::from_fn(|m| Cyc24::zeta3_pow((j * j + m * j) as i32).mul(&inv_s3))
    });

    let pairs = [(&z2, &z3), (&x2, &q0), (&y2, &q1)];
    let mut cols: [[Cyc24; 6]; 18] =
        std::array::from_fn(|_| std::array::from_fn(|_| Cyc24::zero()));
    let mut col_idx = 0usize;
    for (b2, b3) in pairs {
        for m2 in 0..2 {
            for m3 in 0..3 {
                for j2 in 0..2 {
                    for j3 in 0..3 {
                        cols[col_idx][3 * j2 + j3] = b2[j2][m2].mul(&b3[j3][m3]);
                    }
                }
                col_idx += 1;
            }
        }
    }
    cols
}

/// Exact orthonormality within each basis and `|<a, b>|^2 = 1/6` across distinct bases.
pub(crate) fn check_triple_is_mub(cols: &[[Cyc24; 6]; 18]) -> Result<(), String> {
    let sixth = Cyc24::rat(rq(1, 6));
    for basis in 0..3 {
        for m in 0..6 {
            for mm in m..6 {
                let ip = inner_cyc24(&cols[6 * basis + m], &cols[6 * basis + mm]);
                let expected = if m == mm { Cyc24::one() } else { Cyc24::zero() };
                if ip != expected {
                    return Err(format!(
                        "basis {basis} failed orthonormality at ({m}, {mm})"
                    ));
                }
            }
        }
    }
    for b1 in 0..3 {
        for b2 in (b1 + 1)..3 {
            for m in 0..6 {
                for mm in 0..6 {
                    let ip = inner_cyc24(&cols[6 * b1 + m], &cols[6 * b2 + mm]);
                    let mod2 = ip.mul(&ip.conj());
                    if mod2 != sixth {
                        return Err(format!(
                            "unbiasedness failed between bases ({b1}, {b2}) at ({m}, {mm})"
                        ));
                    }
                }
            }
        }
    }
    Ok(())
}

/// Joint `(U, g)`-eigenbasis `w_0, w_1, w_2` in `Z[zeta_24]^6` for the isolated wall witness.
pub(crate) fn isolated_wall_eigenvectors() -> [[Cyc24; 6]; 3] {
    [
        [
            phase_sum_cyc24(&[(1, 0), (-1, 4), (-1, 6)]),
            phase_sum_cyc24(&[(1, 0), (-1, 4), (-1, 6)]),
            phase_sum_cyc24(&[(1, 2), (1, 4)]),
            phase_sum_cyc24(&[(-1, 4)]),
            phase_sum_cyc24(&[(-1, 4)]),
            Cyc24::one(),
        ],
        [
            phase_sum_cyc24(&[(1, 4), (-1, 6)]),
            phase_sum_cyc24(&[(1, 0), (-1, 2), (-1, 4), (1, 6)]),
            phase_sum_cyc24(&[(1, 0), (-1, 2), (-1, 4), (1, 6)]),
            phase_sum_cyc24(&[(-1, 0), (1, 4)]),
            Cyc24::one(),
            Cyc24::one(),
        ],
        [
            phase_sum_cyc24(&[(1, 2), (1, 4)]),
            phase_sum_cyc24(&[(-1, 0), (-1, 2), (1, 6)]),
            phase_sum_cyc24(&[(1, 2), (1, 4)]),
            Cyc24::one(),
            phase_sum_cyc24(&[(-1, 0), (1, 4)]),
            Cyc24::one(),
        ],
    ]
}

pub(crate) fn isolated_wall_eigenvector_norms() -> [Cyc24; 3] {
    let nine = Cyc24::from_int(9);
    let three_s3 = Cyc24::sqrt3().mul_rat(&ri(3));
    [
        nine.add(&three_s3),
        nine.sub(&three_s3),
        nine.add(&three_s3),
    ]
}

/// Rank-1 coefficient Gram matrix `Lambda_{kl} = conj(lambda_k) * lambda_l` over `Q(zeta_24, sqrt(5))`.
pub(crate) fn isolated_wall_coefficient_gram() -> [[L1; 3]; 3] {
    let norms = isolated_wall_eigenvector_norms();
    let inv_n0 = norms[0].inv();
    let inv_n1 = norms[1].inv();
    let inv_n2 = norms[2].inv();

    let s2 = Cyc24::sqrt2();
    let s3 = Cyc24::sqrt3();
    let s6 = sqrt6_cyc24();

    let mean = Cyc24::rat(rq(13, 40)).sub(&s6.mul_rat(&rq(1, 20)));
    let diff = s6.mul_rat(&rq(1, 20)).sub(&Cyc24::rat(rq(3, 40)));
    let n_a = L1::new(mean.clone(), diff.clone());
    let n_b = L1::new(mean, diff.neg());
    let n_c = L1::base(Cyc24::rat(rq(7, 20)).add(&s6.mul_rat(&rq(1, 10))));

    let sq_ab = L1::base(Cyc24::one().add(&s6).mul_rat(&rq(1, 20)));
    let common = s2.mul_rat(&ri(3)).add(&s3).mul_rat(&rq(1, 40));
    let antisym = s2.sub(&s3.mul_rat(&ri(3))).mul_rat(&rq(1, 40));
    let sq_ac = L1::new(antisym.neg(), common.clone());
    let sq_bc = L1::new(antisym, common);

    let scale_3s6 = s6.mul_rat(&rq(1, 18));
    let l00 = n_b.mul_cyc(&inv_n0);
    let l11 = n_c.mul_cyc(&inv_n1);
    let l22 = n_a.mul_cyc(&inv_n2);
    let l01 = sq_bc.mul_cyc(&Cyc24::zeta24(8).mul(&scale_3s6));
    let l02 = sq_ab.mul_cyc(&Cyc24::zeta24(4).mul(&inv_n0));
    let l12 = sq_ac.mul_cyc(&Cyc24::zeta24(-4).mul(&scale_3s6));

    [
        [l00, l01.clone(), l02.clone()],
        [l01.conj(), l11, l12.clone()],
        [l02.conj(), l12.conj(), l22],
    ]
}

// ---------------------------------------------------------------------------
// Public exact Q(sqrt(6)) constants & conversions
// ---------------------------------------------------------------------------

/// Isolated pure-state feasibility wall `W = (88 + 3 sqrt(6)) / 100`.
pub fn wall_score_quad6() -> Quadratic<6> {
    Quadratic::<6>::new(rq(88, 100), rq(3, 100))
}

/// Isolated pure-state two-copy agreement floor `C_* = (24 - sqrt(6)) / 120`.
pub fn match_floor_quad6() -> Quadratic<6> {
    Quadratic::<6>::new(rq(24, 120), rq(-1, 120))
}

/// Isolated gap constant `c = (5/6)(1 - W) = (4 - sqrt(6)) / 40`.
pub fn gap_const_quad6() -> Quadratic<6> {
    Quadratic::<6>::new(rq(4, 40), rq(-1, 40))
}

/// Exact affine map `f = (8 - 18 C) / 5`.
pub fn wall_from_agreement(c: &Quadratic<6>) -> Quadratic<6> {
    Quadratic::<6>::from_rational(ri(8))
        .sub(&c.scale(&ri(18)))
        .scale(&rq(1, 5))
}

/// Exact inverse affine map `C = (8 - 5 f) / 18`.
pub fn agreement_from_wall(w: &Quadratic<6>) -> Quadratic<6> {
    Quadratic::<6>::from_rational(ri(8))
        .sub(&w.scale(&ri(5)))
        .scale(&rq(1, 18))
}

// ---------------------------------------------------------------------------
// Public options, reports, and error types
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IsolatedWallOptions {
    /// Perturb the attaining state's phase on `Lambda[0][1]` (negative control).
    pub corrupt_witness_phase: bool,
    /// Perturb one entry of the canonical triple (negative control).
    pub corrupt_triple_entry: bool,
    /// Replace `Q2` column 0 with `Q0` column 0 in mixed state `rho` (negative control).
    pub use_non_unbiased_qutrit_vector: bool,
    /// Shift `rho` off-diagonal to break Hermiticity (negative control).
    pub break_rho_hermiticity: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct WallAttainmentReport {
    pub authority_effect: &'static str,
    pub triple_is_mub: bool,
    pub eigenbasis_gram_ok: bool,
    pub denestings_ok: bool,
    pub lambda_rank_one_positive: bool,
    pub cyc120_cross_check_ok: bool,
    pub overlaps_checked: usize,
    pub democratic_counts: [[usize; 3]; 3],
    pub eigenvector_feasibility_four_fifths: bool,
    pub wall_score_exact: bool,
    pub match_floor_exact: bool,
    pub conversion_identity_exact: bool,
    pub symmetric_functions_exact: bool,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MixedStateCountermodelReport {
    pub authority_effect: &'static str,
    pub hermitian: bool,
    pub trace_one: bool,
    pub trace_rho_sq_half: bool,
    pub psd_outer_product_exact: bool,
    pub uniform_t0_overlaps_one_sixth: bool,
    pub agreement_one_sixth: bool,
    pub strictly_below_pure_floor: bool,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum WallCertError {
    MissingArtifact {
        expected_path: String,
        expected_sha256: &'static str,
    },
    DigestMismatch {
        file: String,
        expected: String,
        actual: String,
    },
    MalformedFormat(String),
    IdentityMismatch {
        key_desc: String,
        component: usize,
    },
    KernelNonZero {
        col: usize,
        row: usize,
    },
    ComplementNotSdd {
        row: usize,
    },
    ComplementNotSymmetric {
        row: usize,
        col: usize,
    },
    SpanSingularAllPrimes,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PsdCertificateReport {
    pub authority_effect: &'static str,
    pub q_entries: usize,
    pub identity_monomials: usize,
    pub kernel_columns: usize,
    pub positive_complement_rows: usize,
    pub weakest_margin_row: usize,
    pub determinant_prime: u64,
    pub accepted: bool,
}

// ---------------------------------------------------------------------------
// Wall attainment & mixed-state counterexample certifiers
// ---------------------------------------------------------------------------

/// Verify the canonical isolated triple `T0`, algebraic wall equivalences, and exact
/// attaining pure ray `v_*` over both `Q(zeta_24, sqrt(5))` and `Q(zeta_120)`.
pub fn certify_t0_wall_attainment(
    options: IsolatedWallOptions,
) -> Result<WallAttainmentReport, String> {
    let mut triple = canonical_triple_t0();
    if options.corrupt_triple_entry {
        triple[0][0] = triple[0][0].add(&Cyc24::rat(rq(1, 7)));
    }
    let triple_is_mub = check_triple_is_mub(&triple).is_ok();

    let eig = isolated_wall_eigenvectors();
    let norms = isolated_wall_eigenvector_norms();
    let mut eigenbasis_gram_ok = true;
    for k in 0..3 {
        for l in 0..3 {
            let ip = inner_cyc24(&eig[k], &eig[l]);
            let expected = if k == l { norms[k].clone() } else { Cyc24::zero() };
            if ip != expected {
                eigenbasis_gram_ok = false;
            }
        }
    }

    // Check eigenvector feasibility f(w_k / sqrt(N_k)) == 4/5 (equivalently C == 2/9).
    let two_ninths = Cyc24::rat(rq(2, 9));
    let mut eigenvector_feasibility_four_fifths = true;
    for k in 0..3 {
        let inv_nk = norms[k].inv();
        let mut sum_sq = Cyc24::zero();
        for col in &triple {
            let ip = inner_cyc24(col, &eig[k]);
            let p = ip.mul(&ip.conj()).mul(&inv_nk);
            sum_sq = sum_sq.add(&p.mul(&p));
        }
        let agreement = sum_sq.mul_rat(&rq(1, 3));
        if agreement != two_ninths {
            eigenvector_feasibility_four_fifths = false;
        }
    }

    // Verify exact denestings and positivity in Quadratic<3> and Quadratic<6>.
    let s2 = Cyc24::sqrt2();
    let s3 = Cyc24::sqrt3();
    let s6 = sqrt6_cyc24();
    let mean = Cyc24::rat(rq(13, 40)).sub(&s6.mul_rat(&rq(1, 20)));
    let diff = s6.mul_rat(&rq(1, 20)).sub(&Cyc24::rat(rq(3, 40)));
    let n_a = L1::new(mean.clone(), diff.clone());
    let n_b = L1::new(mean, diff.neg());
    let n_c = L1::base(Cyc24::rat(rq(7, 20)).add(&s6.mul_rat(&rq(1, 10))));
    let sq_ab = L1::base(Cyc24::one().add(&s6).mul_rat(&rq(1, 20)));
    let common = s2.mul_rat(&ri(3)).add(&s3).mul_rat(&rq(1, 40));
    let antisym = s2.sub(&s3.mul_rat(&ri(3))).mul_rat(&rq(1, 40));
    let sq_ac = L1::new(antisym.neg(), common.clone());
    let sq_bc = L1::new(antisym, common);

    let denestings_ok = n_a.add(&n_b).add(&n_c) == L1::one()
        && sq_ab.mul(&sq_ab) == n_a.mul(&n_b)
        && sq_ac.mul(&sq_ac) == n_a.mul(&n_c)
        && sq_bc.mul(&sq_bc) == n_b.mul(&n_c)
        && sq_ab.mul(&sq_ac).mul(&sq_bc) == n_a.mul(&n_b).mul(&n_c);

    // Exact positivity of N0, N1, n_c, n_a + n_b, n_a * n_b via Quadratic<3> and Quadratic<6>.
    let n0_q3 = Quadratic::<3>::new(ri(9), ri(3));
    let n1_q3 = Quadratic::<3>::new(ri(9), ri(-3));
    let nc_q6 = Quadratic::<6>::new(rq(7, 20), rq(2, 20));
    let sum_ab_q6 = Quadratic::<6>::new(rq(13, 20), rq(-2, 20));
    let sq_ab_q6 = Quadratic::<6>::new(rq(1, 20), rq(1, 20));
    let prod_ab_q6 = sq_ab_q6.mul(&sq_ab_q6);
    let pos_scalars_ok = n0_q3.is_positive()
        && n1_q3.is_positive()
        && nc_q6.is_positive()
        && sum_ab_q6.is_positive()
        && prod_ab_q6.is_positive();

    let mut lambda = isolated_wall_coefficient_gram();
    if options.corrupt_witness_phase {
        lambda[0][1] = lambda[0][1].mul_cyc(&Cyc24::i());
        lambda[1][0] = lambda[0][1].conj();
    }

    let mut lambda_rank_one_positive = pos_scalars_ok;
    for k in 0..3 {
        for l in 0..3 {
            if lambda[k][l] != lambda[l][k].conj() {
                lambda_rank_one_positive = false;
            }
            if lambda[k][l].mul(&lambda[l][k]) != lambda[k][k].mul(&lambda[l][l]) {
                lambda_rank_one_positive = false;
            }
        }
    }
    if lambda[0][1].mul(&lambda[1][2]) != lambda[0][2].mul(&lambda[1][1])
        || lambda[0][1].is_zero()
        || lambda[0][2].is_zero()
        || lambda[1][2].is_zero()
    {
        lambda_rank_one_positive = false;
    }
    let trace_norm = lambda[0][0]
        .mul_cyc(&norms[0])
        .add(&lambda[1][1].mul_cyc(&norms[1]))
        .add(&lambda[2][2].mul_cyc(&norms[2]));
    if trace_norm != L1::one() {
        lambda_rank_one_positive = false;
    }

    // Cross-check L1 -> Cyc120 lifting on Lambda and all 18 overlaps.
    let lambda_120: [[Cyc120; 3]; 3] =
        std::array::from_fn(|k| std::array::from_fn(|l| lambda[k][l].to_cyc120()));
    let mut cyc120_cross_check_ok = true;
    for k in 0..3 {
        for l in 0..3 {
            if lambda_120[k][l] != lambda_120[l][k].conj()
                || lambda_120[k][l].mul(&lambda_120[1][1])
                    != lambda_120[k][1].mul(&lambda_120[1][l])
            {
                cyc120_cross_check_ok = false;
            }
        }
    }

    // Exact overlap profile [a, b, c] in Cyc24.
    let median = Cyc24::from_int(21).add(&s6);
    let offset = s2.mul_rat(&ri(6)).sub(&s3.mul_rat(&ri(3)));
    let val_a = median.add(&offset).mul_rat(&rq(1, 120));
    let val_b = median.sub(&offset).mul_rat(&rq(1, 120));
    let val_c = Cyc24::from_int(9).sub(&s6).mul_rat(&rq(1, 60));
    let profile = [val_a.clone(), val_b.clone(), val_c.clone()];

    // Expected exact per-basis ordering:
    // B0: [c, b, b, c, a, a], B1: [c, b, b, c, a, a], B2: [c, a, a, c, b, b].
    let expected_slots: [usize; 18] = [
        2, 1, 1, 2, 0, 0, // B0
        2, 1, 1, 2, 0, 0, // B1
        2, 0, 0, 2, 1, 1, // B2
    ];

    let mut democratic_counts = [[0usize; 3]; 3];
    let mut sum_p_sq = L1::zero();
    let mut overlaps_match_profile = true;
    for (j, col) in triple.iter().enumerate() {
        let coords: [Cyc24; 3] = std::array::from_fn(|k| inner_cyc24(col, &eig[k]));
        let mut p_l1 = L1::zero();
        let mut p_120 = Cyc120::zero();
        let coords_120: [Cyc120; 3] = std::array::from_fn(|k| lift_cyc24_to_cyc120(&coords[k]));
        for k in 0..3 {
            for l in 0..3 {
                let factor = coords[k].conj().mul(&coords[l]);
                p_l1 = p_l1.add(&lambda[k][l].mul_cyc(&factor));
                p_120 = p_120.add(
                    &lambda_120[k][l]
                        .mul(&coords_120[k].conj())
                        .mul(&coords_120[l]),
                );
            }
        }
        if p_l1.to_cyc120() != p_120 {
            cyc120_cross_check_ok = false;
        }
        sum_p_sq = sum_p_sq.add(&p_l1.mul(&p_l1));
        if p_l1.q.is_zero() {
            if let Some(slot) = profile.iter().position(|val| *val == p_l1.p) {
                democratic_counts[j / 6][slot] += 1;
                if slot != expected_slots[j] {
                    overlaps_match_profile = false;
                }
            } else {
                overlaps_match_profile = false;
            }
        } else {
            overlaps_match_profile = false;
        }
    }

    // Symmetric functions e1 = a+b+c, e2 = ab+ac+bc, e3 = abc.
    let e1 = val_a.add(&val_b).add(&val_c);
    let e2 = val_a
        .mul(&val_b)
        .add(&val_a.mul(&val_c))
        .add(&val_b.mul(&val_c));
    let e3 = val_a.mul(&val_b).mul(&val_c);
    let symmetric_functions_exact = e1 == Cyc24::rat(rq(1, 2))
        && e2 == Cyc24::from_int(36).add(&s6).mul_rat(&rq(1, 480))
        && e3
            == Cyc24::from_int(444)
                .add(&s6.mul_rat(&ri(59)))
                .mul_rat(&rq(1, 144_000));

    // Agreement C_* = (1/3) sum p_j^2 == (24 - sqrt(6)) / 120, wall W = (8 - 18 C_*)/5 == (88 + 3 sqrt(6))/100.
    let c_actual = sum_p_sq.mul_cyc(&Cyc24::rat(rq(1, 3)));
    let c_target_cyc = Cyc24::from_int(24).sub(&s6).mul_rat(&rq(1, 120));
    let match_floor_exact = c_actual == L1::base(c_target_cyc);

    let f_actual = L1::base(Cyc24::from_int(8))
        .sub(&c_actual.mul_cyc(&Cyc24::from_int(18)))
        .mul_cyc(&Cyc24::rat(rq(1, 5)));
    let w_target_cyc = Cyc24::from_int(88)
        .add(&s6.mul_rat(&ri(3)))
        .mul_rat(&rq(1, 100));
    let wall_score_exact = f_actual == L1::base(w_target_cyc);

    let w_q6 = wall_score_quad6();
    let c_q6 = match_floor_quad6();
    let g_q6 = gap_const_quad6();
    let conversion_identity_exact = wall_from_agreement(&c_q6) == w_q6
        && agreement_from_wall(&w_q6) == c_q6
        && Quadratic::<6>::one().sub(&w_q6).scale(&rq(5, 6)) == g_q6
        && Quadratic::<6>::from_rational(rq(1, 6)).sign() == Ordering::Greater
        && c_q6
            .sub(&Quadratic::<6>::from_rational(rq(1, 6)))
            .is_positive()
        && Quadratic::<6>::from_rational(rq(4, 9))
            .sub(&c_q6)
            .is_positive()
        && Quadratic::<6>::one().sub(&w_q6).is_positive();

    let accepted = triple_is_mub
        && eigenbasis_gram_ok
        && denestings_ok
        && lambda_rank_one_positive
        && cyc120_cross_check_ok
        && overlaps_match_profile
        && democratic_counts == [[2, 2, 2]; 3]
        && eigenvector_feasibility_four_fifths
        && wall_score_exact
        && match_floor_exact
        && conversion_identity_exact
        && symmetric_functions_exact;

    Ok(WallAttainmentReport {
        authority_effect: "None",
        triple_is_mub,
        eigenbasis_gram_ok,
        denestings_ok,
        lambda_rank_one_positive,
        cyc120_cross_check_ok,
        overlaps_checked: triple.len(),
        democratic_counts,
        eigenvector_feasibility_four_fifths,
        wall_score_exact,
        match_floor_exact,
        conversion_identity_exact,
        symmetric_functions_exact,
        accepted,
    })
}

/// Certify the exact mixed-state counterexample `rho = (I_2 / 2) x (e e^*)` (`e = Q_2[:, 0]`),
/// proving Hermiticity, unit trace, purity `1/2`, explicit outer-product PSD `24 rho = u0 u0* + u1 u1*`,
/// uniform `1/6` overlaps on all 18 `T0` columns, and strict separation `1/6 < (24 - sqrt(6))/120`.
pub fn certify_mixed_state_countermodel(
    options: IsolatedWallOptions,
) -> Result<MixedStateCountermodelReport, String> {
    let triple = canonical_triple_t0();
    // Q_2 column 0: e_r = omega^{2 r^2} / sqrt(3) = (1, omega^2, omega^2) / sqrt(3).
    // Negative control (`use_non_unbiased_qutrit_vector`): Q_0 column 0 = (1, 1, 1) / sqrt(3).
    let qutrit_vec: [Cyc24; 3] = if options.use_non_unbiased_qutrit_vector {
        [Cyc24::one(), Cyc24::one(), Cyc24::one()]
    } else {
        [Cyc24::one(), Cyc24::zeta3_pow(2), Cyc24::zeta3_pow(2)]
    };

    // Unnormalized PSD factors u0, u1 such that 24 * rho = u0 u0* + u1 u1*.
    let two = Cyc24::from_int(2);
    let mut u0: [Cyc24; 6] = std::array::from_fn(|_| Cyc24::zero());
    let mut u1: [Cyc24; 6] = std::array::from_fn(|_| Cyc24::zero());
    for r in 0..3 {
        u0[r] = qutrit_vec[r].mul(&two);
        u1[3 + r] = qutrit_vec[r].mul(&two);
    }

    let inv_24 = Cyc24::rat(rq(1, 24));
    let mut rho: [[Cyc24; 6]; 6] =
        std::array::from_fn(|_| std::array::from_fn(|_| Cyc24::zero()));
    for p in 0..6 {
        for q in 0..6 {
            let outer = u0[p].mul(&u0[q].conj()).add(&u1[p].mul(&u1[q].conj()));
            rho[p][q] = outer.mul(&inv_24);
        }
    }
    if options.break_rho_hermiticity {
        rho[0][1] = rho[0][1].add(&Cyc24::rat(rq(1, 12)));
    }

    let mut hermitian = true;
    for p in 0..6 {
        for q in 0..6 {
            if rho[p][q] != rho[q][p].conj() {
                hermitian = false;
            }
        }
    }

    let mut trace = Cyc24::zero();
    for i in 0..6 {
        trace = trace.add(&rho[i][i]);
    }
    let trace_one = trace == Cyc24::one();

    let mut trace_sq = Cyc24::zero();
    for i in 0..6 {
        for j in 0..6 {
            trace_sq = trace_sq.add(&rho[i][j].mul(&rho[j][i]));
        }
    }
    let trace_rho_sq_half = trace_sq == Cyc24::rat(rq(1, 2));

    let twenty_four = Cyc24::from_int(24);
    let mut psd_outer_product_exact = true;
    for p in 0..6 {
        for q in 0..6 {
            let lhs = rho[p][q].mul(&twenty_four);
            let rhs = u0[p].mul(&u0[q].conj()).add(&u1[p].mul(&u1[q].conj()));
            if lhs != rhs {
                psd_outer_product_exact = false;
            }
        }
    }

    let sixth = Cyc24::rat(rq(1, 6));
    let mut uniform_t0_overlaps_one_sixth = true;
    let mut sum_p_sq = Cyc24::zero();
    for col in &triple {
        let mut prob = Cyc24::zero();
        for p in 0..6 {
            for q in 0..6 {
                prob = prob.add(&col[p].conj().mul(&rho[p][q]).mul(&col[q]));
            }
        }
        if prob != sixth {
            uniform_t0_overlaps_one_sixth = false;
        }
        sum_p_sq = sum_p_sq.add(&prob.mul(&prob));
    }
    let agreement = sum_p_sq.mul_rat(&rq(1, 3));
    let agreement_one_sixth = agreement == sixth;

    let strictly_below_pure_floor = match_floor_quad6()
        .sub(&Quadratic::<6>::from_rational(rq(1, 6)))
        .is_positive();

    let accepted = hermitian
        && trace_one
        && trace_rho_sq_half
        && psd_outer_product_exact
        && uniform_t0_overlaps_one_sixth
        && agreement_one_sixth
        && strictly_below_pure_floor;

    Ok(MixedStateCountermodelReport {
        authority_effect: "None",
        hermitian,
        trace_one,
        trace_rho_sq_half,
        psd_outer_product_exact,
        uniform_t0_overlaps_one_sixth,
        agreement_one_sixth,
        strictly_below_pure_floor,
        accepted,
    })
}

// ---------------------------------------------------------------------------
// PSD Polynomial Gram Certificate Verifier ([A], [B], [C1], [C2], [C3])
// ---------------------------------------------------------------------------

pub(crate) struct ParsedQArtifact {
    pub den: BigInt,
    pub tri: Vec<(usize, usize, F4Int)>,
    #[allow(dead_code)]
    pub max_comp_bits: usize,
}

pub(crate) struct ParsedPsdWitness {
    pub w_mat: Vec<Vec<BigInt>>,
    pub k_mat: Vec<Vec<[BigInt; 8]>>,
    pub k_dens: Vec<BigInt>,
    #[allow(dead_code)]
    pub w_bits: usize,
    #[allow(dead_code)]
    pub k_bits: usize,
}

pub(crate) fn parse_q_artifact_bytes(bytes: &[u8]) -> Result<ParsedQArtifact, WallCertError> {
    let doc = parse_json(bytes).map_err(WallCertError::MalformedFormat)?;
    let field = doc
        .get("field")
        .and_then(JsonValue::as_str)
        .map_err(WallCertError::MalformedFormat)?;
    if field != "Q(sqrt2,sqrt3)" {
        return Err(WallCertError::MalformedFormat(format!(
            "unexpected Q field {field:?}"
        )));
    }
    let basis = doc
        .get("basis")
        .and_then(JsonValue::as_array)
        .map_err(WallCertError::MalformedFormat)?;
    let expected_basis = ["1", "sqrt2", "sqrt3", "sqrt6"];
    if basis.len() != 4
        || basis
            .iter()
            .zip(expected_basis.iter())
            .any(|(v, &want)| v.as_str().ok() != Some(want))
    {
        return Err(WallCertError::MalformedFormat(
            "unexpected Q basis order".to_string(),
        ));
    }
    let n = doc
        .get("n")
        .and_then(JsonValue::as_usize)
        .map_err(WallCertError::MalformedFormat)?;
    if n != N_LIFT {
        return Err(WallCertError::MalformedFormat(format!(
            "unexpected Q dimension {n} (expected {N_LIFT})"
        )));
    }
    let den = doc
        .get("denominator")
        .and_then(JsonValue::as_bigint)
        .map_err(WallCertError::MalformedFormat)?;
    if !den.is_positive() {
        return Err(WallCertError::MalformedFormat(
            "Q denominator must be positive".to_string(),
        ));
    }
    let entries = doc
        .get("entries")
        .and_then(JsonValue::as_array)
        .map_err(WallCertError::MalformedFormat)?;
    let mut seen = BTreeSet::new();
    let mut tri = Vec::with_capacity(entries.len());
    let mut max_comp_bits = 1usize;
    for item in entries {
        let row = item.as_array().map_err(WallCertError::MalformedFormat)?;
        if row.len() != 6 {
            return Err(WallCertError::MalformedFormat(
                "Q entry must have length 6".to_string(),
            ));
        }
        let i = row[0].as_usize().map_err(WallCertError::MalformedFormat)?;
        let j = row[1].as_usize().map_err(WallCertError::MalformedFormat)?;
        if i > j || j >= N_LIFT {
            return Err(WallCertError::MalformedFormat(format!(
                "Q entry index out of range: ({i}, {j})"
            )));
        }
        if !seen.insert((i, j)) {
            return Err(WallCertError::MalformedFormat(format!(
                "duplicate Q upper-triangle entry ({i}, {j})"
            )));
        }
        let mut comps = f4_zero();
        for c in 0..4 {
            let val = row[2 + c]
                .as_bigint()
                .map_err(WallCertError::MalformedFormat)?;
            let bits = val.bits() as usize;
            if bits > max_comp_bits {
                max_comp_bits = bits;
            }
            comps[c] = val;
        }
        if f4_is_zero(&comps) {
            return Err(WallCertError::MalformedFormat(format!(
                "explicit zero Q entry at ({i}, {j})"
            )));
        }
        tri.push((i, j, comps));
    }
    Ok(ParsedQArtifact {
        den,
        tri,
        max_comp_bits,
    })
}

pub(crate) fn parse_psd_witness_bytes(bytes: &[u8]) -> Result<ParsedPsdWitness, WallCertError> {
    let doc = parse_json(bytes).map_err(WallCertError::MalformedFormat)?;
    let w_rows = doc
        .get("W")
        .and_then(|v| v.get("entries"))
        .and_then(JsonValue::as_array)
        .map_err(WallCertError::MalformedFormat)?;
    if w_rows.len() != N_LIFT {
        return Err(WallCertError::MalformedFormat(format!(
            "W row count {} != {N_LIFT}",
            w_rows.len()
        )));
    }
    let mut w_mat = Vec::with_capacity(N_LIFT);
    let mut w_bits = 1usize;
    for row in w_rows {
        let cells = row.as_array().map_err(WallCertError::MalformedFormat)?;
        if cells.len() != N_COMP_PUBLISHED {
            return Err(WallCertError::MalformedFormat(format!(
                "W col count {} != {N_COMP_PUBLISHED}",
                cells.len()
            )));
        }
        let mut out_row = Vec::with_capacity(N_COMP_PUBLISHED);
        for cell in cells {
            let val = cell.as_bigint().map_err(WallCertError::MalformedFormat)?;
            w_bits = w_bits.max(val.bits() as usize);
            out_row.push(val);
        }
        w_mat.push(out_row);
    }

    let kern_obj = doc
        .get("kernel")
        .map_err(WallCertError::MalformedFormat)?;
    let k_basis = kern_obj
        .get("basis")
        .and_then(JsonValue::as_array)
        .map_err(WallCertError::MalformedFormat)?;
    let expected_k_basis = [
        "1", "sqrt2", "sqrt3", "sqrt6", "sqrt5", "sqrt10", "sqrt15", "sqrt30",
    ];
    if k_basis.len() != 8
        || k_basis
            .iter()
            .zip(expected_k_basis.iter())
            .any(|(v, &want)| v.as_str().ok() != Some(want))
    {
        return Err(WallCertError::MalformedFormat(
            "unexpected kernel basis".to_string(),
        ));
    }

    let k_rows = kern_obj
        .get("columns")
        .and_then(JsonValue::as_array)
        .map_err(WallCertError::MalformedFormat)?;
    if k_rows.len() != N_LIFT {
        return Err(WallCertError::MalformedFormat(format!(
            "K row count {} != {N_LIFT}",
            k_rows.len()
        )));
    }
    let mut k_mat = Vec::with_capacity(N_LIFT);
    let mut k_bits = 1usize;
    for row in k_rows {
        let cols = row.as_array().map_err(WallCertError::MalformedFormat)?;
        if cols.len() != N_KERN_PUBLISHED {
            return Err(WallCertError::MalformedFormat(format!(
                "K col count {} != {N_KERN_PUBLISHED}",
                cols.len()
            )));
        }
        let mut out_row = Vec::with_capacity(N_KERN_PUBLISHED);
        for entry in cols {
            let comps = entry.as_array().map_err(WallCertError::MalformedFormat)?;
            if comps.len() != 8 {
                return Err(WallCertError::MalformedFormat(
                    "K entry must have 8 components".to_string(),
                ));
            }
            let mut arr: [BigInt; 8] = std::array::from_fn(|_| BigInt::zero());
            for c in 0..8 {
                let val = comps[c]
                    .as_bigint()
                    .map_err(WallCertError::MalformedFormat)?;
                k_bits = k_bits.max(val.bits() as usize);
                arr[c] = val;
            }
            out_row.push(arr);
        }
        k_mat.push(out_row);
    }

    let dens_arr = kern_obj
        .get("dens")
        .and_then(JsonValue::as_array)
        .map_err(WallCertError::MalformedFormat)?;
    if dens_arr.len() != N_KERN_PUBLISHED {
        return Err(WallCertError::MalformedFormat(format!(
            "K dens count {} != {N_KERN_PUBLISHED}",
            dens_arr.len()
        )));
    }
    let mut k_dens = Vec::with_capacity(N_KERN_PUBLISHED);
    for d in dens_arr {
        let val = d.as_bigint().map_err(WallCertError::MalformedFormat)?;
        if !val.is_positive() {
            return Err(WallCertError::MalformedFormat(
                "kernel denominator must be positive".to_string(),
            ));
        }
        k_dens.push(val);
    }

    Ok(ParsedPsdWitness {
        w_mat,
        k_mat,
        k_dens,
        w_bits,
        k_bits,
    })
}

// --- [B] Full symbolic bidegree-(4,4) polynomial identity over CF4 = F4(i) ---

type Cf4Rat = ([Rational; 4], [Rational; 4]);

fn cf4_zero() -> Cf4Rat {
    (
        std::array::from_fn(|_| Rational::zero()),
        std::array::from_fn(|_| Rational::zero()),
    )
}

fn cf4_one() -> Cf4Rat {
    let mut out = cf4_zero();
    out.0[0] = Rational::one();
    out
}

fn f4_rat_mul(a: &[Rational; 4], b: &[Rational; 4]) -> [Rational; 4] {
    let mut out: [Rational; 4] = std::array::from_fn(|_| Rational::zero());
    for (i, ai) in a.iter().enumerate() {
        if ai.is_zero() {
            continue;
        }
        for (j, bj) in b.iter().enumerate() {
            if bj.is_zero() {
                continue;
            }
            let (idx, mult) = f4_index_product(i, j);
            out[idx] += ai * bj * ri(mult);
        }
    }
    out
}

fn cf4_add(a: &Cf4Rat, b: &Cf4Rat) -> Cf4Rat {
    (
        std::array::from_fn(|i| &a.0[i] + &b.0[i]),
        std::array::from_fn(|i| &a.1[i] + &b.1[i]),
    )
}

fn cf4_mul(a: &Cf4Rat, b: &Cf4Rat) -> Cf4Rat {
    let re1 = f4_rat_mul(&a.0, &b.0);
    let re2 = f4_rat_mul(&a.1, &b.1);
    let im1 = f4_rat_mul(&a.0, &b.1);
    let im2 = f4_rat_mul(&a.1, &b.0);
    (
        std::array::from_fn(|i| &re1[i] - &re2[i]),
        std::array::from_fn(|i| &im1[i] + &im2[i]),
    )
}

fn cf4_conj(a: &Cf4Rat) -> Cf4Rat {
    (a.0.clone(), std::array::from_fn(|i| -&a.1[i]))
}

fn cf4_is_zero(a: &Cf4Rat) -> bool {
    a.0.iter().all(Rational::is_zero) && a.1.iter().all(Rational::is_zero)
}

fn build_triple_cf4() -> [[Cf4Rat; 6]; 18] {
    let mut inv_s2 = cf4_zero();
    inv_s2.0[1] = rq(1, 2);
    let mut neg_inv_s2 = cf4_zero();
    neg_inv_s2.0[1] = rq(-1, 2);
    let mut inv_s3 = cf4_zero();
    inv_s3.0[2] = rq(1, 3);
    let mut imag = cf4_zero();
    imag.1[0] = Rational::one();
    let mut neg_imag = cf4_zero();
    neg_imag.1[0] = ri(-1);
    let mut omega = cf4_zero();
    omega.0[0] = rq(-1, 2);
    omega.1[2] = rq(1, 2);

    let omega_pow = |k: usize| -> Cf4Rat {
        let mut acc = cf4_one();
        for _ in 0..(k % 3) {
            acc = cf4_mul(&acc, &omega);
        }
        acc
    };

    let z2 = [[cf4_one(), cf4_zero()], [cf4_zero(), cf4_one()]];
    let x2 = [[inv_s2.clone(), inv_s2.clone()], [inv_s2.clone(), neg_inv_s2]];
    let y2 = [
        [inv_s2.clone(), inv_s2.clone()],
        [cf4_mul(&imag, &inv_s2), cf4_mul(&neg_imag, &inv_s2)],
    ];
    let z3: [[Cf4Rat; 3]; 3] = std::array::from_fn(|j| {
        std::array::from_fn(|m| if j == m { cf4_one() } else { cf4_zero() })
    });
    let q0: [[Cf4Rat; 3]; 3] = std::array::from_fn(|j| {
        std::array::from_fn(|m| cf4_mul(&omega_pow(j * m), &inv_s3))
    });
    let q1: [[Cf4Rat; 3]; 3] = std::array::from_fn(|j| {
        std::array::from_fn(|m| cf4_mul(&omega_pow(j * j + m * j), &inv_s3))
    });

    let pairs = [(&z2, &z3), (&x2, &q0), (&y2, &q1)];
    let mut cols: [[Cf4Rat; 6]; 18] = std::array::from_fn(|_| std::array::from_fn(|_| cf4_zero()));
    let mut idx = 0usize;
    for (b2, b3) in pairs {
        for m2 in 0..2 {
            for m3 in 0..3 {
                for j2 in 0..2 {
                    for j3 in 0..3 {
                        cols[idx][3 * j2 + j3] = cf4_mul(&b2[j2][m2], &b3[j3][m3]);
                    }
                }
                idx += 1;
            }
        }
    }
    cols
}

fn form_mul(
    f: &BTreeMap<(Vec<u8>, Vec<u8>), Cf4Rat>,
    g: &BTreeMap<(Vec<u8>, Vec<u8>), Cf4Rat>,
) -> BTreeMap<(Vec<u8>, Vec<u8>), Cf4Rat> {
    let mut out: BTreeMap<(Vec<u8>, Vec<u8>), Cf4Rat> = BTreeMap::new();
    for ((a1, b1), c1) in f {
        for ((a2, b2), c2) in g {
            let mut a = a1.clone();
            a.extend_from_slice(a2);
            a.sort_unstable();
            let mut b = b1.clone();
            b.extend_from_slice(b2);
            b.sort_unstable();
            let prod = cf4_mul(c1, c2);
            out.entry((a, b))
                .and_modify(|e| *e = cf4_add(e, &prod))
                .or_insert(prod);
        }
    }
    out
}

fn build_rhs_form_t0() -> BTreeMap<([u8; 4], [u8; 4]), Cf4Rat> {
    let cols = build_triple_cf4();
    let mut norm2: BTreeMap<(Vec<u8>, Vec<u8>), Cf4Rat> = BTreeMap::new();
    for i in 0u8..6 {
        norm2.insert((vec![i], vec![i]), cf4_one());
    }
    let n4 = form_mul(&norm2, &norm2);
    let mut g: BTreeMap<(Vec<u8>, Vec<u8>), Cf4Rat> = BTreeMap::new();
    let mut neg_sixth = cf4_zero();
    neg_sixth.0[0] = rq(-1, 6);
    for w in &cols {
        let mut bj: BTreeMap<(Vec<u8>, Vec<u8>), Cf4Rat> = BTreeMap::new();
        for i in 0..6 {
            for k in 0..6 {
                let c = cf4_mul(&cf4_conj(&w[i]), &w[k]);
                if !cf4_is_zero(&c) {
                    bj.insert((vec![i as u8], vec![k as u8]), c);
                }
            }
        }
        for i in 0u8..6 {
            bj.entry((vec![i], vec![i]))
                .and_modify(|e| *e = cf4_add(e, &neg_sixth))
                .or_insert_with(|| neg_sixth.clone());
        }
        let bj2 = form_mul(&bj, &bj);
        for (key, val) in bj2 {
            g.entry(key)
                .and_modify(|e| *e = cf4_add(e, &val))
                .or_insert(val);
        }
    }
    // Subtract c * |v|^4 where c = (4 - sqrt(6)) / 40.
    let mut minus_c = cf4_zero();
    minus_c.0[0] = rq(-1, 10);
    minus_c.0[3] = rq(1, 40);
    for (key, val) in &n4 {
        let scaled = cf4_mul(&minus_c, val);
        g.entry(key.clone())
            .and_modify(|e| *e = cf4_add(e, &scaled))
            .or_insert(scaled);
    }
    let full = form_mul(&g, &n4);
    let mut fixed = BTreeMap::new();
    for ((a, b), val) in full {
        if !cf4_is_zero(&val) {
            fixed.insert(([a[0], a[1], a[2], a[3]], [b[0], b[1], b[2], b[3]]), val);
        }
    }
    fixed
}

fn verify_symbolic_identity_t0(qa: &ParsedQArtifact) -> Result<usize, WallCertError> {
    let rhs = build_rhs_form_t0();
    let mut pairs21 = Vec::with_capacity(21);
    for i in 0u8..6 {
        for j in i..6 {
            pairs21.push((i, j));
        }
    }
    let mut iu21 = Vec::with_capacity(210);
    for i in 0usize..21 {
        for j in (i + 1)..21 {
            iu21.push((i, j));
        }
    }
    let mut half_s2_re = cf4_zero();
    half_s2_re.0[1] = rq(1, 2);
    let mut minus_i_half_s2 = cf4_zero();
    minus_i_half_s2.1[1] = rq(-1, 2);
    let mut plus_i_half_s2 = cf4_zero();
    plus_i_half_s2.1[1] = rq(1, 2);

    let mut terms: Vec<Vec<(usize, usize, Cf4Rat)>> = Vec::with_capacity(N_LIFT);
    for a in 0..21 {
        terms.push(vec![(a, a, cf4_one())]);
    }
    for &(i, j) in &iu21 {
        terms.push(vec![(i, j, half_s2_re.clone()), (j, i, half_s2_re.clone())]);
    }
    for &(i, j) in &iu21 {
        terms.push(vec![
            (i, j, minus_i_half_s2.clone()),
            (j, i, plus_i_half_s2.clone()),
        ]);
    }

    let e2: Vec<usize> = pairs21
        .iter()
        .map(|&(i, j)| if i == j { 0 } else { 1 })
        .collect();
    let mut lhs: BTreeMap<([u8; 4], [u8; 4]), [BigInt; 8]> = BTreeMap::new();

    for &(a, b, ref comps) in &qa.tri {
        let mult: i64 = if a == b { 1 } else { 2 };
        for (p, q, ca) in &terms[a] {
            for (r, t, cb) in &terms[b] {
                let w = cf4_mul(ca, cb);
                let e = e2[*p] + e2[*r] + e2[*q] + e2[*t];
                let mut sq: [Rational; 4] = std::array::from_fn(|_| Rational::zero());
                sq[e % 2] = ri((1i64 << (e / 2)) * mult * LHS_SCALE);
                let wre = if w.0.iter().any(|x| !x.is_zero()) {
                    Some(f4_rat_mul(&w.0, &sq))
                } else {
                    None
                };
                let wim = if w.1.iter().any(|x| !x.is_zero()) {
                    Some(f4_rat_mul(&w.1, &sq))
                } else {
                    None
                };
                let mut alpha = [pairs21[*p].0, pairs21[*p].1, pairs21[*r].0, pairs21[*r].1];
                alpha.sort_unstable();
                let mut beta = [pairs21[*q].0, pairs21[*q].1, pairs21[*t].0, pairs21[*t].1];
                beta.sort_unstable();
                let acc = lhs
                    .entry((alpha, beta))
                    .or_insert_with(|| std::array::from_fn(|_| BigInt::zero()));
                for (wpart, off) in [(wre, 0usize), (wim, 4usize)] {
                    if let Some(wp) = wpart {
                        for (cw, x) in wp.iter().enumerate() {
                            if x.is_zero() {
                                continue;
                            }
                            if !x.denom().is_one() {
                                return Err(WallCertError::MalformedFormat(
                                    "LHS scale did not clear weight denominator".to_string(),
                                ));
                            }
                            let xi = x.numer();
                            for (cq, nq) in comps.iter().enumerate() {
                                if !nq.is_zero() {
                                    let (k, m) = f4_index_product(cq, cw);
                                    acc[off + k] += nq * xi * m;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let den_l = &qa.den * BigInt::from(LHS_SCALE);
    let mut keys: BTreeSet<([u8; 4], [u8; 4])> = BTreeSet::new();
    keys.extend(lhs.keys().copied());
    keys.extend(rhs.keys().copied());
    let zero8: [BigInt; 8] = std::array::from_fn(|_| BigInt::zero());
    let zero_cf4 = cf4_zero();

    for key in &keys {
        let li = lhs.get(key).unwrap_or(&zero8);
        let rc = rhs.get(key).unwrap_or(&zero_cf4);
        for c in 0..8 {
            let rv = if c < 4 { &rc.0[c] } else { &rc.1[c - 4] };
            if &li[c] * rv.denom() != rv.numer() * &den_l {
                return Err(WallCertError::IdentityMismatch {
                    key_desc: format!("{key:?}"),
                    component: c,
                });
            }
        }
    }
    Ok(keys.len())
}

// --- [C1]/[C2]/[C3] Packed exact congruence, kernel kill, SDD, and mod-p full rank ---

fn max_bits_f4_tri(q_upper: &[(usize, usize, F4Int)]) -> usize {
    let mut max_bits = 1usize;
    for (_, _, comps) in q_upper {
        for x in comps {
            max_bits = max_bits.max(x.bits() as usize);
        }
    }
    max_bits
}

fn max_bits_matrix(mat: &[Vec<BigInt>]) -> usize {
    let mut max_bits = 1usize;
    for row in mat {
        for x in row {
            max_bits = max_bits.max(x.bits() as usize);
        }
    }
    max_bits
}

fn build_packed_q(
    n_lift: usize,
    q_upper: &[(usize, usize, F4Int)],
    sh: usize,
) -> Result<Vec<Vec<BigInt>>, WallCertError> {
    let mut rows = vec![vec![BigInt::zero(); n_lift]; n_lift];
    for (i, j, comps) in q_upper {
        if *i > *j || *j >= n_lift {
            return Err(WallCertError::MalformedFormat(format!(
                "Q entry ({i}, {j}) out of range for dimension {n_lift}"
            )));
        }
        let packed = pack4(comps, sh);
        rows[*i][*j] = packed.clone();
        rows[*j][*i] = packed;
    }
    Ok(rows)
}

/// Compute exact `S = W^T Q W` in `Z[sqrt(2), sqrt(3)]` via balanced base-`2^sh` packing.
pub(crate) fn compute_packed_congruence_s(
    n_lift: usize,
    n_comp: usize,
    q_upper: &[(usize, usize, F4Int)],
    w_mat: &[Vec<BigInt>],
) -> Result<Vec<Vec<F4Int>>, WallCertError> {
    if w_mat.len() != n_lift || w_mat.iter().any(|row| row.len() != n_comp) {
        return Err(WallCertError::MalformedFormat(format!(
            "W shape mismatch: expected ({n_lift}, {n_comp})"
        )));
    }
    let q_bits = max_bits_f4_tri(q_upper);
    let w_bits = max_bits_matrix(w_mat);
    let dim_bits = (usize::BITS - n_lift.leading_zeros()) as usize;
    let sh = q_bits + 2 * w_bits + 2 * dim_bits + 12;
    let prows = build_packed_q(n_lift, q_upper, sh)?;

    let mut wcols = vec![vec![BigInt::zero(); n_lift]; n_comp];
    for b in 0..n_lift {
        for j in 0..n_comp {
            wcols[j][b] = w_mat[b][j].clone();
        }
    }

    let mut s_mat = vec![vec![f4_zero(); n_comp]; n_comp];
    for j in 0..n_comp {
        let wj = &wcols[j];
        let mut tcol = Vec::with_capacity(n_lift);
        for a in 0..n_lift {
            let mut acc = BigInt::zero();
            for b in 0..n_lift {
                if !prows[a][b].is_zero() && !wj[b].is_zero() {
                    acc += &prows[a][b] * &wj[b];
                }
            }
            tcol.push(acc);
        }
        for i in 0..n_comp {
            let mut acc = BigInt::zero();
            for a in 0..n_lift {
                if !wcols[i][a].is_zero() && !tcol[a].is_zero() {
                    acc += &wcols[i][a] * &tcol[a];
                }
            }
            s_mat[i][j] = unpack4(acc, sh).map_err(WallCertError::MalformedFormat)?;
        }
    }
    Ok(s_mat)
}

fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    const SMALL: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for &p in &SMALL {
        if n == p {
            return true;
        }
        if n % p == 0 {
            return false;
        }
    }
    let mut d = n - 1;
    let mut s = 0u32;
    while d & 1 == 0 {
        d >>= 1;
        s += 1;
    }
    for &a in &SMALL {
        let mut x = pow_mod_u64(a % n, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        let mut witness_composite = true;
        for _ in 1..s {
            x = ((x as u128 * x as u128) % n as u128) as u64;
            if x == n - 1 {
                witness_composite = false;
                break;
            }
        }
        if witness_composite {
            return false;
        }
    }
    true
}

pub(crate) fn pow_mod_u64(base: u64, mut exp: u64, modulus: u64) -> u64 {
    let mut result = 1u128;
    let mut b = (base % modulus) as u128;
    let m = modulus as u128;
    while exp > 0 {
        if exp & 1 == 1 {
            result = (result * b) % m;
        }
        b = (b * b) % m;
        exp >>= 1;
    }
    result as u64
}

fn embedding_primes_120(count: usize, below: u64) -> Vec<u64> {
    let mut out = Vec::with_capacity(count);
    let mut n = below - (below % 120) - 1;
    while out.len() < count && n > 120 {
        if is_prime_u64(n) {
            out.push(n);
        }
        n -= 120;
    }
    out
}

fn det_nonzero_mod_p(
    n_lift: usize,
    n_comp: usize,
    n_kern: usize,
    w_mat: &[Vec<BigInt>],
    k_mat: &[Vec<[BigInt; 8]>],
    k_dens: &[BigInt],
    prime: u64,
) -> Result<bool, WallCertError> {
    let p = prime as u128;
    let exp = (prime + 1) / 4;
    let r2 = pow_mod_u64(2, exp, prime) as u128;
    let r3 = pow_mod_u64(3, exp, prime) as u128;
    let r5 = pow_mod_u64(5, exp, prime) as u128;
    if (r2 * r2) % p != 2 || (r3 * r3) % p != 3 || (r5 * r5) % p != 5 {
        return Err(WallCertError::MalformedFormat(format!(
            "embedding prime {prime} failed quadratic-residue square root check"
        )));
    }
    let r6 = (r2 * r3) % p;
    let bas: [u128; 8] = [
        1,
        r2,
        r3,
        r6,
        r5,
        (r2 * r5) % p,
        (r3 * r5) % p,
        (r6 * r5) % p,
    ];
    let mut den_inv = Vec::with_capacity(n_kern);
    for d in k_dens {
        let d_mod = mod_floor_bigint_u64(d, prime);
        if d_mod == 0 {
            return Ok(false);
        }
        den_inv.push(pow_mod_u64(d_mod, prime - 2, prime) as u128);
    }

    let mut rows = vec![vec![0u64; n_lift]; n_lift];
    for b in 0..n_lift {
        for c in 0..n_comp {
            rows[b][c] = mod_floor_bigint_u64(&w_mat[b][c], prime);
        }
        for col in 0..n_kern {
            let mut v = 0u128;
            for idx in 0..8 {
                let comp = mod_floor_bigint_u64(&k_mat[b][col][idx], prime) as u128;
                v = (v + comp * bas[idx]) % p;
            }
            rows[b][n_comp + col] = ((v * den_inv[col]) % p) as u64;
        }
    }

    for c in 0..n_lift {
        let Some(piv) = (c..n_lift).find(|&r| rows[r][c] != 0) else {
            return Ok(false);
        };
        if piv != c {
            rows.swap(c, piv);
        }
        let inv = pow_mod_u64(rows[c][c], prime - 2, prime) as u128;
        for entry in rows[c].iter_mut().skip(c) {
            *entry = ((*entry as u128 * inv) % p) as u64;
        }
        let pivot_row = rows[c][c..].to_vec();
        for row in rows.iter_mut().skip(c + 1) {
            let f = row[c] as u128;
            if f != 0 {
                for (offset, &pv) in pivot_row.iter().enumerate() {
                    let cur = row[c + offset] as u128;
                    let sub = (f * pv as u128) % p;
                    row[c + offset] = ((cur + p - sub) % p) as u64;
                }
            }
        }
    }
    Ok(true)
}

/// Parameterized exact `[C1]` (`Q K = 0`), `[C2]` (`S = W^T Q W` symmetric, positive diagonal,
/// SDD via exact `F4Int` signs), and `[C3]` (`det([W|K]) != 0 mod p`) verifier.
///
/// Returns `(weakest_margin_row, determinant_prime)`.
pub fn verify_psd_congruence_blocks(
    n_lift: usize,
    n_comp: usize,
    n_kern: usize,
    q_upper: &[(usize, usize, F4Int)],
    w_mat: &[Vec<BigInt>],
    k_mat: &[Vec<[BigInt; 8]>],
    k_dens: &[BigInt],
) -> Result<(usize, u64), WallCertError> {
    if n_comp + n_kern != n_lift {
        return Err(WallCertError::MalformedFormat(format!(
            "n_comp ({n_comp}) + n_kern ({n_kern}) != n_lift ({n_lift})"
        )));
    }
    if w_mat.len() != n_lift || w_mat.iter().any(|r| r.len() != n_comp) {
        return Err(WallCertError::MalformedFormat("invalid W dimensions".to_string()));
    }
    if k_mat.len() != n_lift || k_mat.iter().any(|r| r.len() != n_kern) || k_dens.len() != n_kern {
        return Err(WallCertError::MalformedFormat("invalid K dimensions".to_string()));
    }
    if k_dens.iter().any(|d| !d.is_positive()) {
        return Err(WallCertError::MalformedFormat(
            "kernel denominator must be positive".to_string(),
        ));
    }

    let q_bits = max_bits_f4_tri(q_upper);
    let w_bits = max_bits_matrix(w_mat);
    let mut k_bits = 1usize;
    for row in k_mat {
        for cell in row {
            for x in cell {
                k_bits = k_bits.max(x.bits() as usize);
            }
        }
    }
    let dim_bits = (usize::BITS - n_lift.leading_zeros()) as usize;
    let sh = q_bits + 2 * w_bits.max(k_bits) + 2 * dim_bits + 12;
    let prows = build_packed_q(n_lift, q_upper, sh)?;

    // [C1] Exact kernel annihilation: Q K == 0 over Q(sqrt(2), sqrt(3), sqrt(5)).
    for col in 0..n_kern {
        let mut acc: Vec<[BigInt; 8]> = vec![std::array::from_fn(|_| BigInt::zero()); n_lift];
        for half in 0..2 {
            for cj in 0..4 {
                let kvec: Vec<&BigInt> = (0..n_lift).map(|b| &k_mat[b][col][4 * half + cj]).collect();
                if kvec.iter().all(|v| v.is_zero()) {
                    continue;
                }
                for a in 0..n_lift {
                    let mut dot = BigInt::zero();
                    for b in 0..n_lift {
                        if !prows[a][b].is_zero() && !kvec[b].is_zero() {
                            dot += &prows[a][b] * kvec[b];
                        }
                    }
                    if !dot.is_zero() {
                        let digits = unpack4(dot, sh).map_err(WallCertError::MalformedFormat)?;
                        for cq in 0..4 {
                            if !digits[cq].is_zero() {
                                let (idx, mult) = f4_index_product(cq, cj);
                                acc[a][4 * half + idx] += &digits[cq] * mult;
                            }
                        }
                    }
                }
            }
        }
        for (row, entry) in acc.iter().enumerate() {
            if entry.iter().any(|x| !x.is_zero()) {
                return Err(WallCertError::KernelNonZero { col, row });
            }
        }
    }

    // [C2] Exact S = W^T Q W symmetry + positive diagonal + strict diagonal dominance.
    let s_mat = compute_packed_congruence_s(n_lift, n_comp, q_upper, w_mat)?;
    for i in 0..n_comp {
        for j in (i + 1)..n_comp {
            if s_mat[i][j] != s_mat[j][i] {
                return Err(WallCertError::ComplementNotSymmetric { row: i, col: j });
            }
        }
    }
    let mut worst: Option<(F4Int, F4Int, usize)> = None;
    for i in 0..n_comp {
        if f4_exact_sign(&s_mat[i][i]) != Ordering::Greater {
            return Err(WallCertError::ComplementNotSdd { row: i });
        }
        let mut row_abs = f4_zero();
        for j in 0..n_comp {
            if j == i {
                continue;
            }
            match f4_exact_sign(&s_mat[i][j]) {
                Ordering::Greater => row_abs = f4_add(&row_abs, &s_mat[i][j]),
                Ordering::Less => row_abs = f4_sub(&row_abs, &s_mat[i][j]),
                Ordering::Equal => {}
            }
        }
        let margin = f4_sub(&s_mat[i][i], &row_abs);
        if f4_exact_sign(&margin) != Ordering::Greater {
            return Err(WallCertError::ComplementNotSdd { row: i });
        }
        let is_smaller = match &worst {
            None => true,
            Some((w_margin, w_diag, _)) => {
                let diff = f4_sub(&f4_mul(&margin, w_diag), &f4_mul(w_margin, &s_mat[i][i]));
                f4_exact_sign(&diff) == Ordering::Less
            }
        };
        if is_smaller {
            worst = Some((margin, s_mat[i][i].clone(), i));
        }
    }
    let weakest_row = worst
        .map(|(_, _, idx)| idx)
        .ok_or_else(|| WallCertError::MalformedFormat("empty complement block".to_string()))?;

    // [C3] Full rank of [W | K] via explicit splitting prime p == -1 (mod 120).
    let mut det_prime = None;
    for prime in embedding_primes_120(8, 1u64 << 26) {
        if det_nonzero_mod_p(n_lift, n_comp, n_kern, w_mat, k_mat, k_dens, prime)? {
            det_prime = Some(prime);
            break;
        }
    }
    let determinant_prime = det_prime.ok_or(WallCertError::SpanSingularAllPrimes)?;
    Ok((weakest_row, determinant_prime))
}

/// Full fail-closed verifier for the external Zenodo `global-wall-certificate` artifacts
/// (`global-wall-certificate-Q-exact.json[.gz]` and `global-wall-certificate-psd-witness.json`).
pub fn verify_t0_psd_certificate_dir(
    evidence_dir: &Path,
    require_published_digests: bool,
) -> Result<PsdCertificateReport, WallCertError> {
    let q_plain = evidence_dir.join("global-wall-certificate-Q-exact.json");
    let q_gz = evidence_dir.join("global-wall-certificate-Q-exact.json.gz");
    let psd_path = evidence_dir.join("global-wall-certificate-psd-witness.json");

    let q_json_bytes = if q_plain.exists() {
        let bytes = std::fs::read(&q_plain)
            .map_err(|err| WallCertError::MalformedFormat(format!("read failed: {err}")))?;
        if require_published_digests {
            let actual = sha256_hex(&bytes);
            if actual != Q_EXACT_JSON_SHA256 {
                return Err(WallCertError::DigestMismatch {
                    file: q_plain.display().to_string(),
                    expected: Q_EXACT_JSON_SHA256.to_string(),
                    actual,
                });
            }
        }
        bytes
    } else if q_gz.exists() {
        let gz_bytes = std::fs::read(&q_gz)
            .map_err(|err| WallCertError::MalformedFormat(format!("read failed: {err}")))?;
        if require_published_digests {
            let actual_gz = sha256_hex(&gz_bytes);
            if actual_gz != Q_EXACT_GZ_SHA256 {
                return Err(WallCertError::DigestMismatch {
                    file: q_gz.display().to_string(),
                    expected: Q_EXACT_GZ_SHA256.to_string(),
                    actual: actual_gz,
                });
            }
        }
        let decompressed = gunzip_bytes(&gz_bytes).map_err(WallCertError::MalformedFormat)?;
        if require_published_digests {
            let actual_json = sha256_hex(&decompressed);
            if actual_json != Q_EXACT_JSON_SHA256 {
                return Err(WallCertError::DigestMismatch {
                    file: format!("{} (decompressed)", q_gz.display()),
                    expected: Q_EXACT_JSON_SHA256.to_string(),
                    actual: actual_json,
                });
            }
        }
        decompressed
    } else {
        return Err(WallCertError::MissingArtifact {
            expected_path: q_gz.display().to_string(),
            expected_sha256: Q_EXACT_GZ_SHA256,
        });
    };

    if !psd_path.exists() {
        return Err(WallCertError::MissingArtifact {
            expected_path: psd_path.display().to_string(),
            expected_sha256: PSD_WITNESS_SHA256,
        });
    }
    let psd_bytes = std::fs::read(&psd_path)
        .map_err(|err| WallCertError::MalformedFormat(format!("read failed: {err}")))?;
    if require_published_digests {
        let actual_psd = sha256_hex(&psd_bytes);
        if actual_psd != PSD_WITNESS_SHA256 {
            return Err(WallCertError::DigestMismatch {
                file: psd_path.display().to_string(),
                expected: PSD_WITNESS_SHA256.to_string(),
                actual: actual_psd,
            });
        }
    }

    let qa = parse_q_artifact_bytes(&q_json_bytes)?;
    let pw = parse_psd_witness_bytes(&psd_bytes)?;
    let identity_monomials = verify_symbolic_identity_t0(&qa)?;
    let (weakest_margin_row, determinant_prime) = verify_psd_congruence_blocks(
        N_LIFT,
        N_COMP_PUBLISHED,
        N_KERN_PUBLISHED,
        &qa.tri,
        &pw.w_mat,
        &pw.k_mat,
        &pw.k_dens,
    )?;

    Ok(PsdCertificateReport {
        authority_effect: "None",
        q_entries: qa.tri.len(),
        identity_monomials,
        kernel_columns: N_KERN_PUBLISHED,
        positive_complement_rows: N_COMP_PUBLISHED,
        weakest_margin_row,
        determinant_prime,
        accepted: true,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn repo_root() -> PathBuf {
        super::experiments_root()
    }

    #[test]
    fn t0_wall_attainment_and_cyc120_cross_check_pass() {
        let report = certify_t0_wall_attainment(IsolatedWallOptions::default())
            .expect("t0 wall attainment");
        assert_eq!(report.authority_effect, "None");
        assert!(report.triple_is_mub);
        assert!(report.eigenbasis_gram_ok);
        assert!(report.denestings_ok);
        assert!(report.lambda_rank_one_positive);
        assert!(report.cyc120_cross_check_ok);
        assert_eq!(report.overlaps_checked, 18);
        assert_eq!(report.democratic_counts, [[2, 2, 2]; 3]);
        assert!(report.eigenvector_feasibility_four_fifths);
        assert!(report.wall_score_exact);
        assert!(report.match_floor_exact);
        assert!(report.conversion_identity_exact);
        assert!(report.symmetric_functions_exact);
        assert!(report.accepted);
    }

    #[test]
    fn mixed_state_countermodel_achieves_one_sixth_below_pure_floor() {
        let report = certify_mixed_state_countermodel(IsolatedWallOptions::default())
            .expect("mixed state countermodel");
        assert_eq!(report.authority_effect, "None");
        assert!(report.hermitian);
        assert!(report.trace_one);
        assert!(report.trace_rho_sq_half);
        assert!(report.psd_outer_product_exact);
        assert!(report.uniform_t0_overlaps_one_sixth);
        assert!(report.agreement_one_sixth);
        assert!(report.strictly_below_pure_floor);
        assert!(report.accepted);
    }

    #[test]
    fn wall_attainment_rejects_corrupted_phase_or_triple() {
        let bad_phase = certify_t0_wall_attainment(IsolatedWallOptions {
            corrupt_witness_phase: true,
            ..Default::default()
        })
        .expect("report returned");
        assert!(!bad_phase.lambda_rank_one_positive);
        assert!(!bad_phase.accepted);

        let bad_triple = certify_t0_wall_attainment(IsolatedWallOptions {
            corrupt_triple_entry: true,
            ..Default::default()
        })
        .expect("report returned");
        assert!(!bad_triple.triple_is_mub);
        assert!(!bad_triple.accepted);
    }

    #[test]
    fn mixed_state_rejects_q0_vector_and_non_hermitian_mutation() {
        let bad_vec = certify_mixed_state_countermodel(IsolatedWallOptions {
            use_non_unbiased_qutrit_vector: true,
            ..Default::default()
        })
        .expect("report returned");
        assert!(bad_vec.hermitian);
        assert!(bad_vec.trace_one);
        assert!(bad_vec.psd_outer_product_exact);
        assert!(!bad_vec.uniform_t0_overlaps_one_sixth);
        assert!(!bad_vec.agreement_one_sixth);
        assert!(!bad_vec.accepted);

        let bad_herm = certify_mixed_state_countermodel(IsolatedWallOptions {
            break_rho_hermiticity: true,
            ..Default::default()
        })
        .expect("report returned");
        assert!(!bad_herm.hermitian);
        assert!(!bad_herm.psd_outer_product_exact);
        assert!(!bad_herm.accepted);
    }

    #[test]
    fn psd_congruence_passes_synthetic_sdd_and_rejects_mutations() {
        // 4x4 PSD matrix over Z[sqrt(2), sqrt(3)] with 3D strictly positive complement and 1D kernel.
        // Build Q_top3 = diag(10 + sqrt(2), 12 + sqrt(3), 14 + sqrt(6)) + tiny symmetric coupling,
        // and extend by kernel vector k = (1, 0, 0, -1) (over Q(sqrt(2), sqrt(3), sqrt(5)) scaled by sqrt(5)):
        // Q = P^T D P where row 3 = row 0, col 3 = col 0.
        // Let's take D on indices 0..3:
        // D00 = 20 + 2 sqrt(2), D11 = 30 + 3 sqrt(3), D22 = 40 + 4 sqrt(6), D01 = 1 + sqrt(2), D12 = -1 + sqrt(3).
        // Put Q = [D00, D01, 0, D00; D01, D11, D12, D01; 0, D12, D22, 0; D00, D01, 0, D00].
        // Then k = [1, 0, 0, -1] (multiplied by 1 + sqrt(5) in the 8D basis) satisfies Q k = 0 identically!
        let d00 = f4_from_i64([20, 2, 0, 0]);
        let d11 = f4_from_i64([30, 0, 3, 0]);
        let d22 = f4_from_i64([40, 0, 0, 4]);
        let d01 = f4_from_i64([1, 1, 0, 0]);
        let d12 = f4_from_i64([-1, 0, 1, 0]);
        let q_upper = vec![
            (0, 0, d00.clone()),
            (0, 1, d01.clone()),
            (0, 3, d00.clone()),
            (1, 1, d11.clone()),
            (1, 2, d12.clone()),
            (1, 3, d01.clone()),
            (2, 2, d22.clone()),
            (3, 3, d00.clone()),
        ];
        // W = first 3 standard basis vectors (4x3).
        let w_mat = vec![
            vec![BigInt::from(1), BigInt::from(0), BigInt::from(0)],
            vec![BigInt::from(0), BigInt::from(1), BigInt::from(0)],
            vec![BigInt::from(0), BigInt::from(0), BigInt::from(1)],
            vec![BigInt::from(0), BigInt::from(0), BigInt::from(0)],
        ];
        // K = 1 column: (1 + sqrt(5)) * [1, 0, 0, -1]^T / 3.
        let one_plus_s5 = [
            BigInt::from(1),
            BigInt::zero(),
            BigInt::zero(),
            BigInt::zero(),
            BigInt::from(1),
            BigInt::zero(),
            BigInt::zero(),
            BigInt::zero(),
        ];
        let neg_one_plus_s5: [BigInt; 8] = std::array::from_fn(|i| -&one_plus_s5[i]);
        let zero8: [BigInt; 8] = std::array::from_fn(|_| BigInt::zero());
        let k_mat = vec![
            vec![one_plus_s5.clone()],
            vec![zero8.clone()],
            vec![zero8.clone()],
            vec![neg_one_plus_s5],
        ];
        let k_dens = vec![BigInt::from(3)];

        let (weakest_row, det_prime) =
            verify_psd_congruence_blocks(4, 3, 1, &q_upper, &w_mat, &k_mat, &k_dens)
                .expect("synthetic PSD congruence must pass");
        assert_eq!(weakest_row, 0);
        assert_eq!(det_prime, 67_108_439);

        // Mutation (a): corrupt kernel entry -> KernelNonZero.
        let mut bad_k = k_mat.clone();
        bad_k[1][0][0] = BigInt::from(1);
        assert!(matches!(
            verify_psd_congruence_blocks(4, 3, 1, &q_upper, &w_mat, &bad_k, &k_dens),
            Err(WallCertError::KernelNonZero { col: 0, .. })
        ));

        // Mutation (b): inflate off-diagonal D01 beyond D00 to break SDD -> ComplementNotSdd.
        let mut bad_q = q_upper.clone();
        bad_q[1].2 = f4_from_i64([25, 0, 0, 0]);
        bad_q[5].2 = f4_from_i64([25, 0, 0, 0]);
        assert!(matches!(
            verify_psd_congruence_blocks(4, 3, 1, &bad_q, &w_mat, &k_mat, &k_dens),
            Err(WallCertError::ComplementNotSdd { row: 0 })
        ));

        // Mutation (c): make [W | K] singular by setting K to the zero vector (still killed by Q) -> SpanSingularAllPrimes.
        let zero_k = vec![vec![zero8.clone()]; 4];
        assert!(matches!(
            verify_psd_congruence_blocks(4, 3, 1, &q_upper, &w_mat, &zero_k, &k_dens),
            Err(WallCertError::SpanSingularAllPrimes)
        ));
    }

    #[test]
    fn missing_external_q_certificate_fails_closed() {
        let ev_dir = repo_root()
            .join("kits/isolated-wall/evidence");
        let result = verify_t0_psd_certificate_dir(&ev_dir, true);
        assert!(matches!(
            result,
            Err(WallCertError::MissingArtifact {
                expected_sha256,
                ..
            }) if expected_sha256 == Q_EXACT_GZ_SHA256
        ));
    }

    #[test]
    fn deposited_attainment_script_matches_recorded_sha256() {
        let script = repo_root().join(
            "kits/isolated-wall/python/mub6_d6_wall_attainment_exact.py",
        );
        let raw = std::fs::read(&script).expect("read deposited attainment script");
        // The frozen repository deposit preserves CRLF line endings (25,090 B);
        // normalizing CRLF -> LF (24,534 B) reproduces SHA256SUMS:57 and isolated-equality receipt witness_sha256.
        assert_eq!(
            sha256_hex(&raw),
            "97d5409c85f52fb9a0bc89c1a9902c0b484b0554ea474046030c8dcb8abd30c4"
        );
        let mut lf = Vec::with_capacity(raw.len());
        let mut idx = 0usize;
        while idx < raw.len() {
            if raw[idx] == b'\r' && idx + 1 < raw.len() && raw[idx + 1] == b'\n' {
                lf.push(b'\n');
                idx += 2;
            } else {
                lf.push(raw[idx]);
                idx += 1;
            }
        }
        assert_eq!(sha256_hex(&lf), ATTAINMENT_SCRIPT_SHA256);
    }
}

#[cfg(test)]
fn experiments_root() -> std::path::PathBuf {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    if let Some(parent) = manifest_dir.parent() {
        if parent.join("kits").is_dir() || parent.join("evidence").is_dir() {
            return parent.to_path_buf();
        }
    }
    for ancestor in manifest_dir.ancestors() {
        let candidate = ancestor.join("atlas/papers/006_quantum_mechanics_and_gravity/006_mub");
        if candidate.join("kits").is_dir() || candidate.join("evidence").is_dir() {
            return candidate;
        }
    }
    manifest_dir.to_path_buf()
}
