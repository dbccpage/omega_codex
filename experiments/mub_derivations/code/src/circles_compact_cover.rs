//! Adaptive zero-float compact cover of the four equal-sign quaternionic curves `v = iu`
//! over the entire unit circle `S^1` using exact rational Cayley charts.
//!
//! Architecture:
//! - **Complete `S^1` Cayley atlas**: `East` (`C_0`), `North` (`i C_0`), `West` (`-C_0`),
//!   `South` (`-i C_0`) on `[-1, 1]`. Because `East([-1, 1])` covers the right semicircle
//!   `[-pi/2, +pi/2]` and `West([-1, 1])` covers the left semicircle `[+pi/2, 3*pi/2]`
//!   with exact rational gluing at `East(+1) = West(-1) = i` and `East(-1) = West(+1) = -i`,
//!   `{East, West}` covers 100% of `S^1`. (`North` and `South` overlap all four quadrants.)
//! - **Proposer / Independent Exact Verifier split**:
//!   A `std::thread::scope` adaptive bisection pool proposes `(W, P_A, V, P_H, L)` witnesses
//!   at binary scale `B = 2^52`, and an independent exact `BigInt` / `BigRational` verifier
//!   checks every leaf from scratch (`Box24` bra enclosure, exact chord bound, `||P_H||_2`
//!   row-sum bound, exact `z_max = 1 / (s_{W,lo}^2 s_{V,lo})`, and normalized cubic bound
//!   `cube_upper_norm < 1/8` or quadratic left-inverse `< 1`), recording any depth-capped
//!   uncertified interval explicitly as an `ExceptionalBracket`.
//! - **Zero floating-point types**: zero machine-float tokens anywhere, 100% cross-platform.
//!
//! AuthorityEffect: None.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::Path;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::Serialize;

use crate::archive_io::{
    ceil_sqrt_bigint, div_ceil_bigint, div_floor_bigint, isqrt_u128, parse_decimal_rational,
    parse_json, rounddiv_bigint, sha256_hex,
};

use super::circles::{cayley_unit_point, EQUAL_SIGN_COMPONENTS};
use super::pluecker_kernel::{
    build_pluecker_q_raw_s, exact_frob_upper_rat, exact_matmul_residual_upper_rat,
    exact_measurements_s, exact_pa_op_norm_upper_rat, form_h_single_round_s, mon2_index,
    mon2_list, mon3_list, pluecker_quadrics_cubic_single_round_s, propose_cubic_l_s,
    propose_kernel_and_pinv_s, propose_left_inv_s, residual_cube_exact_rat,
    select_rows_zero_float, trace_covector_single_round_s, CMatrixS, S_SCALE,
};
use super::{ceil_rational_at, format_ratio, Box24, AUTHORITY_EFFECT_NONE};

/// Default initial uniform grid count per `(component, chart)` on `[-1, 1]`.
pub const DEFAULT_INITIAL_SEGMENTS: usize = 4096;
/// Default maximum adaptive bisection depth (`2^-32` relative to initial cell).
pub const DEFAULT_MAX_DEPTH: usize = 32;

// ---------------------------------------------------------------------------
// Complete S^1 Cayley Chart Atlas
// ---------------------------------------------------------------------------

/// Four rational Cayley charts `C_k(t) = i^k * (1 - t^2 + 2it) / (1 + t^2)` on `[-1, 1]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum CayleyChart {
    East = 0,
    North = 1,
    West = 2,
    South = 3,
}

impl CayleyChart {
    pub const fn tag(self) -> &'static str {
        match self {
            CayleyChart::East => "East",
            CayleyChart::North => "North",
            CayleyChart::West => "West",
            CayleyChart::South => "South",
        }
    }

    pub const fn code(self) -> u8 {
        match self {
            CayleyChart::East => 0,
            CayleyChart::North => 1,
            CayleyChart::West => 2,
            CayleyChart::South => 3,
        }
    }

    pub fn from_tag(tag: &str) -> Result<Self, String> {
        match tag {
            "East" => Ok(CayleyChart::East),
            "North" => Ok(CayleyChart::North),
            "West" => Ok(CayleyChart::West),
            "South" => Ok(CayleyChart::South),
            _ => Err(format!("unknown CayleyChart tag {tag:?}")),
        }
    }

    /// Primary minimal 100%-`S^1` atlas `{East, West}` glued at `t = +-1 -> +-i`.
    pub const fn primary_pair() -> [CayleyChart; 2] {
        [CayleyChart::East, CayleyChart::West]
    }

    /// Full 4-chart overlapping atlas covering every quadrant twice.
    pub const fn all_four() -> [CayleyChart; 4] {
        [
            CayleyChart::East,
            CayleyChart::North,
            CayleyChart::West,
            CayleyChart::South,
        ]
    }

    /// Exact rational unit-circle point `u = i^k * C_0(t)`.
    pub fn point(self, t: &BigRational) -> (BigRational, BigRational) {
        let (re, im) = cayley_unit_point(t);
        match self {
            CayleyChart::East => (re, im),
            CayleyChart::North => (-im, re),
            CayleyChart::West => (-re, -im),
            CayleyChart::South => (im, -re),
        }
    }
}

// ---------------------------------------------------------------------------
// Public Options, Reports, and Independent Witness Types
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompactCoverOptions {
    pub initial_segments: usize,
    pub max_depth: usize,
    pub num_threads: usize,
    pub override_cube_threshold: Option<BigRational>,
}

impl Default for CompactCoverOptions {
    fn default() -> Self {
        let n_threads = std::thread::available_parallelism()
            .map(|v| v.get().clamp(1, 16))
            .unwrap_or(4);
        Self {
            initial_segments: DEFAULT_INITIAL_SEGMENTS,
            max_depth: DEFAULT_MAX_DEPTH,
            num_threads: n_threads,
            override_cube_threshold: None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum ObstructionKind {
    Cubic,
    Quadratic,
}

impl ObstructionKind {
    pub const fn tag(self) -> &'static str {
        match self {
            ObstructionKind::Cubic => "cubic",
            ObstructionKind::Quadratic => "quadratic",
        }
    }

    pub fn from_tag(tag: &str) -> Result<Self, String> {
        match tag {
            "cubic" => Ok(ObstructionKind::Cubic),
            "quadratic" => Ok(ObstructionKind::Quadratic),
            _ => Err(format!("unknown ObstructionKind tag {tag:?}")),
        }
    }
}

/// Certified closed rational subinterval `[t_lo, t_hi]` (`t_lo < t_hi`, endpoints included).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CertifiedSubinterval {
    pub l: u8,
    pub sign: i8,
    pub chart: CayleyChart,
    pub t_lo: String,
    pub t_hi: String,
    pub t_mid: String,
    pub depth: usize,
    pub rank: usize,
    pub k_dim: usize,
    pub obstruction_kind: ObstructionKind,
    pub g_w: String,
    pub e_w: String,
    pub s_w_lo: String,
    pub g_v: String,
    pub e_v: String,
    pub s_v_lo: String,
    pub d_h: String,
    pub d_t: String,
    pub d_q: String,
    pub z_max: String,
    pub norm_l: String,
    pub rem_e: String,
    pub cube_upper_norm: String,
    pub cube_upper_z2: Option<String>,
    pub quad_lhs: Option<String>,
    pub strict_margin: String,
}

/// Uncertified bracket recorded honestly if adaptive bisection hits `max_depth`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ExceptionalBracket {
    pub l: u8,
    pub sign: i8,
    pub chart: CayleyChart,
    pub t_lo: String,
    pub t_hi: String,
    pub t_mid: String,
    pub depth: usize,
    pub reason: String,
}

/// Coverage summary for one `(l, sign, chart)` arc on `[-1, 1]`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ChartArcCover {
    pub l: u8,
    pub sign: i8,
    pub chart: CayleyChart,
    pub t_min: String,
    pub t_max: String,
    pub subinterval_count: usize,
    pub exceptional_count: usize,
    pub max_depth_reached: usize,
    pub endpoints_glued_contiguously: bool,
    pub worst_cube_upper_norm: String,
    pub min_strict_margin: String,
    pub subintervals: Vec<CertifiedSubinterval>,
    pub exceptional_brackets: Vec<ExceptionalBracket>,
    pub fully_certified: bool,
}

/// Full compact cover report across all 4 equal-sign components and primary `{East, West}` charts.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CompactCoverReport {
    pub authority_effect: &'static str,
    pub atlas_charts: Vec<CayleyChart>,
    pub total_subintervals: usize,
    pub total_exceptional_brackets: usize,
    pub max_depth_reached: usize,
    pub full_s1_gluing_verified: bool,
    pub worst_cube_upper_norm: String,
    pub min_strict_margin: String,
    pub arcs: Vec<ChartArcCover>,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CompactCoverJsonSummary {
    pub total_subintervals: usize,
    pub total_exceptional_brackets: usize,
    pub payload_sha256: String,
    pub file_sha256: String,
    pub full_s1_gluing_verified: bool,
    pub worst_cube_upper_norm: String,
    pub min_strict_margin: String,
    pub accepted: bool,
}

/// Raw proposer matrices for independent exact verification of a single leaf.
#[derive(Clone, Debug)]
pub(crate) struct LeafWitness {
    pub selected_rows: Vec<usize>,
    pub w_mat: CMatrixS,
    pub pa_mat: CMatrixS,
    pub v_mat: CMatrixS,
    pub ph_mat: CMatrixS,
    pub obstruction: ObstructionWitness,
}

#[derive(Clone, Debug)]
pub(crate) enum ObstructionWitness {
    Cubic { l_mat: CMatrixS },
    Quadratic { l_mat: CMatrixS },
}

// ---------------------------------------------------------------------------
// Local Box24 Equal-Sign Bra Builder (read-only circles.rs untouched)
// ---------------------------------------------------------------------------

type CBox24 = (Box24, Box24);

fn cb_neg(z: &CBox24) -> CBox24 {
    (z.0.neg(), z.1.neg())
}

fn cb_bar(z: &CBox24) -> CBox24 {
    (z.0.clone(), z.1.neg())
}

fn cb_mul(z: &CBox24, w: &CBox24) -> CBox24 {
    (
        z.0.mul(&w.0).sub(&z.1.mul(&w.1)),
        z.0.mul(&w.1).add(&z.1.mul(&w.0)),
    )
}

fn cb_re(x: Box24) -> CBox24 {
    (x, Box24::from_int(0))
}

/// Build the `4x12` exact `Box24` enclosure of `A'(u)` for equal-sign component `(l, sign)`
/// at any unit complex phase `u_box` (`v = i * u`).
fn build_v_eq_iu_bra_box24(l: u8, sign: i8, u_box: &CBox24) -> Result<[[CBox24; 12]; 4], String> {
    if l > 1 || (sign != 1 && sign != -1) {
        return Err(format!("invalid equal-sign component (l={l}, sign={sign})"));
    }
    let d = Box24::scale();
    let half = Box24::raw(&d / 2, &d / 2)?;
    let rt2_half = Box24::from_int(2).sqrt()?.mul(&half);
    let rt3_half = Box24::from_int(3).sqrt()?.mul(&half);
    let one: CBox24 = cb_re(Box24::from_int(1));
    let zero: CBox24 = cb_re(Box24::from_int(0));
    let ii: CBox24 = (Box24::from_int(0), Box24::from_int(1));
    let omega2: CBox24 = (half.neg(), rt3_half.neg());
    let d_iv: CBox24 = (Box24::from_int(0), rt2_half);

    let p_plus = if l == 0 { one.clone() } else { ii.clone() };
    let p_minus = if l == 0 { one.clone() } else { cb_neg(&ii) };

    let build_ray = |m: u8, u_m: &CBox24| -> [[CBox24; 12]; 2] {
        let f = if m == 0 { one.clone() } else { ii.clone() };
        let f2 = cb_mul(&f, &f);
        let w = cb_neg(&cb_mul(&f2, if l == 0 { &omega2 } else { &one }));
        let h = [f, u_m.clone(), cb_mul(&w, &cb_bar(u_m))];
        let a = if sign >= 0 {
            [zero.clone(), d_iv.clone(), d_iv.clone()]
        } else {
            [zero.clone(), cb_neg(&d_iv), cb_neg(&d_iv)]
        };
        let b = [one.clone(), d_iv.clone(), cb_neg(&d_iv)];
        let c = [one.clone(), cb_neg(&d_iv), d_iv.clone()];

        let mut qa: Vec<CBox24> = Vec::with_capacity(6);
        let mut qb: Vec<CBox24> = Vec::with_capacity(6);
        for j in 0..3 {
            let aa = cb_mul(&h[j], &a[j]);
            qa.push(aa.clone());
            qa.push(cb_mul(&cb_mul(&h[j], &p_plus), &c[j]));
            qb.push(cb_mul(&cb_mul(&h[j], &p_minus), &b[j]));
            qb.push(cb_neg(&aa));
        }
        let row0: [CBox24; 12] = std::array::from_fn(|k| {
            if k < 6 {
                cb_bar(&qa[k])
            } else {
                qb[k - 6].clone()
            }
        });
        let row1: [CBox24; 12] = std::array::from_fn(|k| {
            if k < 6 {
                cb_neg(&cb_bar(&qb[k]))
            } else {
                qa[k - 6].clone()
            }
        });
        [row0, row1]
    };

    let v_box = cb_mul(&ii, u_box);
    let r01 = build_ray(0, u_box);
    let r23 = build_ray(1, &v_box);
    Ok([r01[0].clone(), r01[1].clone(), r23[0].clone(), r23[1].clone()])
}

/// Round a `4x12` `Box24` bra enclosure to scale `S = 10^14` and return `(A_0, delta_round_frob)`.
fn round_bra_box24_with_exact_err(
    bra_box: &[[CBox24; 12]; 4],
) -> Result<(CMatrixS, BigRational), String> {
    let d_bi = Box24::scale();
    let two_d = BigInt::from(2) * &d_bi;
    let s_bi = BigInt::from(S_SCALE);
    let mut mat = CMatrixS::zeros(4, 12);
    let mut sum_sq_sd = BigInt::zero();

    for (r, row_boxes) in bra_box.iter().enumerate() {
        for (c, cell) in row_boxes.iter().enumerate() {
            let mut vals = [0i128; 2];
            for (comp, iv) in [&cell.0, &cell.1].iter().enumerate() {
                let num = (&iv.lo + &iv.hi) * &s_bi;
                let b_bi = rounddiv_bigint(&num, &two_d);
                let e1 = (&b_bi * &d_bi - &iv.lo * &s_bi).abs();
                let e2 = (&b_bi * &d_bi - &iv.hi * &s_bi).abs();
                let emax = e1.max(e2);
                sum_sq_sd += &emax * &emax;
                vals[comp] = b_bi
                    .to_i128()
                    .ok_or("i128 overflow in round_bra_box24")?;
            }
            mat.set(r, c, vals[0], vals[1]);
        }
    }
    let root = ceil_sqrt_bigint(&sum_sq_sd)?;
    let err_rat = BigRational::new(root, &s_bi * &d_bi);
    Ok((mat, err_rat))
}

fn build_midpoint_bra_s(
    chart: CayleyChart,
    l: u8,
    sign: i8,
    t_mid: &BigRational,
) -> Result<(CMatrixS, BigRational), String> {
    let (u0_re, u0_im) = chart.point(t_mid);
    if &u0_re * &u0_re + &u0_im * &u0_im != BigRational::one() {
        return Err("Cayley unit-circle identity failed".to_string());
    }
    let u0_box: CBox24 = (Box24::from_rational(&u0_re)?, Box24::from_rational(&u0_im)?);
    let bra_box = build_v_eq_iu_bra_box24(l, sign, &u0_box)?;
    round_bra_box24_with_exact_err(&bra_box)
}

// ---------------------------------------------------------------------------
// Tight Exact Analytic Bounds (Chord, ||P_H||_2, Floor Sqrt, Normalized Cubic)
// ---------------------------------------------------------------------------

/// Exact chord upper bound on `[t_lo, t_hi]` with `t_mid = (t_lo + t_hi) / 2`:
/// `max |u(t) - u(t_mid)| <= 2 * eps / sqrt((1 + t_min^2)(1 + t_mid^2))`.
pub(crate) fn exact_chord_bound_rat(
    t_lo: &BigRational,
    t_hi: &BigRational,
    t_mid: &BigRational,
) -> Result<BigRational, String> {
    if t_lo >= t_hi {
        return Err("exact_chord_bound_rat requires t_lo < t_hi".to_string());
    }
    let zero = BigRational::zero();
    let one = BigRational::one();
    let two = BigRational::from_integer(BigInt::from(2));
    let eps = (t_hi - t_lo) / &two;
    let t_min = if *t_lo <= zero && zero <= *t_hi {
        zero
    } else {
        t_lo.abs().min(t_hi.abs())
    };
    let denom_prod = (&one + &t_min * &t_min) * (&one + t_mid * t_mid);
    let p = denom_prod.numer();
    let q = denom_prod.denom();
    if !p.is_positive() || !q.is_positive() {
        return Err("non-positive Cayley denominator product".to_string());
    }
    let root_pq = ceil_sqrt_bigint(&(p * q))?;
    let inv_sqrt_denom = BigRational::new(root_pq, p.clone());
    Ok(two * eps * inv_sqrt_denom)
}

/// Exact rational upper bound on `||P_H||_2 <= sqrt(lambda_max(P_H^* P_H))`
/// via exact Collatz-Wielandt weighted Gershgorin row sums on the `r x r` matrix `P_H^* P_H`.
pub(crate) fn exact_ph_op_norm_upper_rat(ph: &CMatrixS) -> Result<BigRational, String> {
    let r = ph.cols;
    if r == 0 || r > 20 || ph.rows != 28 {
        return Err(format!(
            "exact_ph_op_norm_upper_rat invalid shape ({}x{})",
            ph.rows, ph.cols
        ));
    }
    let mut mag_mat = vec![BigInt::zero(); r * r];
    let mut max_unweighted = BigInt::zero();
    for i in 0..r {
        let mut row_sum = BigInt::zero();
        for j in 0..r {
            let mut ar = BigInt::zero();
            let mut ai = BigInt::zero();
            for t in 0..ph.rows {
                let (xr, xi) = ph.get(t, i);
                let (yr, yi) = ph.get(t, j);
                let xr_b = BigInt::from(xr);
                let xi_b = BigInt::from(xi);
                let yr_b = BigInt::from(yr);
                let yi_b = BigInt::from(yi);
                ar += &xr_b * &yr_b + &xi_b * &yi_b;
                ai += &xr_b * &yi_b - &xi_b * &yr_b;
            }
            let mag = ceil_sqrt_bigint(&(&ar * &ar + &ai * &ai))?;
            row_sum += &mag;
            mag_mat[i * r + j] = mag;
        }
        if row_sum > max_unweighted {
            max_unweighted = row_sum;
        }
    }

    // 4 steps of exact positive integer power iteration w <- M * w for tight Collatz-Wielandt scaling.
    let mut w = vec![BigInt::one(); r];
    let w_cap = BigInt::from(1_000_000u64);
    for _ in 0..4 {
        let mut next_w = vec![BigInt::zero(); r];
        let mut max_entry = BigInt::zero();
        for i in 0..r {
            let mut acc = BigInt::zero();
            for j in 0..r {
                acc += &mag_mat[i * r + j] * &w[j];
            }
            if acc > max_entry {
                max_entry = acc.clone();
            }
            next_w[i] = acc;
        }
        if max_entry.is_zero() {
            break;
        }
        for i in 0..r {
            let scaled = (&next_w[i] * &w_cap) / &max_entry;
            w[i] = if scaled.is_positive() {
                scaled
            } else {
                BigInt::one()
            };
        }
    }

    let mut max_weighted = BigInt::zero();
    for i in 0..r {
        let mut acc = BigInt::zero();
        for j in 0..r {
            acc += &mag_mat[i * r + j] * &w[j];
        }
        let ratio_ceil = div_ceil_bigint(&acc, &w[i]);
        if ratio_ceil > max_weighted {
            max_weighted = ratio_ceil;
        }
    }

    let best_sq = max_unweighted.min(max_weighted);
    let root = ceil_sqrt_bigint(&best_sq)?;
    Ok(BigRational::new(root, BigInt::from(S_SCALE)))
}

/// Bit-exact `i128` fast path for `pluecker_quadrics_cubic_single_round_s` when entries fit in `|x| <= 10^15`.
fn pluecker_quadrics_cubic_single_round_fast(v: &CMatrixS) -> Result<CMatrixS, String> {
    if v.rows != 28 {
        return Err(format!(
            "pluecker_quadrics_cubic_single_round_fast expects 28 rows, got {}",
            v.rows
        ));
    }
    const ENTRY_CAP: i128 = 1_000_000_000_000_000; // 10^15 => max sum <= 4.8e31 << i128::MAX
    let all_bounded = v
        .re
        .iter()
        .chain(v.im.iter())
        .all(|&x| x >= -ENTRY_CAP && x <= ENTRY_CAP);
    if !all_bounded {
        return pluecker_quadrics_cubic_single_round_s(v);
    }

    let k = v.cols;
    let m2 = mon2_list(k);
    let q_idx = super::pluecker_kernel::pluecker_quadric_indices();
    let mut q = CMatrixS::zeros(70, m2.len());
    let half_s = S_SCALE >> 1;

    #[inline(always)]
    fn cmul_128(a: (i128, i128), b: (i128, i128)) -> (i128, i128) {
        (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
    }

    for (r, &[p0, p1, p2, p3, p4, p5]) in q_idx.iter().enumerate() {
        for (col_idx, &(i, j)) in m2.iter().enumerate() {
            let a = cmul_128(v.get(p0, i), v.get(p1, j));
            let b = cmul_128(v.get(p2, i), v.get(p3, j));
            let c = cmul_128(v.get(p4, i), v.get(p5, j));
            let g_ij = (a.0 - b.0 + c.0, a.1 - b.1 + c.1);
            let (sr, si) = if i == j {
                (2 * g_ij.0, 2 * g_ij.1)
            } else {
                let a2 = cmul_128(v.get(p0, j), v.get(p1, i));
                let b2 = cmul_128(v.get(p2, j), v.get(p3, i));
                let c2 = cmul_128(v.get(p4, j), v.get(p5, i));
                let g_ji = (a2.0 - b2.0 + c2.0, a2.1 - b2.1 + c2.1);
                (2 * (g_ij.0 + g_ji.0), 2 * (g_ij.1 + g_ji.1))
            };
            let qr = (sr + half_s).div_euclid(S_SCALE);
            let qi = (si + half_s).div_euclid(S_SCALE);
            q.set(r, col_idx, qr, qi);
        }
    }
    Ok(q)
}

/// Bit-exact `i128`-inner-loop fast path for `exact_matmul_residual_upper_rat`.
fn exact_matmul_residual_upper_fast(
    a: &CMatrixS,
    b: &CMatrixS,
    identity: bool,
) -> Result<BigRational, String> {
    if a.cols != b.rows {
        return Err("exact_matmul_residual_upper_fast shape mismatch".to_string());
    }
    if identity && a.rows != b.cols {
        return Err("exact_matmul_residual_upper_fast(identity=true) requires square".to_string());
    }
    const ENTRY_CAP: i128 = 10_000_000_000_000_000; // 10^16
    if a.cols > 64
        || !a
            .re
            .iter()
            .chain(a.im.iter())
            .chain(b.re.iter())
            .chain(b.im.iter())
            .all(|&x| x >= -ENTRY_CAP && x <= ENTRY_CAP)
    {
        return exact_matmul_residual_upper_rat(a, b, identity);
    }

    let s2_i128 = S_SCALE * S_SCALE;
    let s2_bi = BigInt::from(s2_i128);
    let mut sum_sq = BigInt::zero();
    for i in 0..a.rows {
        for j in 0..b.cols {
            let mut ar = if identity && i == j { -s2_i128 } else { 0 };
            let mut ai = 0i128;
            for t in 0..a.cols {
                let (xr, xi) = a.get(i, t);
                let (yr, yi) = b.get(t, j);
                ar += xr * yr - xi * yi;
                ai += xr * yi + xi * yr;
            }
            let ar_b = BigInt::from(ar);
            let ai_b = BigInt::from(ai);
            sum_sq += &ar_b * &ar_b + &ai_b * &ai_b;
        }
    }
    let root = ceil_sqrt_bigint(&sum_sq)?;
    Ok(BigRational::new(root, s2_bi))
}

/// Sound exact lower bound `r / scale <= sqrt(val)` for `val >= 0`.
pub(crate) fn floor_sqrt_scaled_rat(
    val: &BigRational,
    scale: &BigInt,
) -> Result<BigRational, String> {
    if val.is_negative() || !scale.is_positive() {
        return Err("floor_sqrt_scaled_rat requires val >= 0 and scale > 0".to_string());
    }
    let s2 = scale * scale;
    let q = div_floor_bigint(&(val.numer() * s2), val.denom());
    let root = q.sqrt();
    Ok(BigRational::new(root, scale.clone()))
}

/// Sound exact upper bound `ceil(sqrt(2 * k_dim)) / (2 * S)` on the rounding error
/// of `trace_covector_single_round_s` (which rounds `2 * k_dim` real/imag components
/// independently within `1 / (2 * S)` each).
pub(crate) fn dt_round_bound_rat(k_dim: usize) -> Result<BigRational, String> {
    let s_bi = BigInt::from(S_SCALE);
    let num = ceil_sqrt_bigint(&BigInt::from(2 * k_dim))?;
    Ok(BigRational::new(num, BigInt::from(2) * s_bi))
}

// ---------------------------------------------------------------------------
// Proposer + Independent Exact Verifier
// ---------------------------------------------------------------------------

struct StageOneTwoEval {
    a0_mat: CMatrixS,
    h20_mat: CMatrixS,
    h_sel: CMatrixS,
    g_w: BigRational,
    e_w: BigRational,
    s_w_lo: BigRational,
    w_norm: BigRational,
    d_h: BigRational,
    g_v: BigRational,
    e_v: BigRational,
    s_v_lo: BigRational,
    v_norm: BigRational,
    z_max: BigRational,
    d_t: BigRational,
    d_q: BigRational,
}

fn evaluate_stages_1_2(
    chart: CayleyChart,
    l: u8,
    sign: i8,
    t_lo: &BigRational,
    t_hi: &BigRational,
    selected_rows: &[usize],
    w_mat: &CMatrixS,
    pa_mat: &CMatrixS,
    v_mat: &CMatrixS,
    ph_mat: &CMatrixS,
    meas: &CMatrixS,
) -> Result<StageOneTwoEval, String> {
    let rank = selected_rows.len();
    if rank == 0 || rank > 20 {
        return Err(format!("invalid selected row count {rank}"));
    }
    let mut seen_rows = BTreeSet::new();
    for &r in selected_rows {
        if r >= 20 || !seen_rows.insert(r) {
            return Err(format!("invalid or duplicate selected row index {r}"));
        }
    }
    let k_dim = 28usize - rank;
    if w_mat.rows != 12 || w_mat.cols != 8 || pa_mat.rows != 12 || pa_mat.cols != 4 {
        return Err("Stage 1 matrix shape mismatch".to_string());
    }
    if v_mat.rows != 28 || v_mat.cols != k_dim || ph_mat.rows != 28 || ph_mat.cols != rank {
        return Err("Stage 2 matrix shape mismatch".to_string());
    }

    let one = BigRational::one();
    let two = BigRational::from_integer(BigInt::from(2));
    let three = BigRational::from_integer(BigInt::from(3));
    let six = BigRational::from_integer(BigInt::from(6));
    let one_hundredth = BigRational::new(BigInt::one(), BigInt::from(100));
    let one_tenth = BigRational::new(BigInt::one(), BigInt::from(10));
    let s_bi = BigInt::from(S_SCALE);
    let s_rat = BigRational::from_integer(s_bi.clone());
    let ceil_s = |r: &BigRational| ceil_rational_at(r, &s_bi);

    let t_mid = (t_lo + t_hi) / &two;
    let (a0_mat, delta_a_round_exact) = build_midpoint_bra_s(chart, l, sign, &t_mid)?;
    let delta_a_round = ceil_s(&delta_a_round_exact);
    let chord_bound = exact_chord_bound_rat(t_lo, t_hi, &t_mid)?;
    let delta_a_op = ceil_s(&(&two * &chord_bound + &delta_a_round));

    let g_w = ceil_s(&exact_matmul_residual_upper_fast(&w_mat.adj()?, w_mat, true)?);
    if g_w >= one_hundredth {
        return Err(format!("Stage 1 Gram defect g_W={} >= 1/100", format_ratio(&g_w)));
    }
    let w_norm = &one + &g_w;
    let p_a_bound = ceil_s(&exact_pa_op_norm_upper_rat(pa_mat)?);
    let rho_ap = ceil_s(&exact_matmul_residual_upper_fast(&a0_mat, pa_mat, true)?);
    let rho_aw = ceil_s(&exact_matmul_residual_upper_fast(&a0_mat, w_mat, false)?);
    let eta_a = ceil_s(&(&rho_ap + &delta_a_op * &p_a_bound));
    if eta_a >= one {
        return Err(format!("Stage 1 invertibility eta_A={} >= 1", format_ratio(&eta_a)));
    }
    let e_w = ceil_s(&((&p_a_bound * (&rho_aw + &delta_a_op * &w_norm)) / (&one - &eta_a)));
    if e_w >= one_tenth {
        return Err(format!("Stage 1 kernel error e_W={} >= 1/10", format_ratio(&e_w)));
    }
    let s_w_lo = floor_sqrt_scaled_rat(&(&one - &g_w), &s_bi)? - &e_w;
    if !s_w_lo.is_positive() {
        return Err(format!("Stage 1 s_W_lo={} <= 0", format_ratio(&s_w_lo)));
    }

    let h20_mat = form_h_single_round_s(w_mat, meas)?;
    let c39 = BigRational::from_integer(BigInt::from(39));
    let c17 = BigRational::from_integer(BigInt::from(17));
    let h_round_pad = (c39 * &w_norm * &w_norm + c17) / &s_rat;
    let d_h = ceil_s(&(&six * &e_w * (&two * &w_norm + &e_w) + h_round_pad));

    let h_sel = h20_mat.select_rows(selected_rows)?;
    let g_v = ceil_s(&exact_matmul_residual_upper_fast(&v_mat.adj()?, v_mat, true)?);
    if g_v >= one_hundredth {
        return Err(format!("Stage 2 Gram defect g_V={} >= 1/100", format_ratio(&g_v)));
    }
    let v_norm = &one + &g_v;
    let p_h_op = exact_ph_op_norm_upper_rat(ph_mat)?;
    let p_h_frob = exact_frob_upper_rat(ph_mat)?;
    let p_h_bound = ceil_s(&p_h_op.min(p_h_frob));
    let rho_hp = ceil_s(&exact_matmul_residual_upper_fast(&h_sel, ph_mat, true)?);
    let rho_hv = ceil_s(&exact_matmul_residual_upper_fast(&h_sel, v_mat, false)?);
    let eta_h = ceil_s(&(&rho_hp + &d_h * &p_h_bound));
    if eta_h >= one {
        return Err(format!("Stage 2 invertibility eta_H={} >= 1", format_ratio(&eta_h)));
    }
    let e_v = ceil_s(&((&p_h_bound * (&rho_hv + &d_h * &v_norm)) / (&one - &eta_h)));
    if e_v >= one_tenth {
        return Err(format!("Stage 2 kernel error e_V={} >= 1/10", format_ratio(&e_v)));
    }
    let s_v_lo = floor_sqrt_scaled_rat(&(&one - &g_v), &s_bi)? - &e_v;
    if !s_v_lo.is_positive() {
        return Err(format!("Stage 2 s_V_lo={} <= 0", format_ratio(&s_v_lo)));
    }

    let z_max = ceil_s(&(&one / (&s_w_lo * &s_w_lo * &s_v_lo)));

    // Trace covector error bound: 2 * k_dim real components rounded within 1/(2S) => <= sqrt(2*k_dim)/(2S) (<= 4/S for k_dim <= 28).
    let d_t_round = dt_round_bound_rat(k_dim)?;
    let d_t = ceil_s(
        &(&three
            * (&e_w * (&two * &w_norm + &e_w) * (&v_norm + &e_v) + &w_norm * &w_norm * &e_v)
            + d_t_round),
    );
    if &d_t * &z_max >= one {
        return Err(format!(
            "Stage 3 trace margin violated: d_T * z_max = {} >= 1",
            format_ratio(&(&d_t * &z_max))
        ));
    }

    let m2 = k_dim * (k_dim + 1) / 2;
    let seven_halves = BigRational::new(BigInt::from(7), BigInt::from(2));
    let q_round_num = ceil_sqrt_bigint(&BigInt::from(35 * m2))?;
    let q_round = BigRational::new(q_round_num, s_bi.clone());
    let d_q = ceil_s(&(seven_halves * &e_v * (&two * &v_norm + &e_v) + q_round));

    Ok(StageOneTwoEval {
        a0_mat,
        h20_mat,
        h_sel,
        g_w,
        e_w,
        s_w_lo,
        w_norm,
        d_h,
        g_v,
        e_v,
        s_v_lo,
        v_norm,
        z_max,
        d_t,
        d_q,
    })
}

/// Fast `i64 -> i128` Sparse `K`-Gram + Tikhonov Cholesky proposer at scale `B_FAST = 2^44`.
/// Storing Cholesky entries as `i64` avoids 128-bit `__muloti4` overflow-check calls in the
/// inner `O(N3^3)` loop, while `i64 * i64 -> i128` stays exact (`<= 2^106 << 2^127`).
/// Any overflow or pivot failure falls back to `pluecker_kernel::propose_cubic_l_s`, and
/// every leaf is independently verified in exact `BigInt` by `verify_leaf_independently`.
fn propose_cubic_l_s_fast(
    t_cov: &CMatrixS,
    q_cub: &CMatrixS,
    k: usize,
) -> Result<CMatrixS, String> {
    const BF_SHIFT: u32 = 44;
    const BF_SCALE: i128 = 1i128 << BF_SHIFT;
    const BF_HALF: i128 = 1i128 << (BF_SHIFT - 1);
    const LAMBDA_BF: i128 = 1i128 << 12; // 2^-32 * 2^44

    #[inline(always)]
    fn rshift_bf(x: i128) -> i128 {
        let mag = x.unsigned_abs();
        let q = ((mag + (BF_HALF as u128)) >> BF_SHIFT) as i128;
        if x >= 0 { q } else { -q }
    }

    #[inline(always)]
    fn rdiv_sym(num: i128, den: i128) -> i128 {
        let mag = num.unsigned_abs();
        let den_u = den as u128;
        let q = (mag + (den_u >> 1)) / den_u;
        if num >= 0 { q as i128 } else { -(q as i128) }
    }

    let q_rows = q_cub.rows;
    let m2 = q_cub.cols;
    let mut q_re = vec![0i64; q_rows * m2];
    let mut q_im = vec![0i64; q_rows * m2];
    for idx in 0..q_cub.re.len() {
        let Some(qr_scaled) = q_cub.re[idx].checked_mul(BF_SCALE) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        let Some(qi_scaled) = q_cub.im[idx].checked_mul(BF_SCALE) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        let Ok(qr) = i64::try_from(rdiv_sym(qr_scaled, S_SCALE)) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        let Ok(qi) = i64::try_from(rdiv_sym(qi_scaled, S_SCALE)) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        q_re[idx] = qr;
        q_im[idx] = qi;
    }
    let mut t_re = vec![0i64; k];
    let mut t_im = vec![0i64; k];
    for i in 0..k {
        let Some(tr_scaled) = t_cov.re[i].checked_mul(BF_SCALE) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        let Some(ti_scaled) = t_cov.im[i].checked_mul(BF_SCALE) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        let Ok(tr) = i64::try_from(rdiv_sym(tr_scaled, S_SCALE)) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        let Ok(ti) = i64::try_from(rdiv_sym(ti_scaled, S_SCALE)) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        t_re[i] = tr;
        t_im[i] = ti;
    }

    // 1. K = Q^T * conj(Q) (m2 x m2 Hermitian).
    let mut k_re = vec![0i64; m2 * m2];
    let mut k_im = vec![0i64; m2 * m2];
    for p in 0..m2 {
        for q in p..m2 {
            let mut ar = 0i128;
            let mut ai = 0i128;
            for r in 0..q_rows {
                let x0 = q_re[r * m2 + p] as i128;
                let x1 = q_im[r * m2 + p] as i128;
                let y0 = q_re[r * m2 + q] as i128;
                let y1 = q_im[r * m2 + q] as i128;
                ar = ar.wrapping_add(x0.wrapping_mul(y0).wrapping_add(x1.wrapping_mul(y1)));
                ai = ai.wrapping_add(x1.wrapping_mul(y0).wrapping_sub(x0.wrapping_mul(y1)));
            }
            let Ok(vr) = i64::try_from(rshift_bf(ar)) else {
                return propose_cubic_l_s(t_cov, q_cub, k);
            };
            let Ok(vi) = i64::try_from(rshift_bf(ai)) else {
                return propose_cubic_l_s(t_cov, q_cub, k);
            };
            k_re[p * m2 + q] = vr;
            k_im[p * m2 + q] = vi;
            k_re[q * m2 + p] = vr;
            k_im[q * m2 + p] = -vi;
        }
    }

    // 2. Monomial index tables.
    let mon3 = mon3_list(k);
    let n3 = mon3.len();
    let mut d_terms: Vec<([(usize, usize); 3], usize)> = Vec::with_capacity(n3);
    let mut hm2_to_d = vec![0usize; k * m2];
    let mut d_lookup = vec![0usize; k * k * k];
    for (d_idx, &[i, j, l]) in mon3.iter().enumerate() {
        d_lookup[i * k * k + j * k + l] = d_idx;
        let (arr, len) = if i == j && j == l {
            ([(i, mon2_index(k, j, l)), (0, 0), (0, 0)], 1)
        } else if i == j {
            ([(i, mon2_index(k, j, l)), (l, mon2_index(k, i, j)), (0, 0)], 2)
        } else if j == l {
            ([(i, mon2_index(k, j, l)), (j, mon2_index(k, i, l)), (0, 0)], 2)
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

    // 3. Lower triangle of G_lambda (n3 x n3).
    let tri_idx = |i: usize, j: usize| -> usize { i * (i + 1) / 2 + j };
    let mut l_re = vec![0i64; n3 * (n3 + 1) / 2];
    let mut l_im = vec![0i64; n3 * (n3 + 1) / 2];
    for i in 0..n3 {
        let (ti, li) = d_terms[i];
        for j in 0..=i {
            let (tj, lj) = d_terms[j];
            let mut sr = if i == j { LAMBDA_BF } else { 0 };
            let mut si = 0i128;
            for a in 0..li {
                for b in 0..lj {
                    if ti[a].0 == tj[b].0 {
                        let k_idx = ti[a].1 * m2 + tj[b].1;
                        sr += k_re[k_idx] as i128;
                        si += k_im[k_idx] as i128;
                    }
                }
            }
            let Ok(sr_i64) = i64::try_from(sr) else {
                return propose_cubic_l_s(t_cov, q_cub, k);
            };
            let Ok(si_i64) = i64::try_from(si) else {
                return propose_cubic_l_s(t_cov, q_cub, k);
            };
            let idx = tri_idx(i, j);
            l_re[idx] = sr_i64;
            l_im[idx] = si_i64;
        }
    }

    // 4. In-place Hermitian Cholesky (i64 -> i128 widening multiply, zero __muloti4 calls).
    for i in 0..n3 {
        let row_i = i * (i + 1) / 2;
        for j in 0..i {
            let row_j = j * (j + 1) / 2;
            let mut sum_r = 0i128;
            let mut sum_i = 0i128;
            for t in 0..j {
                let a0 = l_re[row_i + t] as i128;
                let a1 = l_im[row_i + t] as i128;
                let b0 = l_re[row_j + t] as i128;
                let b1 = l_im[row_j + t] as i128;
                sum_r = sum_r.wrapping_add(a0.wrapping_mul(b0).wrapping_add(a1.wrapping_mul(b1)));
                sum_i = sum_i.wrapping_add(a1.wrapping_mul(b0).wrapping_sub(a0.wrapping_mul(b1)));
            }
            let dr = (l_re[row_i + j] as i128) - rshift_bf(sum_r);
            let di = (l_im[row_i + j] as i128) - rshift_bf(sum_i);
            let diag_j = l_re[row_j + j] as i128;
            if diag_j <= 0 {
                return propose_cubic_l_s(t_cov, q_cub, k);
            }
            let Some(dr_scaled) = dr.checked_mul(BF_SCALE) else {
                return propose_cubic_l_s(t_cov, q_cub, k);
            };
            let Some(di_scaled) = di.checked_mul(BF_SCALE) else {
                return propose_cubic_l_s(t_cov, q_cub, k);
            };
            let Ok(lr) = i64::try_from(rdiv_sym(dr_scaled, diag_j)) else {
                return propose_cubic_l_s(t_cov, q_cub, k);
            };
            let Ok(li) = i64::try_from(rdiv_sym(di_scaled, diag_j)) else {
                return propose_cubic_l_s(t_cov, q_cub, k);
            };
            l_re[row_i + j] = lr;
            l_im[row_i + j] = li;
        }
        let mut diag_sum = 0i128;
        for t in 0..i {
            let a0 = l_re[row_i + t] as i128;
            let a1 = l_im[row_i + t] as i128;
            diag_sum = diag_sum.wrapping_add(a0.wrapping_mul(a0).wrapping_add(a1.wrapping_mul(a1)));
        }
        let diag_val = (l_re[row_i + i] as i128) - rshift_bf(diag_sum);
        if diag_val <= 0 {
            return propose_cubic_l_s(t_cov, q_cub, k);
        }
        let scaled_diag = isqrt_u128((diag_val as u128) * (BF_SCALE as u128)) as i128;
        let Ok(sd_i64) = i64::try_from(scaled_diag) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        if sd_i64 <= 0 {
            return propose_cubic_l_s(t_cov, q_cub, k);
        }
        l_re[row_i + i] = sd_i64;
        l_im[row_i + i] = 0;
    }

    // 5. Build RHS b_B[d] and forward/back solve.
    let mut w_re = vec![0i64; n3];
    let mut w_im = vec![0i64; n3];
    for (d_idx, &[i, j, l]) in mon3.iter().enumerate() {
        let ti0 = t_re[i] as i128;
        let ti1 = t_im[i] as i128;
        let tj0 = t_re[j] as i128;
        let tj1 = t_im[j] as i128;
        let tl0 = t_re[l] as i128;
        let tl1 = t_im[l] as i128;
        let r1 = rshift_bf(ti0 * tj0 - ti1 * tj1);
        let i1 = rshift_bf(ti0 * tj1 + ti1 * tj0);
        let pr = rshift_bf(r1 * tl0 - i1 * tl1);
        let pi = rshift_bf(r1 * tl1 + i1 * tl0);
        let multi: i128 = if i == j && j == l {
            1
        } else if i == j || j == l {
            3
        } else {
            6
        };
        let row_d = d_idx * (d_idx + 1) / 2;
        let mut sr = 0i128;
        let mut si = 0i128;
        for t in 0..d_idx {
            let a0 = l_re[row_d + t] as i128;
            let a1 = l_im[row_d + t] as i128;
            let b0 = w_re[t] as i128;
            let b1 = w_im[t] as i128;
            sr = sr.wrapping_add(a0.wrapping_mul(b0).wrapping_sub(a1.wrapping_mul(b1)));
            si = si.wrapping_add(a0.wrapping_mul(b1).wrapping_add(a1.wrapping_mul(b0)));
        }
        let dr = pr * multi - rshift_bf(sr);
        let di = pi * multi - rshift_bf(si);
        let diag = l_re[row_d + d_idx] as i128;
        let Some(dr_scaled) = dr.checked_mul(BF_SCALE) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        let Some(di_scaled) = di.checked_mul(BF_SCALE) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        let Ok(wr) = i64::try_from(rdiv_sym(dr_scaled, diag)) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        let Ok(wi) = i64::try_from(rdiv_sym(di_scaled, diag)) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        w_re[d_idx] = wr;
        w_im[d_idx] = wi;
    }

    let mut y_re = vec![0i64; n3];
    let mut y_im = vec![0i64; n3];
    for i in (0..n3).rev() {
        let mut sr = 0i128;
        let mut si = 0i128;
        for t in (i + 1)..n3 {
            let idx = tri_idx(t, i);
            let a0 = y_re[t] as i128;
            let a1 = y_im[t] as i128;
            let b0 = l_re[idx] as i128;
            let b1 = l_im[idx] as i128;
            sr = sr.wrapping_add(a0.wrapping_mul(b0).wrapping_add(a1.wrapping_mul(b1)));
            si = si.wrapping_add(a1.wrapping_mul(b0).wrapping_sub(a0.wrapping_mul(b1)));
        }
        let dr = (w_re[i] as i128) - rshift_bf(sr);
        let di = (w_im[i] as i128) - rshift_bf(si);
        let diag = l_re[tri_idx(i, i)] as i128;
        let Some(dr_scaled) = dr.checked_mul(BF_SCALE) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        let Some(di_scaled) = di.checked_mul(BF_SCALE) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        let Ok(yr) = i64::try_from(rdiv_sym(dr_scaled, diag)) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        let Ok(yi) = i64::try_from(rdiv_sym(di_scaled, diag)) else {
            return propose_cubic_l_s(t_cov, q_cub, k);
        };
        y_re[i] = yr;
        y_im[i] = yi;
    }

    // 6. Recover L = A_lin^* y at scale S.
    let mut l_s = CMatrixS::zeros(k, q_rows);
    for h in 0..k {
        for r in 0..q_rows {
            let mut sr = 0i128;
            let mut si = 0i128;
            for p in 0..m2 {
                let d_idx = hm2_to_d[h * m2 + p];
                let a0 = y_re[d_idx] as i128;
                let a1 = y_im[d_idx] as i128;
                let b0 = q_re[r * m2 + p] as i128;
                let b1 = q_im[r * m2 + p] as i128;
                sr = sr.wrapping_add(a0.wrapping_mul(b0).wrapping_add(a1.wrapping_mul(b1)));
                si = si.wrapping_add(a1.wrapping_mul(b0).wrapping_sub(a0.wrapping_mul(b1)));
            }
            let vr = rshift_bf(sr);
            let vi = rshift_bf(si);
            let Some(vr_scaled) = vr.checked_mul(S_SCALE) else {
                return propose_cubic_l_s(t_cov, q_cub, k);
            };
            let Some(vi_scaled) = vi.checked_mul(S_SCALE) else {
                return propose_cubic_l_s(t_cov, q_cub, k);
            };
            l_s.set(
                h,
                r,
                rshift_bf(vr_scaled),
                rshift_bf(vi_scaled),
            );
        }
    }
    Ok(l_s)
}

/// Propose a witness for `[t_lo, t_hi]` without trusting intermediate numbers.
pub(crate) fn propose_leaf_witness(
    chart: CayleyChart,
    l: u8,
    sign: i8,
    t_lo: &BigRational,
    t_hi: &BigRational,
    meas: &CMatrixS,
) -> Result<LeafWitness, String> {
    if t_lo >= t_hi {
        return Err("propose_leaf_witness requires t_lo < t_hi".to_string());
    }
    let two = BigRational::from_integer(BigInt::from(2));
    let t_mid = (t_lo + t_hi) / &two;
    let (a0_mat, _) = build_midpoint_bra_s(chart, l, sign, &t_mid)?;
    let (w_mat, pa_mat) = propose_kernel_and_pinv_s(&a0_mat)?;
    let h20_mat = form_h_single_round_s(&w_mat, meas)?;
    let selected_rows = select_rows_zero_float(&h20_mat)?;
    let rank = selected_rows.len();
    if rank == 0 || rank > 20 {
        return Err(format!("unexpected H_20 selected row rank {rank}"));
    }
    let k_dim = 28 - rank;
    let h_sel = h20_mat.select_rows(&selected_rows)?;
    let (v_mat, ph_mat) = propose_kernel_and_pinv_s(&h_sel)?;

    // Pre-screen coarse intervals only when width > 1/512 so we skip wasted Cholesky on wide cells.
    if t_hi - t_lo > BigRational::new(BigInt::one(), BigInt::from(512)) {
        let _pre = evaluate_stages_1_2(
            chart,
            l,
            sign,
            t_lo,
            t_hi,
            &selected_rows,
            &w_mat,
            &pa_mat,
            &v_mat,
            &ph_mat,
            meas,
        )?;
    }

    if rank >= 19 {
        let q_raw = build_pluecker_q_raw_s(&v_mat)?;
        if let Ok(l_quad) = propose_left_inv_s(&q_raw) {
            return Ok(LeafWitness {
                selected_rows,
                w_mat,
                pa_mat,
                v_mat,
                ph_mat,
                obstruction: ObstructionWitness::Quadratic { l_mat: l_quad },
            });
        }
    }

    let t_cov = trace_covector_single_round_s(&w_mat, &v_mat)?;
    let q_cub = pluecker_quadrics_cubic_single_round_fast(&v_mat)?;
    let l_mat = propose_cubic_l_s_fast(&t_cov, &q_cub, k_dim)?;
    Ok(LeafWitness {
        selected_rows,
        w_mat,
        pa_mat,
        v_mat,
        ph_mat,
        obstruction: ObstructionWitness::Cubic { l_mat },
    })
}

/// Independently verify a proposed leaf witness in 100% exact `BigInt` / `BigRational` arithmetic.
pub(crate) fn verify_leaf_independently(
    chart: CayleyChart,
    l: u8,
    sign: i8,
    t_lo: &BigRational,
    t_hi: &BigRational,
    depth: usize,
    witness: &LeafWitness,
    meas: &CMatrixS,
    override_cube_threshold: Option<&BigRational>,
) -> Result<CertifiedSubinterval, String> {
    if t_lo >= t_hi {
        return Err("verify_leaf_independently requires t_lo < t_hi".to_string());
    }
    let default_eighth = BigRational::new(BigInt::one(), BigInt::from(8));
    let threshold = match override_cube_threshold {
        Some(t) => {
            if !t.is_positive() || t > &default_eighth {
                return Err(format!(
                    "InvalidThreshold: override_cube_threshold must lie in (0, 1/8], got {}",
                    format_ratio(t)
                ));
            }
            t.clone()
        }
        None => default_eighth.clone(),
    };

    let s12 = evaluate_stages_1_2(
        chart,
        l,
        sign,
        t_lo,
        t_hi,
        &witness.selected_rows,
        &witness.w_mat,
        &witness.pa_mat,
        &witness.v_mat,
        &witness.ph_mat,
        meas,
    )?;
    let _ = (&s12.a0_mat, &s12.h20_mat, &s12.h_sel, &s12.w_norm);

    let rank = witness.selected_rows.len();
    let k_dim = 28 - rank;
    let m2 = k_dim * (k_dim + 1) / 2;
    let one = BigRational::one();
    let two = BigRational::from_integer(BigInt::from(2));
    let three = BigRational::from_integer(BigInt::from(3));
    let eight = BigRational::from_integer(BigInt::from(8));
    let one_half = BigRational::new(BigInt::one(), BigInt::from(2));
    let s_bi = BigInt::from(S_SCALE);
    let s_rat = BigRational::from_integer(s_bi.clone());
    let ceil_s = |r: &BigRational| ceil_rational_at(r, &s_bi);
    let t_mid = (t_lo + t_hi) / &two;

    match &witness.obstruction {
        ObstructionWitness::Quadratic { l_mat } => {
            if l_mat.rows != m2 || l_mat.cols != 70 {
                return Err(format!(
                    "Quadratic multiplier shape mismatch: ({}x{}), expected ({m2}x70)",
                    l_mat.rows, l_mat.cols
                ));
            }
            let q_raw = build_pluecker_q_raw_s(&witness.v_mat)?;
            let round_pad = BigRational::from_integer(BigInt::from(2 * 70usize.max(m2))) / &s_rat;
            let dq_quad = ceil_s(&(&three * &s12.e_v * (&two * &s12.v_norm + &s12.e_v) + round_pad));
            let res_lq = exact_matmul_residual_upper_fast(l_mat, &q_raw, true)?;
            let norm_l = exact_frob_upper_rat(l_mat)?;
            let lhs = ceil_s(&(&res_lq + &norm_l * &dq_quad));
            if lhs >= one {
                return Err(format!(
                    "Quadratic obstruction failed on {} ({l},{sign}) [{}, {}]: lhs={} >= 1",
                    chart.tag(),
                    format_ratio(t_lo),
                    format_ratio(t_hi),
                    format_ratio(&lhs)
                ));
            }
            let margin = &one - &lhs;
            Ok(CertifiedSubinterval {
                l,
                sign,
                chart,
                t_lo: format_ratio(t_lo),
                t_hi: format_ratio(t_hi),
                t_mid: format_ratio(&t_mid),
                depth,
                rank,
                k_dim,
                obstruction_kind: ObstructionKind::Quadratic,
                g_w: format_ratio(&s12.g_w),
                e_w: format_ratio(&s12.e_w),
                s_w_lo: format_ratio(&s12.s_w_lo),
                g_v: format_ratio(&s12.g_v),
                e_v: format_ratio(&s12.e_v),
                s_v_lo: format_ratio(&s12.s_v_lo),
                d_h: format_ratio(&s12.d_h),
                d_t: format_ratio(&s12.d_t),
                d_q: format_ratio(&dq_quad),
                z_max: format_ratio(&s12.z_max),
                norm_l: format_ratio(&norm_l),
                rem_e: format_ratio(&res_lq),
                cube_upper_norm: format_ratio(&BigRational::zero()),
                cube_upper_z2: None,
                quad_lhs: Some(format_ratio(&lhs)),
                strict_margin: format_ratio(&margin),
            })
        }
        ObstructionWitness::Cubic { l_mat } => {
            if l_mat.rows != k_dim || l_mat.cols != 70 {
                return Err(format!(
                    "Cubic multiplier shape mismatch: ({}x{}), expected ({k_dim}x70)",
                    l_mat.rows, l_mat.cols
                ));
            }
            let t_cov = trace_covector_single_round_s(&witness.w_mat, &witness.v_mat)?;
            let q_cub = pluecker_quadrics_cubic_single_round_fast(&witness.v_mat)?;
            let norm_l = exact_frob_upper_rat(l_mat)?;
            let rem_e = ceil_s(&residual_cube_exact_rat(&t_cov, l_mat, &q_cub, k_dim)?);
            let denom = &one - &s12.d_t * &s12.z_max;
            if !denom.is_positive() {
                return Err("non-positive 1 - d_T * z_max".to_string());
            }
            let denom_cube = denom.pow(3);
            let z_max_cube = s12.z_max.pow(3);
            let cube_upper_norm =
                ceil_s(&((&z_max_cube * (&rem_e + &norm_l * &s12.d_q)) / (&eight * &denom_cube)));
            if cube_upper_norm >= threshold {
                return Err(format!(
                    "Cubic bound failed on {} ({l},{sign}) [{}, {}]: cube_upper_norm={} >= {}",
                    chart.tag(),
                    format_ratio(t_lo),
                    format_ratio(t_hi),
                    format_ratio(&cube_upper_norm),
                    format_ratio(&threshold)
                ));
            }
            let cube_upper_z2 = if &two * &s12.d_t < one_half {
                Some(format_ratio(&(&eight * (&rem_e + &norm_l * &s12.d_q))))
            } else {
                None
            };
            let strict_margin = &default_eighth - &cube_upper_norm;
            Ok(CertifiedSubinterval {
                l,
                sign,
                chart,
                t_lo: format_ratio(t_lo),
                t_hi: format_ratio(t_hi),
                t_mid: format_ratio(&t_mid),
                depth,
                rank,
                k_dim,
                obstruction_kind: ObstructionKind::Cubic,
                g_w: format_ratio(&s12.g_w),
                e_w: format_ratio(&s12.e_w),
                s_w_lo: format_ratio(&s12.s_w_lo),
                g_v: format_ratio(&s12.g_v),
                e_v: format_ratio(&s12.e_v),
                s_v_lo: format_ratio(&s12.s_v_lo),
                d_h: format_ratio(&s12.d_h),
                d_t: format_ratio(&s12.d_t),
                d_q: format_ratio(&s12.d_q),
                z_max: format_ratio(&s12.z_max),
                norm_l: format_ratio(&norm_l),
                rem_e: format_ratio(&rem_e),
                cube_upper_norm: format_ratio(&cube_upper_norm),
                cube_upper_z2,
                quad_lhs: None,
                strict_margin: format_ratio(&strict_margin),
            })
        }
    }
}

/// Convenience helper: propose + independently verify one closed interval `[t_lo, t_hi]`.
#[cfg(test)]
pub(crate) fn certify_chart_interval(
    chart: CayleyChart,
    l: u8,
    sign: i8,
    t_lo: &BigRational,
    t_hi: &BigRational,
    depth: usize,
    override_cube_threshold: Option<&BigRational>,
) -> Result<(LeafWitness, CertifiedSubinterval), String> {
    let meas = exact_measurements_s();
    let witness = propose_leaf_witness(chart, l, sign, t_lo, t_hi, &meas)?;
    let cert = verify_leaf_independently(
        chart,
        l,
        sign,
        t_lo,
        t_hi,
        depth,
        &witness,
        &meas,
        override_cube_threshold,
    )?;
    Ok((witness, cert))
}

// ---------------------------------------------------------------------------
// Adaptive Bisection Worker Pool (std::thread::scope)
// ---------------------------------------------------------------------------

enum LeafOutcome {
    Certified(CertifiedSubinterval),
    Exceptional(ExceptionalBracket),
}

fn bisect_cell_recursive(
    chart: CayleyChart,
    l: u8,
    sign: i8,
    t_lo: BigRational,
    t_hi: BigRational,
    depth: usize,
    max_depth: usize,
    meas: &CMatrixS,
    override_threshold: Option<&BigRational>,
    out: &mut Vec<LeafOutcome>,
) -> Result<(), String> {
    let attempt = propose_leaf_witness(chart, l, sign, &t_lo, &t_hi, meas).and_then(|witness| {
        verify_leaf_independently(
            chart,
            l,
            sign,
            &t_lo,
            &t_hi,
            depth,
            &witness,
            meas,
            override_threshold,
        )
    });
    match attempt {
        Ok(cert) => {
            out.push(LeafOutcome::Certified(cert));
            Ok(())
        }
        Err(reason) => {
            if reason.contains("InvalidThreshold") {
                return Err(reason);
            }
            if depth >= max_depth {
                let two = BigRational::from_integer(BigInt::from(2));
                let t_mid = (&t_lo + &t_hi) / &two;
                out.push(LeafOutcome::Exceptional(ExceptionalBracket {
                    l,
                    sign,
                    chart,
                    t_lo: format_ratio(&t_lo),
                    t_hi: format_ratio(&t_hi),
                    t_mid: format_ratio(&t_mid),
                    depth,
                    reason,
                }));
                return Ok(());
            }
            let two = BigRational::from_integer(BigInt::from(2));
            let t_mid = (&t_lo + &t_hi) / &two;
            bisect_cell_recursive(
                chart,
                l,
                sign,
                t_lo,
                t_mid.clone(),
                depth + 1,
                max_depth,
                meas,
                override_threshold,
                out,
            )?;
            bisect_cell_recursive(
                chart,
                l,
                sign,
                t_mid,
                t_hi,
                depth + 1,
                max_depth,
                meas,
                override_threshold,
                out,
            )
        }
    }
}

/// Adaptively cover a closed interval `[t_min, t_max]` on one `(l, sign, chart)` arc.
pub fn cover_chart_arc(
    chart: CayleyChart,
    l: u8,
    sign: i8,
    t_min: &BigRational,
    t_max: &BigRational,
    opts: &CompactCoverOptions,
) -> Result<ChartArcCover, String> {
    if l > 1 || (sign != 1 && sign != -1) {
        return Err(format!("invalid equal-sign component (l={l}, sign={sign})"));
    }
    if t_min >= t_max {
        return Err("cover_chart_arc requires t_min < t_max".to_string());
    }
    if opts.initial_segments == 0 {
        return Err("initial_segments must be >= 1".to_string());
    }
    if let Some(t) = &opts.override_cube_threshold {
        let eighth = BigRational::new(BigInt::one(), BigInt::from(8));
        if !t.is_positive() || t > &eighth {
            return Err(format!(
                "InvalidThreshold: override_cube_threshold must lie in (0, 1/8], got {}",
                format_ratio(t)
            ));
        }
    }

    let n = opts.initial_segments;
    let span = t_max - t_min;
    let n_bi = BigInt::from(n as u64);
    let mut seeds: Vec<(BigRational, BigRational)> = Vec::with_capacity(n);
    for idx in 0..n {
        let a = t_min + &span * BigRational::new(BigInt::from(idx as u64), n_bi.clone());
        let b = t_min + &span * BigRational::new(BigInt::from((idx + 1) as u64), n_bi.clone());
        seeds.push((a, b));
    }

    let meas = exact_measurements_s();
    let n_threads = opts.num_threads.max(1).min(seeds.len());
    let chunk_size = seeds.len().div_ceil(n_threads);
    let thresh_ref = opts.override_cube_threshold.as_ref();
    let max_depth = opts.max_depth;

    let chunk_results: Vec<Vec<LeafOutcome>> = std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in seeds.chunks(chunk_size) {
            let meas_ref = &meas;
            handles.push(scope.spawn(move || -> Result<Vec<LeafOutcome>, String> {
                let mut local = Vec::with_capacity(chunk.len());
                for (a, b) in chunk {
                    bisect_cell_recursive(
                        chart,
                        l,
                        sign,
                        a.clone(),
                        b.clone(),
                        0,
                        max_depth,
                        meas_ref,
                        thresh_ref,
                        &mut local,
                    )?;
                }
                Ok(local)
            }));
        }
        let mut out = Vec::with_capacity(handles.len());
        for h in handles {
            out.push(
                h.join()
                    .map_err(|_| "adaptive cover worker thread panicked".to_string())??,
            );
        }
        Ok::<Vec<Vec<LeafOutcome>>, String>(out)
    })?;

    let mut subintervals = Vec::new();
    let mut exceptional_brackets = Vec::new();
    for chunk in chunk_results {
        for item in chunk {
            match item {
                LeafOutcome::Certified(c) => subintervals.push(c),
                LeafOutcome::Exceptional(e) => exceptional_brackets.push(e),
            }
        }
    }

    let (max_depth_reached, worst_cube, min_margin) =
        arc_extrema(&subintervals, &exceptional_brackets)?;
    let glued = exceptional_brackets.is_empty()
        && validate_arc_gluing(&subintervals, t_min, t_max).is_ok();
    let fully_certified = exceptional_brackets.is_empty() && glued && !subintervals.is_empty();

    Ok(ChartArcCover {
        l,
        sign,
        chart,
        t_min: format_ratio(t_min),
        t_max: format_ratio(t_max),
        subinterval_count: subintervals.len(),
        exceptional_count: exceptional_brackets.len(),
        max_depth_reached,
        endpoints_glued_contiguously: glued,
        worst_cube_upper_norm: format_ratio(&worst_cube),
        min_strict_margin: format_ratio(&min_margin),
        subintervals,
        exceptional_brackets,
        fully_certified,
    })
}

fn arc_extrema(
    subintervals: &[CertifiedSubinterval],
    exceptional_brackets: &[ExceptionalBracket],
) -> Result<(usize, BigRational, BigRational), String> {
    let mut max_depth_reached = 0usize;
    let mut worst_cube = BigRational::zero();
    let mut min_margin: Option<BigRational> = None;
    for sub in subintervals {
        if sub.depth > max_depth_reached {
            max_depth_reached = sub.depth;
        }
        if sub.obstruction_kind == ObstructionKind::Cubic {
            let cu = parse_decimal_rational(&sub.cube_upper_norm)?;
            if cu > worst_cube {
                worst_cube = cu;
            }
        }
        let sm = parse_decimal_rational(&sub.strict_margin)?;
        min_margin = Some(match min_margin {
            None => sm,
            Some(prev) => prev.min(sm),
        });
    }
    for ex in exceptional_brackets {
        if ex.depth > max_depth_reached {
            max_depth_reached = ex.depth;
        }
    }

    Ok((
        max_depth_reached,
        worst_cube,
        min_margin.unwrap_or_else(BigRational::zero),
    ))
}

/// Certify the complete 100%-`S^1` cover (`East` and `West` on `[-1, 1]`) across all 4 equal-sign
/// components `[(0, +1), (0, -1), (1, +1), (1, -1)]` of `v = iu`.
pub fn certify_v_eq_iu_full_s1_cover(
    opts: &CompactCoverOptions,
) -> Result<CompactCoverReport, String> {
    let t_min = BigRational::from_integer(BigInt::from(-1));
    let t_max = BigRational::from_integer(BigInt::from(1));
    let mut arcs = Vec::with_capacity(8);

    for &(l, sign) in &EQUAL_SIGN_COMPONENTS {
        for &chart in &CayleyChart::primary_pair() {
            let arc = cover_chart_arc(chart, l, sign, &t_min, &t_max, opts)?;
            arcs.push(arc);
        }
    }

    summarize_and_validate_cover(arcs)
}

// ---------------------------------------------------------------------------
// Topological & Exact Bound Validator
// ---------------------------------------------------------------------------

fn validate_arc_gluing(
    subintervals: &[CertifiedSubinterval],
    t_min: &BigRational,
    t_max: &BigRational,
) -> Result<(), String> {
    if subintervals.is_empty() {
        return Err("arc contains zero subintervals".to_string());
    }
    let first_lo = parse_decimal_rational(&subintervals[0].t_lo)?;
    let last_hi = parse_decimal_rational(&subintervals[subintervals.len() - 1].t_hi)?;
    if &first_lo != t_min || &last_hi != t_max {
        return Err(format!(
            "outer endpoint mismatch: got [{}, {}], expected [{}, {}]",
            format_ratio(&first_lo),
            format_ratio(&last_hi),
            format_ratio(t_min),
            format_ratio(t_max)
        ));
    }
    let two = BigRational::from_integer(BigInt::from(2));
    for (idx, sub) in subintervals.iter().enumerate() {
        let a = parse_decimal_rational(&sub.t_lo)?;
        let b = parse_decimal_rational(&sub.t_hi)?;
        let m = parse_decimal_rational(&sub.t_mid)?;
        if a >= b {
            return Err(format!("subinterval {idx} has non-positive length"));
        }
        if m != (&a + &b) / &two {
            return Err(format!("subinterval {idx} midpoint mismatch"));
        }
        if idx + 1 < subintervals.len() {
            let next_a = parse_decimal_rational(&subintervals[idx + 1].t_lo)?;
            if b != next_a {
                return Err(format!(
                    "cover gap/overlap at index {idx}: t_hi={} != next t_lo={}",
                    format_ratio(&b),
                    format_ratio(&next_a)
                ));
            }
        }
    }
    Ok(())
}

/// Strictly validate topological gluing, endpoint chart stitching, and exact rational thresholds
/// across an entire `CompactCoverReport` (used both internally and by negative mutation tests).
pub fn validate_compact_cover_report(report: &CompactCoverReport) -> Result<(), String> {
    let neg_one = BigRational::from_integer(BigInt::from(-1));
    let pos_one = BigRational::from_integer(BigInt::from(1));
    let one = BigRational::one();
    let two = BigRational::from_integer(BigInt::from(2));
    let three = BigRational::from_integer(BigInt::from(3));
    let eight = BigRational::from_integer(BigInt::from(8));
    let one_half = BigRational::new(BigInt::one(), BigInt::from(2));
    let one_tenth = BigRational::new(BigInt::one(), BigInt::from(10));
    let one_hundredth = BigRational::new(BigInt::one(), BigInt::from(100));
    let seven_halves = BigRational::new(BigInt::from(7), BigInt::from(2));
    let eighth = BigRational::new(BigInt::one(), BigInt::from(8));
    let zero = BigRational::zero();
    let s_bi = BigInt::from(S_SCALE);
    let s_rat = BigRational::from_integer(s_bi.clone());

    // Verify exact S^1 endpoint stitching between East and West charts.
    if CayleyChart::East.point(&pos_one) != CayleyChart::West.point(&neg_one) {
        return Err("East(+1) != West(-1) gluing failure".to_string());
    }
    if CayleyChart::East.point(&neg_one) != CayleyChart::West.point(&pos_one) {
        return Err("East(-1) != West(+1) gluing failure".to_string());
    }

    if report.total_exceptional_brackets != 0 {
        return Err(format!(
            "report has {} exceptional brackets",
            report.total_exceptional_brackets
        ));
    }

    if report.arcs.len() != 8 {
        return Err(format!("expected 8 component-chart arcs, got {}", report.arcs.len()));
    }

    let mut total_subs_counted = 0usize;
    let mut seen_pairs = BTreeSet::new();
    for arc in &report.arcs {
        total_subs_counted += arc.subintervals.len();
        if !seen_pairs.insert((arc.l, arc.sign, arc.chart)) {
            return Err(format!(
                "duplicate arc ({}, {}, {})",
                arc.l,
                arc.sign,
                arc.chart.tag()
            ));
        }
        if !arc.exceptional_brackets.is_empty() {
            return Err(format!(
                "arc ({}, {}, {}) has {} exceptional brackets",
                arc.l,
                arc.sign,
                arc.chart.tag(),
                arc.exceptional_brackets.len()
            ));
        }
        validate_arc_gluing(&arc.subintervals, &neg_one, &pos_one)?;
        for (idx, sub) in arc.subintervals.iter().enumerate() {
            if sub.l != arc.l || sub.sign != arc.sign || sub.chart != arc.chart {
                return Err(format!(
                    "subinterval {idx} metadata mismatch against parent arc ({}, {}, {})",
                    arc.l,
                    arc.sign,
                    arc.chart.tag()
                ));
            }
            if sub.rank == 0 || sub.rank > 20 || sub.k_dim != 28 - sub.rank {
                return Err(format!(
                    "subinterval {idx} invalid rank={} / k_dim={}",
                    sub.rank, sub.k_dim
                ));
            }

            let g_w = parse_decimal_rational(&sub.g_w)?;
            let e_w = parse_decimal_rational(&sub.e_w)?;
            let s_w_lo = parse_decimal_rational(&sub.s_w_lo)?;
            let g_v = parse_decimal_rational(&sub.g_v)?;
            let e_v = parse_decimal_rational(&sub.e_v)?;
            let s_v_lo = parse_decimal_rational(&sub.s_v_lo)?;
            let d_h = parse_decimal_rational(&sub.d_h)?;
            let d_t = parse_decimal_rational(&sub.d_t)?;
            let d_q = parse_decimal_rational(&sub.d_q)?;
            let z_max = parse_decimal_rational(&sub.z_max)?;
            let norm_l = parse_decimal_rational(&sub.norm_l)?;
            let rem_e = parse_decimal_rational(&sub.rem_e)?;
            let margin = parse_decimal_rational(&sub.strict_margin)?;

            if g_w < zero
                || g_w >= one_hundredth
                || e_w < zero
                || e_w >= one_tenth
                || s_w_lo <= zero
                || (&s_w_lo + &e_w) * (&s_w_lo + &e_w) > &one - &g_w
            {
                return Err(format!("subinterval {idx} Stage 1 bound invalid"));
            }
            if g_v < zero
                || g_v >= one_hundredth
                || e_v < zero
                || e_v >= one_tenth
                || s_v_lo <= zero
                || (&s_v_lo + &e_v) * (&s_v_lo + &e_v) > &one - &g_v
            {
                return Err(format!("subinterval {idx} Stage 2 bound invalid"));
            }
            if d_h < zero || d_t < zero || d_q < zero || norm_l < zero || rem_e < zero {
                return Err(format!("subinterval {idx} negative perturbation or residual bound"));
            }
            if z_max <= zero || &s_w_lo * &s_w_lo * &s_v_lo * &z_max < one {
                return Err(format!("subinterval {idx} z_max under-bound"));
            }
            let d_t_round = dt_round_bound_rat(sub.k_dim)?;
            let d_t_min = &three
                * (&e_w * (&two * (&one + &g_w) + &e_w) * (&one + &g_v + &e_v)
                    + (&one + &g_w) * (&one + &g_w) * &e_v)
                + &d_t_round;
            if d_t < d_t_min {
                return Err(format!(
                    "subinterval {idx} d_T={} < d_T_min={}",
                    format_ratio(&d_t),
                    format_ratio(&d_t_min)
                ));
            }
            if &d_t * &z_max >= one {
                return Err(format!("subinterval {idx} d_T * z_max >= 1"));
            }

            let m2 = sub.k_dim * (sub.k_dim + 1) / 2;
            match sub.obstruction_kind {
                ObstructionKind::Cubic => {
                    let cu = parse_decimal_rational(&sub.cube_upper_norm)?;
                    if cu >= eighth {
                        return Err(format!(
                            "subinterval {idx} cube_upper_norm={} >= 1/8",
                            format_ratio(&cu)
                        ));
                    }
                    let q_round = BigRational::new(
                        ceil_sqrt_bigint(&BigInt::from(35 * m2))?,
                        s_bi.clone(),
                    );
                    let d_q_min = &seven_halves * &e_v * (&two * (&one + &g_v) + &e_v) + &q_round;
                    if d_q < d_q_min {
                        return Err(format!("subinterval {idx} cubic d_Q below bound"));
                    }
                    let denom = &one - &d_t * &z_max;
                    let denom_cube = denom.pow(3);
                    let z_max_cube = z_max.pow(3);
                    let rhs =
                        (&z_max_cube * (&rem_e + &norm_l * &d_q)) / (&eight * &denom_cube);
                    if cu < zero || cu < rhs {
                        return Err(format!(
                            "subinterval {idx} cube_upper_norm={} < algebraic bound {}",
                            format_ratio(&cu),
                            format_ratio(&rhs)
                        ));
                    }
                    if let Some(z2_str) = &sub.cube_upper_z2 {
                        if &two * &d_t >= one_half {
                            return Err(format!(
                                "subinterval {idx} cube_upper_z2 present when 2 * d_T >= 1/2"
                            ));
                        }
                        let z2 = parse_decimal_rational(z2_str)?;
                        let z2_rhs = &eight * (&rem_e + &norm_l * &d_q);
                        if z2 < z2_rhs {
                            return Err(format!(
                                "subinterval {idx} cube_upper_z2={} < 8*(rem_e + norm_l*d_q)={}",
                                format_ratio(&z2),
                                format_ratio(&z2_rhs)
                            ));
                        }
                    }
                    if margin != &eighth - &cu || margin <= zero {
                        return Err(format!("subinterval {idx} strict_margin mismatch"));
                    }
                }
                ObstructionKind::Quadratic => {
                    let lhs_str = sub
                        .quad_lhs
                        .as_deref()
                        .ok_or_else(|| format!("subinterval {idx} missing quad_lhs"))?;
                    let lhs = parse_decimal_rational(lhs_str)?;
                    if lhs >= one {
                        return Err(format!("subinterval {idx} quad_lhs >= 1"));
                    }
                    let round_pad =
                        BigRational::from_integer(BigInt::from(2 * 70usize.max(m2))) / &s_rat;
                    let d_q_min = &three * &e_v * (&two * (&one + &g_v) + &e_v) + &round_pad;
                    if d_q < d_q_min {
                        return Err(format!("subinterval {idx} quadratic d_Q below bound"));
                    }
                    let rhs = &rem_e + &norm_l * &d_q;
                    if lhs < zero || lhs < rhs {
                        return Err(format!(
                            "subinterval {idx} quad_lhs < rem_e + norm_l * d_Q"
                        ));
                    }
                    if margin != &one - &lhs || margin <= zero {
                        return Err(format!("subinterval {idx} quad margin mismatch"));
                    }
                }
            }
        }
        let (depth, worst, margin) = arc_extrema(&arc.subintervals, &arc.exceptional_brackets)?;
        if arc.t_min != format_ratio(&neg_one)
            || arc.t_max != format_ratio(&pos_one)
            || !arc.endpoints_glued_contiguously
            || !arc.fully_certified
            || arc.subinterval_count != arc.subintervals.len()
            || arc.exceptional_count != 0
            || arc.max_depth_reached != depth
            || arc.worst_cube_upper_norm != format_ratio(&worst)
            || arc.min_strict_margin != format_ratio(&margin)
        {
            return Err(format!(
                "arc ({}, {}, {}) summary disagrees with its intervals",
                arc.l, arc.sign, arc.chart.tag()
            ));
        }
    }

    for &(l, sign) in &EQUAL_SIGN_COMPONENTS {
        for &chart in &CayleyChart::primary_pair() {
            if !seen_pairs.contains(&(l, sign, chart)) {
                return Err(format!(
                    "missing required cover arc ({l}, {sign}, {})",
                    chart.tag()
                ));
            }
        }
    }

    if total_subs_counted != report.total_subintervals {
        return Err(format!(
            "report total_subintervals={} != counted={}",
            report.total_subintervals, total_subs_counted
        ));
    }

    Ok(())
}

fn summarize_and_validate_cover(arcs: Vec<ChartArcCover>) -> Result<CompactCoverReport, String> {
    let mut total_subintervals = 0usize;
    let mut total_exceptional = 0usize;
    let mut max_depth_reached = 0usize;
    let mut worst_cube = BigRational::zero();
    let mut min_margin: Option<BigRational> = None;

    for arc in &arcs {
        total_subintervals += arc.subinterval_count;
        total_exceptional += arc.exceptional_count;
        if arc.max_depth_reached > max_depth_reached {
            max_depth_reached = arc.max_depth_reached;
        }
        let cu = parse_decimal_rational(&arc.worst_cube_upper_norm)?;
        if cu > worst_cube {
            worst_cube = cu;
        }
        if !arc.subintervals.is_empty() {
            let sm = parse_decimal_rational(&arc.min_strict_margin)?;
            min_margin = Some(match min_margin {
                None => sm,
                Some(prev) => prev.min(sm),
            });
        }
    }

    let mut report = CompactCoverReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        atlas_charts: CayleyChart::primary_pair().to_vec(),
        total_subintervals,
        total_exceptional_brackets: total_exceptional,
        max_depth_reached,
        full_s1_gluing_verified: false,
        worst_cube_upper_norm: format_ratio(&worst_cube),
        min_strict_margin: format_ratio(&min_margin.unwrap_or_else(BigRational::zero)),
        arcs,
        accepted: false,
    };

    if total_exceptional == 0 && validate_compact_cover_report(&report).is_ok() {
        report.full_s1_gluing_verified = true;
        report.accepted = true;
    }
    Ok(report)
}

// ---------------------------------------------------------------------------
// Deterministic JSON Serialization & Independent JSON Verification
// ---------------------------------------------------------------------------

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn push_rat_parts(out: &mut String, prefix: &str, rat_str: &str) -> Result<(), String> {
    let r = parse_decimal_rational(rat_str)?;
    let _ = write!(
        out,
        "\"{prefix}_num\":\"{}\",\"{prefix}_den\":\"{}\"",
        r.numer(),
        r.denom()
    );
    Ok(())
}

/// Deterministically serialize a `CompactCoverReport` to canonical JSON (zero `serde_json`),
/// returning `(json_string, file_sha256_hex)`.
pub fn format_compact_cover_json(report: &CompactCoverReport) -> Result<(String, String), String> {
    let mut arcs_json = String::with_capacity(report.total_subintervals * 280 + 2048);
    arcs_json.push('[');
    for (arc_idx, arc) in report.arcs.iter().enumerate() {
        if arc_idx > 0 {
            arcs_json.push(',');
        }
        let _ = write!(
            arcs_json,
            "\n    {{\"l\":{},\"sign\":{},\"chart\":{},\"t_min\":{},\"t_max\":{},\"subinterval_count\":{},\"exceptional_count\":{},\"max_depth_reached\":{},\"endpoints_glued_contiguously\":{},\"fully_certified\":{},\"worst_cube_upper_norm\":{},\"min_strict_margin\":{},\"subintervals\":[",
            arc.l,
            arc.sign,
            json_escape(arc.chart.tag()),
            json_escape(&arc.t_min),
            json_escape(&arc.t_max),
            arc.subinterval_count,
            arc.exceptional_count,
            arc.max_depth_reached,
            arc.endpoints_glued_contiguously,
            arc.fully_certified,
            json_escape(&arc.worst_cube_upper_norm),
            json_escape(&arc.min_strict_margin),
        );
        for (idx, sub) in arc.subintervals.iter().enumerate() {
            if idx > 0 {
                arcs_json.push(',');
            }
            arcs_json.push_str("\n      {");
            push_rat_parts(&mut arcs_json, "t_lo", &sub.t_lo)?;
            arcs_json.push(',');
            push_rat_parts(&mut arcs_json, "t_hi", &sub.t_hi)?;
            arcs_json.push(',');
            push_rat_parts(&mut arcs_json, "t_mid", &sub.t_mid)?;
            let _ = write!(
                arcs_json,
                ",\"depth\":{},\"rank\":{},\"k_dim\":{},\"kind\":{},\"g_w\":{},\"e_w\":{},\"s_w_lo\":{},\"g_v\":{},\"e_v\":{},\"s_v_lo\":{},\"d_h\":{},\"d_t\":{},\"d_q\":{},\"z_max\":{},\"norm_l\":{},\"rem_e\":{},\"cube_upper_norm\":{},",
                sub.depth,
                sub.rank,
                sub.k_dim,
                json_escape(sub.obstruction_kind.tag()),
                json_escape(&sub.g_w),
                json_escape(&sub.e_w),
                json_escape(&sub.s_w_lo),
                json_escape(&sub.g_v),
                json_escape(&sub.e_v),
                json_escape(&sub.s_v_lo),
                json_escape(&sub.d_h),
                json_escape(&sub.d_t),
                json_escape(&sub.d_q),
                json_escape(&sub.z_max),
                json_escape(&sub.norm_l),
                json_escape(&sub.rem_e),
                json_escape(&sub.cube_upper_norm),
            );
            match &sub.cube_upper_z2 {
                Some(v) => {
                    let _ = write!(arcs_json, "\"cube_upper_z2\":{},", json_escape(v));
                }
                None => arcs_json.push_str("\"cube_upper_z2\":null,"),
            }
            match &sub.quad_lhs {
                Some(v) => {
                    let _ = write!(arcs_json, "\"quad_lhs\":{},", json_escape(v));
                }
                None => arcs_json.push_str("\"quad_lhs\":null,"),
            }
            let _ = write!(
                arcs_json,
                "\"strict_margin\":{}}}",
                json_escape(&sub.strict_margin)
            );
        }
        arcs_json.push_str("\n    ],\"exceptional_brackets\":[");
        for (idx, ex) in arc.exceptional_brackets.iter().enumerate() {
            if idx > 0 {
                arcs_json.push(',');
            }
            let _ = write!(
                arcs_json,
                "\n      {{\"t_lo\":{},\"t_hi\":{},\"t_mid\":{},\"depth\":{},\"reason\":{}}}",
                json_escape(&ex.t_lo),
                json_escape(&ex.t_hi),
                json_escape(&ex.t_mid),
                ex.depth,
                json_escape(&ex.reason)
            );
        }
        arcs_json.push_str("\n    ]}");
    }
    arcs_json.push_str("\n  ]");

    let payload_sha256 = sha256_hex(arcs_json.as_bytes());
    let mut doc = String::with_capacity(arcs_json.len() + 1024);
    let _ = write!(
        doc,
        "{{\n  \"authority_effect\": {},\n  \"schema\": \"v_eq_iu_compact_cover_v1\",\n  \"atlas_charts\": [\"East\", \"West\"],\n  \"equal_sign_components\": [[0, 1], [0, -1], [1, 1], [1, -1]],\n  \"physical_cube_lower\": \"1/8\",\n  \"total_subintervals\": {},\n  \"total_exceptional_brackets\": {},\n  \"max_depth_reached\": {},\n  \"full_s1_gluing_verified\": {},\n  \"worst_cube_upper_norm\": {},\n  \"min_strict_margin\": {},\n  \"accepted\": {},\n  \"payload_sha256\": {},\n  \"arcs\": {}\n}}\n",
        json_escape(report.authority_effect),
        report.total_subintervals,
        report.total_exceptional_brackets,
        report.max_depth_reached,
        report.full_s1_gluing_verified,
        json_escape(&report.worst_cube_upper_norm),
        json_escape(&report.min_strict_margin),
        report.accepted,
        json_escape(&payload_sha256),
        arcs_json,
    );
    let file_sha256 = sha256_hex(doc.as_bytes());
    Ok((doc, file_sha256))
}

/// Write deterministic compact cover JSON to `path` and return `(report, file_sha256)`.
pub fn write_compact_cover_json(
    path: &Path,
    opts: &CompactCoverOptions,
) -> Result<(CompactCoverReport, String), String> {
    let report = certify_v_eq_iu_full_s1_cover(opts)?;
    let (doc, sha) = format_compact_cover_json(&report)?;
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)
            .map_err(|err| format!("failed to create {}: {err}", parent.display()))?;
    }
    std::fs::write(path, doc.as_bytes())
        .map_err(|err| format!("failed to write {}: {err}", path.display()))?;
    Ok((report, sha))
}

fn json_interval_ratio(
    interval: &crate::archive_io::JsonValue,
    numerator: &str,
    denominator: &str,
) -> Result<BigRational, String> {
    let num = interval.get(numerator)?.as_bigint()?;
    let den = interval.get(denominator)?.as_bigint()?;
    if !den.is_positive() {
        return Err(format!("{denominator} must be positive"));
    }
    Ok(BigRational::new(num, den))
}

fn replay_interval_summary(sub: &CertifiedSubinterval, meas: &CMatrixS) -> Result<(), String> {
    let lo = parse_decimal_rational(&sub.t_lo)?;
    let hi = parse_decimal_rational(&sub.t_hi)?;
    let witness = propose_leaf_witness(sub.chart, sub.l, sub.sign, &lo, &hi, meas)?;
    let replayed = verify_leaf_independently(
        sub.chart, sub.l, sub.sign, &lo, &hi, sub.depth, &witness, meas, None,
    )?;
    if replayed != *sub {
        return Err(format!(
            "leaf bounds differ for ({}, {}, {}) on [{}, {}]",
            sub.l, sub.sign, sub.chart.tag(), sub.t_lo, sub.t_hi
        ));
    }
    Ok(())
}

/// Verify the canonical partition and regenerate the exact numerical bounds of each leaf.
pub fn verify_compact_cover_json_bytes(
    json_bytes: &[u8],
) -> Result<CompactCoverJsonSummary, String> {
    let (report, summary) = read_compact_cover_json(json_bytes)?;
    let meas = exact_measurements_s();
    for arc in &report.arcs {
        for sub in &arc.subintervals {
            replay_interval_summary(sub, &meas)?;
        }
    }
    Ok(summary)
}

/// Check all published scalar inequalities and authenticate the deposited edition.
pub fn replay_deposited_scalar_bounds(bytes: &[u8]) -> Result<CompactCoverJsonSummary, String> {
    let (_, summary) = read_compact_cover_json(bytes)?;
    if summary.file_sha256 != "db548f56be67ffd6f3a056a890d1b49293d6d1cb3cd10ac53b8420cdde716ca7" {
        return Err("unexpected compact-cover edition".into());
    }
    Ok(summary)
}

/// Read canonical summaries and check their gluing and inequalities.
fn read_compact_cover_json(
    json_bytes: &[u8],
) -> Result<(CompactCoverReport, CompactCoverJsonSummary), String> {
    let root = parse_json(json_bytes)?;
    let payload_sha256 = root.get("payload_sha256")?.as_str()?.to_string();
    let total_subintervals = root.get("total_subintervals")?.as_usize()?;
    let total_exceptional_brackets = root.get("total_exceptional_brackets")?.as_usize()?;
    let full_s1_gluing_verified = root.get("full_s1_gluing_verified")?.as_bool()?;
    let worst_cube_upper_norm = root.get("worst_cube_upper_norm")?.as_str()?.to_string();
    let min_strict_margin = root.get("min_strict_margin")?.as_str()?.to_string();
    let accepted = root.get("accepted")?.as_bool()?;

    let arcs_val = root.get("arcs")?.as_array()?;
    let mut arcs = Vec::with_capacity(arcs_val.len());
    let mut counted_subs = 0usize;
    let mut counted_ex = 0usize;

    for arc_v in arcs_val {
        let l = u8::try_from(arc_v.get("l")?.as_u64()?)
            .map_err(|_| "arc l out of u8 range".to_string())?;
        let sign = i8::try_from(arc_v.get("sign")?.as_i64()?)
            .map_err(|_| "arc sign out of i8 range".to_string())?;
        let chart = CayleyChart::from_tag(arc_v.get("chart")?.as_str()?)?;
        let t_min = arc_v.get("t_min")?.as_str()?.to_string();
        let t_max = arc_v.get("t_max")?.as_str()?.to_string();
        let subinterval_count = arc_v.get("subinterval_count")?.as_usize()?;
        let exceptional_count = arc_v.get("exceptional_count")?.as_usize()?;
        let max_depth_reached = arc_v.get("max_depth_reached")?.as_usize()?;
        let endpoints_glued_contiguously = arc_v.get("endpoints_glued_contiguously")?.as_bool()?;
        let fully_certified = arc_v.get("fully_certified")?.as_bool()?;
        let arc_worst = arc_v.get("worst_cube_upper_norm")?.as_str()?.to_string();
        let arc_margin = arc_v.get("min_strict_margin")?.as_str()?.to_string();

        let subs_v = arc_v.get("subintervals")?.as_array()?;
        let exs_v = arc_v.get("exceptional_brackets")?.as_array()?;
        if subs_v.len() != subinterval_count || exs_v.len() != exceptional_count {
            return Err("arc subinterval/exceptional count mismatch".to_string());
        }
        counted_subs += subs_v.len();
        counted_ex += exs_v.len();

        let mut subs = Vec::with_capacity(subs_v.len());
        for s_v in subs_v {
            let t_lo_r = json_interval_ratio(s_v, "t_lo_num", "t_lo_den")?;
            let t_hi_r = json_interval_ratio(s_v, "t_hi_num", "t_hi_den")?;
            let t_mid_r = json_interval_ratio(s_v, "t_mid_num", "t_mid_den")?;
            let depth = s_v.get("depth")?.as_usize()?;
            let rank = s_v.get("rank")?.as_usize()?;
            let k_dim = s_v.get("k_dim")?.as_usize()?;
            let kind = ObstructionKind::from_tag(s_v.get("kind")?.as_str()?)?;
            let cube_upper_z2 = match s_v.get("cube_upper_z2")? {
                crate::archive_io::JsonValue::Null => None,
                v => Some(v.as_str()?.to_string()),
            };
            let quad_lhs = match s_v.get("quad_lhs")? {
                crate::archive_io::JsonValue::Null => None,
                v => Some(v.as_str()?.to_string()),
            };
            subs.push(CertifiedSubinterval {
                l,
                sign,
                chart,
                t_lo: format_ratio(&t_lo_r),
                t_hi: format_ratio(&t_hi_r),
                t_mid: format_ratio(&t_mid_r),
                depth,
                rank,
                k_dim,
                obstruction_kind: kind,
                g_w: s_v.get("g_w")?.as_str()?.to_string(),
                e_w: s_v.get("e_w")?.as_str()?.to_string(),
                s_w_lo: s_v.get("s_w_lo")?.as_str()?.to_string(),
                g_v: s_v.get("g_v")?.as_str()?.to_string(),
                e_v: s_v.get("e_v")?.as_str()?.to_string(),
                s_v_lo: s_v.get("s_v_lo")?.as_str()?.to_string(),
                d_h: s_v.get("d_h")?.as_str()?.to_string(),
                d_t: s_v.get("d_t")?.as_str()?.to_string(),
                d_q: s_v.get("d_q")?.as_str()?.to_string(),
                z_max: s_v.get("z_max")?.as_str()?.to_string(),
                norm_l: s_v.get("norm_l")?.as_str()?.to_string(),
                rem_e: s_v.get("rem_e")?.as_str()?.to_string(),
                cube_upper_norm: s_v.get("cube_upper_norm")?.as_str()?.to_string(),
                cube_upper_z2,
                quad_lhs,
                strict_margin: s_v.get("strict_margin")?.as_str()?.to_string(),
            });
        }

        let mut exs = Vec::with_capacity(exs_v.len());
        for ex_v in exs_v {
            exs.push(ExceptionalBracket {
                l,
                sign,
                chart,
                t_lo: ex_v.get("t_lo")?.as_str()?.to_string(),
                t_hi: ex_v.get("t_hi")?.as_str()?.to_string(),
                t_mid: ex_v.get("t_mid")?.as_str()?.to_string(),
                depth: ex_v.get("depth")?.as_usize()?,
                reason: ex_v.get("reason")?.as_str()?.to_string(),
            });
        }

        arcs.push(ChartArcCover {
            l,
            sign,
            chart,
            t_min,
            t_max,
            subinterval_count,
            exceptional_count,
            max_depth_reached,
            endpoints_glued_contiguously,
            worst_cube_upper_norm: arc_worst,
            min_strict_margin: arc_margin,
            subintervals: subs,
            exceptional_brackets: exs,
            fully_certified,
        });
    }

    if counted_subs != total_subintervals || counted_ex != total_exceptional_brackets {
        return Err("total subinterval/exceptional count mismatch".to_string());
    }

    let report = summarize_and_validate_cover(arcs)?;
    validate_compact_cover_report(&report)?;
    if !report.accepted || !accepted || !full_s1_gluing_verified {
        return Err("compact cover JSON did not satisfy full validation".to_string());
    }
    let (canonical_doc, canonical_sha) = format_compact_cover_json(&report)?;
    let actual_sha = sha256_hex(json_bytes);
    if canonical_doc.as_bytes() != json_bytes || canonical_sha != actual_sha {
        return Err("compact cover JSON canonical byte/SHA-256 mismatch".to_string());
    }

    let summary = CompactCoverJsonSummary {
        total_subintervals,
        total_exceptional_brackets,
        payload_sha256,
        file_sha256: actual_sha,
        full_s1_gluing_verified,
        worst_cube_upper_norm,
        min_strict_margin,
        accepted,
    };
    Ok((report, summary))
}

// ---------------------------------------------------------------------------
// Tests (Atlas Gluing, Full S^1 Cover, Negative Mutations, JSON Determinism)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn repo_cert_path() -> PathBuf {
        super::lean_mub_dir().join("v_eq_iu_compact_cover.json")
    }

    #[test]
    #[ignore = "explicitly regenerates fm/lean/Math/MUB/v_eq_iu_compact_cover.json"]
    fn generate_compact_cover_cert_file() {
        let opts = CompactCoverOptions::default();
        let path = repo_cert_path();
        let (report, sha) =
            write_compact_cover_json(&path, &opts).expect("write compact cover JSON");
        assert!(report.accepted);
        assert_eq!(report.total_exceptional_brackets, 0);
        eprintln!(
            "WROTE_CERT path={} subintervals={} max_depth={} worst={} min_margin={} sha256={}",
            path.display(),
            report.total_subintervals,
            report.max_depth_reached,
            report.worst_cube_upper_norm,
            report.min_strict_margin,
            sha
        );
    }

    #[test]
    fn test_cayley_atlas_gluing_and_north_south_overlap_intervals() {
        let neg_one = BigRational::from_integer(BigInt::from(-1));
        let zero = BigRational::zero();
        let pos_one = BigRational::from_integer(BigInt::from(1));

        assert_eq!(
            CayleyChart::East.point(&pos_one),
            CayleyChart::West.point(&neg_one)
        );
        assert_eq!(
            CayleyChart::East.point(&neg_one),
            CayleyChart::West.point(&pos_one)
        );
        assert_eq!(
            CayleyChart::North.point(&zero),
            CayleyChart::East.point(&pos_one)
        );
        assert_eq!(
            CayleyChart::South.point(&zero),
            CayleyChart::East.point(&neg_one)
        );
        assert_eq!(
            CayleyChart::North.point(&neg_one),
            CayleyChart::East.point(&zero)
        );
        assert_eq!(
            CayleyChart::North.point(&pos_one),
            CayleyChart::West.point(&zero)
        );
        assert_eq!(
            CayleyChart::South.point(&neg_one),
            CayleyChart::West.point(&zero)
        );
        assert_eq!(
            CayleyChart::South.point(&pos_one),
            CayleyChart::East.point(&zero)
        );

        let eps = BigRational::new(BigInt::one(), BigInt::from(10_000));
        let lo = -&eps;
        let hi = eps;
        for &chart in &CayleyChart::all_four() {
            for &(l, sign) in &EQUAL_SIGN_COMPONENTS {
                let (_w, cert) = certify_chart_interval(chart, l, sign, &lo, &hi, 0, None)
                    .expect("overlap interval around chart center must certify");
                assert_eq!(cert.chart, chart);
                let cu = parse_decimal_rational(&cert.cube_upper_norm).unwrap();
                assert!(cu < BigRational::new(BigInt::one(), BigInt::from(8)));
            }
        }
    }

    #[test]
    fn test_probe_east_west_profile_across_unit_circle() {
        let meas = exact_measurements_s();
        let neg_one = BigRational::from_integer(BigInt::from(-1));
        let pos_one = BigRational::from_integer(BigInt::from(1));
        let half_w = BigRational::new(BigInt::one(), BigInt::from(8192));
        let mut worst = BigRational::zero();

        let t_start = std::time::Instant::now();
        for i in [0i64, 7, 14, 15] {
            let t_mid = &neg_one
                + (&pos_one - &neg_one)
                    * BigRational::new(BigInt::from(2 * i + 1), BigInt::from(32));
            let a = &t_mid - &half_w;
            let b = &t_mid + &half_w;
            for &chart in &CayleyChart::primary_pair() {
                for &(l, sign) in &EQUAL_SIGN_COMPONENTS {
                    let t_p0 = std::time::Instant::now();
                    let w = propose_leaf_witness(chart, l, sign, &a, &b, &meas)
                        .expect("probe witness");
                    let d_prop = t_p0.elapsed();
                    let t_v0 = std::time::Instant::now();
                    let cert = verify_leaf_independently(
                        chart,
                        l,
                        sign,
                        &a,
                        &b,
                        0,
                        &w,
                        &meas,
                        None,
                    )
                    .expect("probe verification");
                    let d_ver = t_v0.elapsed();
                    let _ph_op = exact_ph_op_norm_upper_rat(&w.ph_mat).unwrap();
                    let _ph_frob = exact_frob_upper_rat(&w.ph_mat).unwrap();
                    let cu = parse_decimal_rational(&cert.cube_upper_norm).unwrap();
                    if cu > worst {
                        worst = cu;
                    }
                    let _ = (d_prop, d_ver);
                }
            }
        }
        assert!(worst < BigRational::new(BigInt::one(), BigInt::from(8)));
        eprintln!(
            "PROBE_PROFILE worst_cube_upper_norm_at_eps_1_8192={} elapsed_ms={}",
            format_ratio(&worst),
            t_start.elapsed().as_millis()
        );
    }

    #[test]
    fn neg_controls_compact_cover_mutations_all_fail_closed() {
        let meas = exact_measurements_s();
        let mk = |n: i64, d: i64| BigRational::new(BigInt::from(n), BigInt::from(d));
        let neg_one = mk(-1, 1);
        let pos_one = mk(1, 1);

        // Build a synthetic 2-subinterval arc template from certified midpoint witnesses for mutation tests.
        let (_, c_left) =
            certify_chart_interval(CayleyChart::East, 0, 1, &mk(-1, 10_000), &mk(0, 1), 0, None)
                .unwrap();
        let (_, c_right) =
            certify_chart_interval(CayleyChart::East, 0, 1, &mk(0, 1), &mk(1, 10_000), 0, None)
                .unwrap();

        replay_interval_summary(&c_left, &meas).expect("valid leaf must replay");
        let mut wrong_bound = c_left.clone();
        wrong_bound.g_w = if c_left.g_w == "0/1" { "1/1000" } else { "0/1" }.to_string();
        assert!(replay_interval_summary(&wrong_bound, &meas).is_err());

        // 1. Drop one interior subinterval -> must fail gap check.
        let (_, c_mid) =
            certify_chart_interval(CayleyChart::East, 0, 1, &mk(-1, 10_000), &mk(0, 1), 0, None)
                .unwrap();
        let mut c0 = c_left.clone();
        c0.t_lo = format_ratio(&neg_one);
        c0.t_hi = format_ratio(&mk(-1, 10_000));
        c0.t_mid = format_ratio(&((&neg_one + mk(-1, 10_000)) / BigRational::from_integer(BigInt::from(2))));
        let mut c2 = c_right.clone();
        c2.t_lo = format_ratio(&mk(0, 1));
        c2.t_hi = format_ratio(&pos_one);
        c2.t_mid = format_ratio(&((mk(0, 1) + &pos_one) / BigRational::from_integer(BigInt::from(2))));
        let _ = c_mid;
        let err = validate_arc_gluing(&[c0, c2], &neg_one, &pos_one).unwrap_err();
        assert!(err.contains("cover gap/overlap"), "unexpected gap err: {err}");

        // 2. Raising one leaf's cube_upper_norm to 1/8 fails strict < 1/8 threshold.
        let mut base_report = CompactCoverReport {
            authority_effect: AUTHORITY_EFFECT_NONE,
            atlas_charts: CayleyChart::primary_pair().to_vec(),
            total_subintervals: 8,
            total_exceptional_brackets: 0,
            max_depth_reached: 0,
            full_s1_gluing_verified: true,
            worst_cube_upper_norm: c_left.cube_upper_norm.clone(),
            min_strict_margin: c_left.strict_margin.clone(),
            arcs: Vec::new(),
            accepted: true,
        };
        for &(l, sign) in &EQUAL_SIGN_COMPONENTS {
            for &chart in &CayleyChart::primary_pair() {
                let mut sub = c_left.clone();
                sub.l = l;
                sub.sign = sign;
                sub.chart = chart;
                sub.t_lo = format_ratio(&neg_one);
                sub.t_hi = format_ratio(&pos_one);
                sub.t_mid = "0/1".to_string();
                base_report.arcs.push(ChartArcCover {
                    l,
                    sign,
                    chart,
                    t_min: "-1/1".to_string(),
                    t_max: "1/1".to_string(),
                    subinterval_count: 1,
                    exceptional_count: 0,
                    max_depth_reached: 0,
                    endpoints_glued_contiguously: true,
                    worst_cube_upper_norm: sub.cube_upper_norm.clone(),
                    min_strict_margin: sub.strict_margin.clone(),
                    subintervals: vec![sub],
                    exceptional_brackets: Vec::new(),
                    fully_certified: true,
                });
            }
        }
        assert!(validate_compact_cover_report(&base_report).is_ok());

        // These narrow-leaf bounds were copied onto [-1, 1] for every component.
        // Even a freshly hashed, structurally valid summary must fail numerical replay.
        let (forged, _) = format_compact_cover_json(&base_report).expect("format forged report");
        assert!(read_compact_cover_json(forged.as_bytes()).is_ok());
        assert!(verify_compact_cover_json_bytes(forged.as_bytes()).is_err());

        let mut bad_thresh = base_report.clone();
        bad_thresh.arcs[0].subintervals[0].cube_upper_norm = "1/8".to_string();
        let err = validate_compact_cover_report(&bad_thresh).unwrap_err();
        assert!(err.contains(">= 1/8"), "unexpected threshold err: {err}");

        // 3. Flipping chart/sign metadata on a subinterval fails validator.
        let mut bad_chart = base_report.clone();
        bad_chart.arcs[0].subintervals[0].chart = CayleyChart::West;
        let err = validate_compact_cover_report(&bad_chart).unwrap_err();
        assert!(err.contains("metadata mismatch"), "unexpected chart err: {err}");

        // 4. Corrupting proposer matrices W, V, L must be rejected by independent verifier.
        let lo = mk(-1, 10_000);
        let hi = mk(1, 10_000);
        let witness =
            propose_leaf_witness(CayleyChart::East, 0, 1, &lo, &hi, &meas).unwrap();

        let mut bad_w = witness.clone();
        let (re, im) = bad_w.w_mat.get(0, 0);
        bad_w.w_mat.set(0, 0, re + S_SCALE / 10, im);
        let err = verify_leaf_independently(
            CayleyChart::East,
            0,
            1,
            &lo,
            &hi,
            0,
            &bad_w,
            &meas,
            None,
        )
        .unwrap_err();
        assert!(err.contains("Gram defect g_W"), "unexpected bad W err: {err}");

        let mut bad_v = witness.clone();
        let (re, im) = bad_v.v_mat.get(0, 0);
        bad_v.v_mat.set(0, 0, re + S_SCALE / 10, im);
        let err = verify_leaf_independently(
            CayleyChart::East,
            0,
            1,
            &lo,
            &hi,
            0,
            &bad_v,
            &meas,
            None,
        )
        .unwrap_err();
        assert!(err.contains("Gram defect g_V"), "unexpected bad V err: {err}");

        let mut bad_l = witness;
        match &mut bad_l.obstruction {
            ObstructionWitness::Cubic { l_mat } | ObstructionWitness::Quadratic { l_mat } => {
                let (re, im) = l_mat.get(0, 0);
                l_mat.set(0, 0, re + S_SCALE, im);
            }
        }
        let err = verify_leaf_independently(
            CayleyChart::East,
            0,
            1,
            &lo,
            &hi,
            0,
            &bad_l,
            &meas,
            None,
        )
        .unwrap_err();
        assert!(
            err.contains("Cubic bound failed") || err.contains("Quadratic obstruction failed"),
            "unexpected bad L err: {err}"
        );

        // 5. Under-bounded d_T (simulating old 2/S bug) must fail validate_compact_cover_report.
        let mut bad_dt = base_report.clone();
        let orig_dt = parse_decimal_rational(&bad_dt.arcs[0].subintervals[0].d_t).unwrap();
        let under_dt = orig_dt - BigRational::new(BigInt::one(), BigInt::from(S_SCALE));
        bad_dt.arcs[0].subintervals[0].d_t = format_ratio(&under_dt);
        let err = validate_compact_cover_report(&bad_dt).unwrap_err();
        assert!(err.contains("d_T="), "unexpected bad d_T err: {err}");

        // 6. Lowering cube_upper_norm below the formula RHS must fail validate_compact_cover_report.
        let mut bad_cu_rhs = base_report.clone();
        bad_cu_rhs.arcs[0].subintervals[0].cube_upper_norm = "0/1".to_string();
        bad_cu_rhs.arcs[0].subintervals[0].strict_margin = "1/8".to_string();
        let err = validate_compact_cover_report(&bad_cu_rhs).unwrap_err();
        assert!(
            err.contains("algebraic bound"),
            "unexpected bad cube_upper_norm RHS err: {err}"
        );

        // 7. Lowering z_max below 1 / (s_w_lo^2 * s_v_lo) must fail validate_compact_cover_report.
        let mut bad_z = base_report.clone();
        bad_z.arcs[0].subintervals[0].z_max = "1/2".to_string();
        let err = validate_compact_cover_report(&bad_z).unwrap_err();
        assert!(err.contains("z_max under-bound"), "unexpected bad z_max err: {err}");

        // 8. Synthetic ObstructionKind::Quadratic positive + negative validation controls.
        let mut quad_report = base_report.clone();
        {
            let qsub = &mut quad_report.arcs[0].subintervals[0];
            let g_v = parse_decimal_rational(&qsub.g_v).unwrap();
            let e_v = parse_decimal_rational(&qsub.e_v).unwrap();
            let s_bi = BigInt::from(S_SCALE);
            let s_rat = BigRational::from_integer(s_bi.clone());
            qsub.rank = 19;
            qsub.k_dim = 9;
            let m2 = qsub.k_dim * (qsub.k_dim + 1) / 2;
            assert_eq!(m2, 45);
            let three = BigRational::from_integer(BigInt::from(3));
            let two = BigRational::from_integer(BigInt::from(2));
            let one = BigRational::one();
            let round_pad =
                BigRational::from_integer(BigInt::from(2 * 70usize.max(m2))) / &s_rat;
            let dq_min = &three * &e_v * (&two * (&one + &g_v) + &e_v) + &round_pad;
            let dq_ceil = ceil_rational_at(&dq_min, &s_bi);
            let rem_e = mk(1, 4);
            let norm_l = mk(1, 1);
            let lhs = &rem_e + &norm_l * &dq_ceil;
            assert!(lhs < one);
            qsub.obstruction_kind = ObstructionKind::Quadratic;
            qsub.d_q = format_ratio(&dq_ceil);
            qsub.rem_e = format_ratio(&rem_e);
            qsub.norm_l = format_ratio(&norm_l);
            qsub.cube_upper_norm = "0/1".to_string();
            qsub.cube_upper_z2 = None;
            qsub.quad_lhs = Some(format_ratio(&lhs));
            qsub.strict_margin = format_ratio(&(&one - &lhs));
        }
        quad_report.arcs[0].worst_cube_upper_norm = "0/1".to_string();
        quad_report.arcs[0].min_strict_margin =
            quad_report.arcs[0].subintervals[0].strict_margin.clone();
        assert!(validate_compact_cover_report(&quad_report).is_ok());

        let mut bad_quad_thresh = quad_report.clone();
        bad_quad_thresh.arcs[0].subintervals[0].quad_lhs = Some("1/1".to_string());
        let err = validate_compact_cover_report(&bad_quad_thresh).unwrap_err();
        assert!(err.contains("quad_lhs >= 1"), "unexpected bad quad thresh err: {err}");

        let mut bad_quad_rhs = quad_report.clone();
        bad_quad_rhs.arcs[0].subintervals[0].quad_lhs = Some("1/4".to_string());
        bad_quad_rhs.arcs[0].subintervals[0].strict_margin = "3/4".to_string();
        let err = validate_compact_cover_report(&bad_quad_rhs).unwrap_err();
        assert!(
            err.contains("quad_lhs < rem_e + norm_l * d_Q"),
            "unexpected bad quad rhs err: {err}"
        );
    }

    #[test]
    fn test_dt_round_bound_soundness_across_all_k_dims() {
        let s_bi = BigInt::from(S_SCALE);
        let two_s = BigInt::from(2) * &s_bi;
        let two_s_rat = BigRational::from_integer(two_s.clone());
        for k_dim in 1..=28 {
            let bound = dt_round_bound_rat(k_dim).unwrap();
            let scaled = &bound * &two_s_rat;
            assert!(scaled.is_integer(), "expected integer numerator over 2S for k={k_dim}");
            let num = scaled.numer().clone();
            assert!(&num * &num >= BigInt::from(2 * k_dim));
            let prev = &num - BigInt::one();
            assert!(&prev * &prev < BigInt::from(2 * k_dim));
        }
        assert_eq!(
            dt_round_bound_rat(12).unwrap(),
            BigRational::new(BigInt::from(5), two_s.clone())
        );
        assert_eq!(
            dt_round_bound_rat(28).unwrap(),
            BigRational::new(BigInt::from(4), s_bi.clone())
        );

        // Replay Challenger's explicit (W, V) witness via trace_covector_single_round_s:
        // W[0,0] = S/2, W[6,1] = S, V[0, 0..12] = (1, 1) => every entry rounds from 1/(2S) to 1/S,
        // giving squared Euclidean error = 24 * (1/(2S))^2 = 6 / S^2 > (2/S)^2 while <= (5/(2S))^2.
        let mut w_mat = CMatrixS::zeros(12, 8);
        w_mat.set(0, 0, S_SCALE / 2, 0);
        w_mat.set(6, 1, S_SCALE, 0);
        let mut v_mat = CMatrixS::zeros(28, 12);
        for col in 0..12 {
            v_mat.set(0, col, 1, 1);
        }
        let t_cov = trace_covector_single_round_s(&w_mat, &v_mat).unwrap();
        let exact_entry = BigRational::new(BigInt::one(), two_s);
        let s_rat = BigRational::from_integer(s_bi.clone());
        let mut sum_sq_err = BigRational::zero();
        for col in 0..12 {
            let (qr, qi) = t_cov.get(0, col);
            let er = BigRational::from_integer(BigInt::from(qr)) / &s_rat - &exact_entry;
            let ei = BigRational::from_integer(BigInt::from(qi)) / &s_rat - &exact_entry;
            sum_sq_err += &er * &er + &ei * &ei;
        }
        let s2_bi = &s_bi * &s_bi;
        assert_eq!(sum_sq_err, BigRational::new(BigInt::from(6), s2_bi.clone()));
        assert!(sum_sq_err > BigRational::new(BigInt::from(4), s2_bi));
        let bound_12 = dt_round_bound_rat(12).unwrap();
        assert!(sum_sq_err <= &bound_12 * &bound_12);
    }

    #[test]
    fn zero_or_negative_json_interval_denominator_is_refused() {
        let malformed: [&[u8]; 2] = [br#"{"n":"1","d":"0"}"#, br#"{"n":"1","d":"-1"}"#];
        for raw in malformed {
            let interval = parse_json(raw).expect("well-formed JSON");
            assert_eq!(
                json_interval_ratio(&interval, "n", "d").unwrap_err(),
                "d must be positive",
            );
        }
    }

    #[test]
    fn test_full_s1_compact_cover_and_committed_json_parity() {
        let t0 = std::time::Instant::now();
        let opts = CompactCoverOptions::default();
        let report = certify_v_eq_iu_full_s1_cover(&opts)
            .expect("full S^1 compact cover across all 4 equal-sign components");
        let elapsed = t0.elapsed();
        assert_eq!(report.authority_effect, "None");
        assert!(report.accepted, "expected accepted full S^1 cover");
        assert!(report.full_s1_gluing_verified);
        assert_eq!(report.total_exceptional_brackets, 0);

        let (generated_json, sha) = format_compact_cover_json(&report).expect("format json");
        let cert_path = repo_cert_path();
        let disk_bytes = std::fs::read(&cert_path).unwrap_or_else(|e| {
            panic!(
                "missing committed certificate {}: {e} (generate first via generate_compact_cover_cert_file)",
                cert_path.display()
            )
        });
        assert_eq!(
            disk_bytes,
            generated_json.as_bytes(),
            "committed JSON {} differs from deterministic live generator output",
            cert_path.display()
        );
        // The live generator above already independently verified every interval.
        let (_, summary) = read_compact_cover_json(&disk_bytes).expect("verify canonical JSON");
        assert_eq!(summary.file_sha256, sha);
        assert!(summary.accepted);
        eprintln!(
            "COMPACT_COVER_S1 total_subintervals={} max_depth={} worst_cube_upper_norm={} min_strict_margin={} sha256={} elapsed_ms={}",
            report.total_subintervals,
            report.max_depth_reached,
            report.worst_cube_upper_norm,
            report.min_strict_margin,
            sha,
            elapsed.as_millis()
        );
    }
}

#[cfg(test)]
fn lean_mub_dir() -> std::path::PathBuf {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    if let Some(parent) = manifest_dir.parent() {
        let standalone_lean = parent.join("lean4");
        if standalone_lean.is_dir() {
            if standalone_lean.join("MUB/v_eq_iu_compact_cover.json").is_file()
                && !standalone_lean.join("v_eq_iu_compact_cover.json").is_file()
            {
                return standalone_lean.join("MUB");
            }
            return standalone_lean;
        }
    }
    for ancestor in manifest_dir.ancestors() {
        let candidate = ancestor.join("fm/lean/Math/MUB");
        if candidate.is_dir() {
            return candidate;
        }
    }
    manifest_dir.to_path_buf()
}
