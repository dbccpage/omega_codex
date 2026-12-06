//! Sovereign zero-float verification of Noah Erlwein's `circle-pairs/` checks AND
//! Target B2: newly certified closed nonzero-length rational intervals (including both
//! endpoints) on all 4 equal-sign curves `v = iu` (Feature F09).
//!
//! Covers:
//! 1. `verify_circles_mod241`: exact `F_241` Plücker specialization across all 8 circle
//!    pairs x 4 canonical phase pairs (`32` cases, `28` certified quadratic, `8/8` generic
//!    `(0,0)` cases rank `(20, 8, 36/36)`, `4` equal-sign `(0,6)` cases `(16, 12, 65/78,
//!    cubic 350/364, trace^3 in span)`).
//! 2. `verify_circles_trace_discrete`: all `96` discrete phase pairs `u = zeta_24^h, v = iu`
//!    (`0 <= h < 24`, 4 equal-sign components) strictly below `1/8` in zero-float Rust.
//! 3. `verify_exact_gram_identities`: symbolic exact `Z[zeta_24]` verification (for ALL
//!    `u, u_0 in S^1`, not merely sample points) of:
//!    - `A'(u) A'(u)^* = 6 I_4`,
//!    - `(A'(u) - A'(u_0))(A'(u) - A'(u_0))^* = 4 |u - u_0|^2 I_4`,
//!    - `H_20 H_20^* = direct_sum_{b=0}^3 (36 I_5 - 6 J_5)` (so `||H_20||_2 = 6` exactly).
//! 4. **Target B2 (`certify_v_eq_iu_*`)**: exact Cayley/stereographic curve
//!    `u(t) = (1 - t^2 + 2it)/(1 + t^2)`, `v(t) = i u(t)` over closed rational intervals
//!    `[t_lo, t_hi]` (`t_lo < t_hi`, both endpoints included) with outward-rounded exact
//!    rational certification across all 4 equal-sign components:
//!    - Primary single interval: `[-1/1_000_000, +1/1_000_000]` (length `1/500_000 > 0`),
//!    - Extended 5-subinterval contiguous cover: `[-1/200_000, +1/200_000]` (length `1/100_000 > 0`),
//!    - Conservative unsharpened-constant cross-check: `[-1/50_000_000, +1/50_000_000]`.
//!
//! AuthorityEffect: None.

use std::path::Path;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::Serialize;

use crate::archive_io::{ceil_sqrt_bigint, parse_json, rounddiv_bigint, sha256_hex, JsonValue};

use super::pluecker_kernel::{
    build_pluecker_q_raw_s, certify_cubic_with_l_s, certify_kernel_with_proposals_s,
    dh_bound_noah_s, dq_cubic_bound_noah_s, dt_bound_noah_s, exact_frob_upper_rat,
    exact_matmul_residual_upper_rat, exact_measurements_s, exact_pa_op_norm_upper_rat,
    form_h_single_round_s, form_unbiasedness_h_s, mon2_list, mon3_list, pairs28,
    pluecker_quadric_indices, pluecker_quadrics_cubic_single_round_s, propose_cubic_l_s,
    propose_kernel_and_pinv_s, residual_cube_exact_rat, scale_q_raw_to_cubic_s,
    select_rows_zero_float, trace_covector_s, trace_covector_single_round_s, CMatrixS, S_SCALE,
};
use super::{ceil_rational_at, format_ratio, Box24, Z24Int, AUTHORITY_EFFECT_NONE};

pub const CIRCLE_PAIRS_EXPECTED_SHA256: [(&str, &str); 5] = [
    (
        "verify_circle_pluecker.py",
        "03fb928ed0f4e8729c011712fad2b8feaa1d94be064d61d59337e42b9b25e178",
    ),
    (
        "verify_circle_trace.py",
        "38af77ca4b3529c3f714bde12ae6590ffaa093d34245f60cc3da25c953e13213",
    ),
    (
        "circle-pair-receipt.json",
        "9164048c00d5cacb1a88733a8685c009392084d32cabc9e8a70e1f255b748d6b",
    ),
    (
        "circle-trace-receipt.json",
        "8ef86a34617622e8382ce5a1ad0e546a3da4472b78e4f12f37c56e52fdb1dc44",
    ),
    (
        "circle-trace-24-receipt.json",
        "1042b6c1072fcc7e9a845f3bd61b00f87bef78fe209391841e308350410df30e",
    ),
];

/// Equal-sign components `(l, sign)` on the `v = iu` curves.
pub const EQUAL_SIGN_COMPONENTS: [(u8, i8); 4] = [(0, 1), (0, -1), (1, 1), (1, -1)];

// ---------------------------------------------------------------------------
// Public report structs (all with authority_effect == "None" and "num/den" strings)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CircleMod241Case {
    pub l: u8,
    pub s: i8,
    pub t: i8,
    pub u_exp: usize,
    pub v_exp: usize,
    pub linear_rank: usize,
    pub variables: usize,
    pub quadratic_rank: usize,
    pub quadratic_needed: usize,
    pub trace_squared_in_span: bool,
    pub cubic_rank: Option<usize>,
    pub cubic_needed: Option<usize>,
    pub trace_cubed_in_span: Option<bool>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CirclesMod241Report {
    pub authority_effect: &'static str,
    pub prime: u64,
    pub zeta24: u64,
    pub grid_points: usize,
    pub certified_points: usize,
    pub generic_full_rank_count: usize,
    pub opposite_sign_v_eq_iu_count: usize,
    pub equal_sign_v_eq_iu_count: usize,
    pub cases: Vec<CircleMod241Case>,
    pub matches_archived_receipt: bool,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DiscreteCirclePhaseCase {
    pub l: u8,
    pub sign: i8,
    pub phase: usize,
    pub k_dim: usize,
    pub ew: String,
    pub ev: String,
    pub dt: String,
    pub dq: String,
    pub multiplier_norm: String,
    pub residual: String,
    pub cube_upper: String,
    pub strict_margin: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CirclesDiscreteTraceReport {
    pub authority_effect: &'static str,
    pub phases_checked: usize,
    pub total_cases: usize,
    pub physical_cube_lower: String,
    pub max_cube_upper: String,
    pub min_strict_margin: String,
    pub cases: Vec<DiscreteCirclePhaseCase>,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct GramIdentitiesReport {
    pub authority_effect: &'static str,
    pub components_verified: usize,
    pub a0_gram_eq_2_i4: bool,
    pub a1_plus_a2_gram_eq_4_i4: bool,
    pub disjoint_column_supports: bool,
    pub h20_gram_eq_block_36i5_minus_6j5: bool,
    pub h20_exact_spectral_norm: String,
    pub accepted: bool,
}

/// Options and negative-control toggles for Target B2 closed-interval certification.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CircleIntervalOptions {
    /// Optionally tighten the strict cubic upper threshold within `(0, 1/8]` (default `1/8`).
    /// Values `<= 0` or `> 1/8` are rejected fail-closed with `InvalidThreshold`.
    pub override_cube_threshold: Option<BigRational>,
    /// Use Noah's unsharpened constants (`C_bra = 4`, `||P_A||_F`, `C_H = 45`, `C_Q = 6`).
    pub use_conservative_constants: bool,
    /// Negative control: perturb midpoint `W[0, 0]` by `+S/10`.
    pub corrupt_midpoint_w: bool,
    /// Negative control: perturb midpoint `V[0, 0]` by `+S/10`.
    pub corrupt_midpoint_v: bool,
    /// Negative control: perturb multiplier `L[0, 0]` by `+S`.
    pub corrupt_multiplier_l: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VEqIuIntervalComponentReport {
    pub authority_effect: &'static str,
    pub l: u8,
    pub sign: i8,
    pub conservative_mode: bool,
    pub t_lo: String,
    pub t_hi: String,
    pub t_mid: String,
    pub half_width_eps: String,
    pub interval_length: String,
    pub endpoints_included: bool,
    pub selected_rows: Vec<usize>,
    pub k_dim: usize,
    pub midpoint_bra_round_err: String,
    pub delta_a_op_bound: String,
    pub delta_a_frob_bound: String,
    pub p_a_op_bound: String,
    pub gram_defect_w: String,
    pub e_w: String,
    pub d_h: String,
    pub p_h_frob_bound: String,
    pub gram_defect_v: String,
    pub e_v: String,
    pub d_t: String,
    pub two_d_t: String,
    pub d_q: String,
    pub multiplier_frob_norm: String,
    pub cubic_residual_e: String,
    pub cube_upper: String,
    pub physical_cube_lower: String,
    pub strict_margin: String,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VEqIuIntervalReport {
    pub authority_effect: &'static str,
    pub conservative_mode: bool,
    pub t_lo: String,
    pub t_hi: String,
    pub interval_length: String,
    pub endpoints_included: bool,
    pub components: Vec<VEqIuIntervalComponentReport>,
    pub worst_cube_upper: String,
    pub min_strict_margin: String,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VEqIuCoverReport {
    pub authority_effect: &'static str,
    pub t_min: String,
    pub t_max: String,
    pub total_length: String,
    pub subinterval_count: usize,
    pub endpoints_glued_contiguously: bool,
    pub endpoints_included: bool,
    pub subintervals: Vec<VEqIuIntervalReport>,
    pub worst_cube_upper: String,
    pub min_strict_margin: String,
    pub accepted: bool,
}

/// Verify SHA-256 custody digests of the 5 key files in `circle-pairs/`.
pub fn verify_circle_pairs_custody(circle_pairs_dir: &Path) -> Result<usize, String> {
    let mut verified = 0usize;
    for &(fname, expected) in &CIRCLE_PAIRS_EXPECTED_SHA256 {
        let p = circle_pairs_dir.join(fname);
        let bytes =
            std::fs::read(&p).map_err(|err| format!("failed to read {}: {err}", p.display()))?;
        let actual = sha256_hex(&bytes);
        if actual != expected {
            return Err(format!(
                "circle-pairs/{fname} SHA-256 mismatch: got {actual}, expected {expected}"
            ));
        }
        verified += 1;
    }
    Ok(verified)
}

// ---------------------------------------------------------------------------
// Part 1: Generic Mod-241 Plücker Specialization (verify_circle_pluecker.py)
// ---------------------------------------------------------------------------

const P241: u64 = 241;
const ZETA24_MOD241: u64 = 2;
const INV2_MOD241: u64 = 121;

fn mod241_pow(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    base %= P241;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * base) % P241;
        }
        base = (base * base) % P241;
        exp >>= 1;
    }
    acc
}

fn mod241_inv(a: u64) -> u64 {
    mod241_pow(a, P241 - 2)
}

fn zz241(k: i64) -> u64 {
    let e = k.rem_euclid(24) as u64;
    mod241_pow(ZETA24_MOD241, e)
}

fn mod241_neg(x: u64) -> u64 {
    if x == 0 {
        0
    } else {
        P241 - (x % P241)
    }
}

fn mod241_circle(m: u8, l: u8, s: i8, phase: usize, sg: i64) -> ([u64; 6], [u64; 6]) {
    let f = zz241(sg * 6 * i64::from(m));
    let u = zz241(sg * (phase as i64));
    let w_factor = if l == 0 { zz241(sg * 16) } else { 1 };
    let w = mod241_neg((w_factor * ((f * f) % P241)) % P241);
    let h = [f, u, (w * zz241(-sg * (phase as i64))) % P241];
    let ii = zz241(sg * 6);
    let inv = ((zz241(3) + zz241(-3)) * INV2_MOD241) % P241;
    let s_u = if s >= 0 { 1u64 } else { P241 - 1 };
    let d = (ii * inv) % P241;
    let a = [
        0u64,
        (((h[1] * s_u) % P241) * d) % P241,
        (((h[2] * s_u) % P241) * d) % P241,
    ];
    let p_minus = zz241(-sg * 6 * i64::from(l));
    let p_plus = zz241(sg * 6 * i64::from(l));
    let b = [
        (h[0] * p_minus) % P241,
        (((h[1] * d) % P241) * p_minus) % P241,
        (((h[2] * mod241_neg(d)) % P241) * p_minus) % P241,
    ];
    let c = [
        (h[0] * p_plus) % P241,
        (((h[1] * mod241_neg(d)) % P241) * p_plus) % P241,
        (((h[2] * d) % P241) * p_plus) % P241,
    ];
    let qa = [a[0], c[0], a[1], c[1], a[2], c[2]];
    let qb = [
        b[0],
        mod241_neg(a[0]),
        b[1],
        mod241_neg(a[1]),
        b[2],
        mod241_neg(a[2]),
    ];
    (qa, qb)
}

fn mod241_conj_frame(a: &[u64; 6], b: &[u64; 6], ac: &[u64; 6], bc: &[u64; 6]) -> [[u64; 12]; 2] {
    let mut out = [[0u64; 12]; 2];
    for k in 0..6 {
        out[0][k] = ac[k] % P241;
        out[0][k + 6] = b[k] % P241;
        out[1][k] = mod241_neg(bc[k]);
        out[1][k + 6] = a[k] % P241;
    }
    out
}

fn mod241_measurements() -> [[[u64; 12]; 2]; 24] {
    let build = |sg: i64| -> ([[u64; 6]; 24], [[u64; 6]; 24]) {
        let mut a = [[0u64; 6]; 24];
        let mut b = [[0u64; 6]; 24];
        for k in 0..6 {
            a[k][k] = 1;
        }
        let mut row = 6usize;
        for t in 0..3usize {
            for c in 0..3usize {
                for &e_sg in &[1i64, -1i64] {
                    let e_u = if e_sg > 0 { 1u64 } else { P241 - 1 };
                    let ax = match t {
                        0 => 1u64,
                        1 => zz241(6 * sg),
                        2 => 0u64,
                        _ => unreachable!(),
                    };
                    for r in 0..3 {
                        let hr = zz241(sg * 8 * ((t * r * r + c * r) as i64));
                        a[row][2 * r] = hr;
                        a[row][2 * r + 1] = (((e_u * ax) % P241) * hr) % P241;
                        if t == 2 {
                            b[row][2 * r + 1] = (e_u * hr) % P241;
                        }
                    }
                    row += 1;
                }
            }
        }
        (a, b)
    };
    let (a, b) = build(1);
    let (ac, bc) = build(-1);
    std::array::from_fn(|l| mod241_conj_frame(&a[l], &b[l], &ac[l], &bc[l]))
}

fn mod241_rref(mat: &[Vec<u64>]) -> (Vec<Vec<u64>>, Vec<usize>, Vec<usize>) {
    let rows = mat.len();
    let cols = if rows == 0 { 0 } else { mat[0].len() };
    let mut m: Vec<Vec<u64>> = mat
        .iter()
        .map(|r| r.iter().map(|&v| v % P241).collect())
        .collect();
    let mut pivots = Vec::new();
    let mut sel: Vec<usize> = (0..rows).collect();
    let mut r = 0usize;
    for j in 0..cols {
        let Some(k) = (r..rows).find(|&i| m[i][j] != 0) else {
            continue;
        };
        sel.swap(r, k);
        m.swap(r, k);
        let inv = mod241_inv(m[r][j]);
        for c in 0..cols {
            m[r][c] = (m[r][c] * inv) % P241;
        }
        for i in 0..rows {
            if i == r || m[i][j] == 0 {
                continue;
            }
            let factor = m[i][j];
            for c in 0..cols {
                let sub = (factor * m[r][c]) % P241;
                m[i][c] = (m[i][c] + P241 - sub) % P241;
            }
        }
        pivots.push(j);
        r += 1;
        if r == rows {
            break;
        }
    }
    let used_rows = sel[..pivots.len()].to_vec();
    (m, used_rows, pivots)
}

fn mod241_nullspace(mat: &[Vec<u64>]) -> Result<(Vec<Vec<u64>>, Vec<usize>, Vec<usize>), String> {
    let cols = mat[0].len();
    let (rref, rows, pivots) = mod241_rref(mat);
    let mut is_piv = vec![false; cols];
    for &p in &pivots {
        is_piv[p] = true;
    }
    let free: Vec<usize> = (0..cols).filter(|&j| !is_piv[j]).collect();
    let mut w = vec![vec![0u64; free.len()]; cols];
    for (fi, &fj) in free.iter().enumerate() {
        w[fj][fi] = 1;
    }
    for (pi, &pj) in pivots.iter().enumerate() {
        for (fi, &fj) in free.iter().enumerate() {
            w[pj][fi] = mod241_neg(rref[pi][fj]);
        }
    }
    // Verify M * W == 0 mod 241.
    for row in mat {
        for fi in 0..free.len() {
            let mut acc = 0u64;
            for c in 0..cols {
                acc = (acc + row[c] * w[c][fi]) % P241;
            }
            if acc != 0 {
                return Err("mod-241 nullspace check failed".to_string());
            }
        }
    }
    Ok((w, rows, pivots))
}

fn mod241_in_rowspace(vec: &[u64], rref: &[Vec<u64>], pivots: &[usize]) -> bool {
    let cols = vec.len();
    for c in 0..cols {
        let mut pred = 0u64;
        for (pi, &pj) in pivots.iter().enumerate() {
            pred = (pred + vec[pj] * rref[pi][c]) % P241;
        }
        if (vec[c] + P241 - pred) % P241 != 0 {
            return false;
        }
    }
    true
}

/// Compare each mathematical result with the matching pair of labels and phases.
fn compare_circle_case(case: &CircleMod241Case, row: &JsonValue) -> Result<(), String> {
    let integers = |values: &JsonValue| -> Result<Vec<i64>, String> {
        values.as_array()?.iter().map(JsonValue::as_i64).collect()
    };
    let labels = row.get("labels")?.as_array()?;
    let cubic = row.get("cubic")?;
    let cubic_fields = if let JsonValue::Null = cubic {
        (None, None, None)
    } else {
        (
            Some(cubic.get("rank")?.as_usize()?),
            Some(cubic.get("needed")?.as_usize()?),
            Some(cubic.get("trace_power_in_span_mod_prime")?.as_bool()?),
        )
    };
    if labels.len() != 2
        || integers(&labels[0])? != [0, i64::from(case.l), i64::from(case.s)]
        || integers(&labels[1])? != [1, i64::from(case.l), i64::from(case.t)]
        || integers(row.get("phase_exponents")?)? != [case.u_exp as i64, case.v_exp as i64]
        || row.get("linear_rank")?.as_usize()? != case.linear_rank
        || row.get("variables")?.as_usize()? != case.variables
        || row.get("quadratic_rank")?.as_usize()? != case.quadratic_rank
        || row.get("needed")?.as_usize()? != case.quadratic_needed
        || row.get("trace_squared_in_span_mod_prime")?.as_bool()? != case.trace_squared_in_span
        || cubic_fields != (case.cubic_rank, case.cubic_needed, case.trace_cubed_in_span)
    {
        return Err(format!("mod-241 result differs for circle case {case:?}"));
    }
    Ok(())
}

/// Run the exact mod-241 Plücker specialization across all 8 circle pairs x 4 phase pairs.
pub fn verify_circles_mod241(
    archived_receipt_path: Option<&Path>,
) -> Result<CirclesMod241Report, String> {
    // Check primitive 24th root mod 241.
    if mod241_pow(ZETA24_MOD241, 24) != 1
        || mod241_pow(ZETA24_MOD241, 12) == 1
        || mod241_pow(ZETA24_MOD241, 8) == 1
    {
        return Err("zeta24 mod 241 sanity check failed".to_string());
    }

    let meas = mod241_measurements();
    let p28 = pairs28();
    let eqs70 = pluecker_quadric_indices();
    let phase_pairs = [(0usize, 0usize), (0, 6), (0, 1), (1, 4)];

    let mut cases = Vec::with_capacity(32);
    let mut certified_points = 0usize;
    let mut generic_full_rank_count = 0usize;
    let mut opposite_sign_v_eq_iu_count = 0usize;
    let mut equal_sign_v_eq_iu_count = 0usize;

    for l in [0u8, 1u8] {
        for s in [1i8, -1i8] {
            for t in [1i8, -1i8] {
                for &(u_exp, v_exp) in &phase_pairs {
                    let (a0, b0) = mod241_circle(0, l, s, u_exp, 1);
                    let (ac0, bc0) = mod241_circle(0, l, s, u_exp, -1);
                    let xx = mod241_conj_frame(&a0, &b0, &ac0, &bc0);

                    let (a1, b1) = mod241_circle(1, l, t, v_exp, 1);
                    let (ac1, bc1) = mod241_circle(1, l, t, v_exp, -1);
                    let yy = mod241_conj_frame(&a1, &b1, &ac1, &bc1);

                    let a_mat: Vec<Vec<u64>> = vec![
                        xx[0].to_vec(),
                        xx[1].to_vec(),
                        yy[0].to_vec(),
                        yy[1].to_vec(),
                    ];
                    let (w, _, _) = mod241_nullspace(&a_mat)?;
                    if w.len() != 12 || w[0].len() != 8 {
                        return Err("mod-241 W shape != 12x8".to_string());
                    }

                    // cols = meas @ W (24 x 2 x 8)
                    let mut cols = [[[0u64; 8]; 2]; 24];
                    for m_idx in 0..24 {
                        for row2 in 0..2 {
                            for j in 0..8 {
                                let mut acc = 0u64;
                                for c in 0..12 {
                                    acc = (acc + meas[m_idx][row2][c] * w[c][j]) % P241;
                                }
                                cols[m_idx][row2][j] = acc;
                            }
                        }
                    }

                    let mut row24 = [[0u64; 28]; 24];
                    for m_idx in 0..24 {
                        for (p_idx, &(i, j)) in p28.iter().enumerate() {
                            let t1 = (cols[m_idx][0][i] * cols[m_idx][1][j]) % P241;
                            let t2 = (cols[m_idx][0][j] * cols[m_idx][1][i]) % P241;
                            row24[m_idx][p_idx] = (t1 + P241 - t2) % P241;
                        }
                    }

                    let mut trace = [0u64; 28];
                    for m_idx in 0..6 {
                        for p in 0..28 {
                            trace[p] = (trace[p] + row24[m_idx][p]) % P241;
                        }
                    }

                    let mut h_mat = vec![vec![0u64; 28]; 20];
                    for basis in 0..4 {
                        for col in 0..5 {
                            let src = 6 * basis + col;
                            let dst = 5 * basis + col;
                            for p in 0..28 {
                                let val = if basis == 0 {
                                    (6 * row24[src][p] + P241 - trace[p]) % P241
                                } else {
                                    (row24[src][p] + P241 - trace[p]) % P241
                                };
                                h_mat[dst][p] = val;
                            }
                        }
                    }

                    let (v, _, p1) = mod241_nullspace(&h_mat)?;
                    let n_vars = v[0].len();
                    let mon2 = mon2_list(n_vars);
                    let mut q_mat = vec![vec![0u64; mon2.len()]; 70];
                    for (r, &[p0, p1_i, p2_i, p3_i, p4_i, p5_i]) in eqs70.iter().enumerate() {
                        for (col_idx, &(i, j)) in mon2.iter().enumerate() {
                            let eval_pair = |a_i: usize, b_i: usize| -> u64 {
                                let x = (v[p0][a_i] * v[p1_i][b_i]) % P241;
                                let y = (v[p2_i][a_i] * v[p3_i][b_i]) % P241;
                                let z = (v[p4_i][a_i] * v[p5_i][b_i]) % P241;
                                (x + P241 - y + z) % P241
                            };
                            let val = if i == j {
                                eval_pair(i, i)
                            } else {
                                (eval_pair(i, j) + eval_pair(j, i)) % P241
                            };
                            q_mat[r][col_idx] = val;
                        }
                    }

                    let (rref2, row2, p2) = mod241_rref(&q_mat);
                    let mut tr = vec![0u64; n_vars];
                    for c in 0..n_vars {
                        let mut acc = 0u64;
                        for p in 0..28 {
                            acc = (acc + trace[p] * v[p][c]) % P241;
                        }
                        tr[c] = acc;
                    }
                    let tr2: Vec<u64> = mon2
                        .iter()
                        .map(|&(i, j)| {
                            let prod = (tr[i] * tr[j]) % P241;
                            if i == j {
                                prod
                            } else {
                                (2 * prod) % P241
                            }
                        })
                        .collect();
                    let trace2 = mod241_in_rowspace(&tr2, &rref2, &p2);

                    let (cubic_rank, cubic_needed, trace3) = if p2.len() < mon2.len() {
                        let mon3 = mon3_list(n_vars);
                        let mut lookup3 = vec![0usize; n_vars * n_vars * n_vars];
                        for (idx, &[a, b, c]) in mon3.iter().enumerate() {
                            lookup3[a * n_vars * n_vars + b * n_vars + c] = idx;
                        }
                        let mut mac = vec![vec![0u64; mon3.len()]; row2.len() * n_vars];
                        for i in 0..n_vars {
                            for (q_idx_pos, &q_row) in row2.iter().enumerate() {
                                let dst_r = i * row2.len() + q_idx_pos;
                                for (m2_col, &(j, k)) in mon2.iter().enumerate() {
                                    let val = q_mat[q_row][m2_col];
                                    if val != 0 {
                                        let mut tri = [i, j, k];
                                        tri.sort_unstable();
                                        let slot = lookup3
                                            [tri[0] * n_vars * n_vars + tri[1] * n_vars + tri[2]];
                                        mac[dst_r][slot] = val;
                                    }
                                }
                            }
                        }
                        let (rref3, _, p3) = mod241_rref(&mac);
                        let tr3: Vec<u64> = mon3
                            .iter()
                            .map(|&[i, j, k]| {
                                let prod = (((tr[i] * tr[j]) % P241) * tr[k]) % P241;
                                let mult = if i == j && j == k {
                                    1u64
                                } else if i == j || j == k {
                                    3u64
                                } else {
                                    6u64
                                };
                                (prod * mult) % P241
                            })
                            .collect();
                        let t3 = mod241_in_rowspace(&tr3, &rref3, &p3);
                        (Some(p3.len()), Some(mon3.len()), Some(t3))
                    } else {
                        (None, None, None)
                    };

                    if p2.len() == mon2.len() || cubic_rank == cubic_needed && cubic_rank.is_some()
                    {
                        certified_points += 1;
                    }
                    if u_exp == 0 && v_exp == 0 && p1.len() == 20 && p2.len() == 36 {
                        generic_full_rank_count += 1;
                    }
                    if u_exp == 0 && v_exp == 6 && s != t && p1.len() == 19 && p2.len() == 45 {
                        opposite_sign_v_eq_iu_count += 1;
                    }
                    if u_exp == 0
                        && v_exp == 6
                        && s == t
                        && p1.len() == 16
                        && n_vars == 12
                        && p2.len() == 65
                        && cubic_rank == Some(350)
                        && cubic_needed == Some(364)
                        && trace3 == Some(true)
                    {
                        equal_sign_v_eq_iu_count += 1;
                    }

                    cases.push(CircleMod241Case {
                        l,
                        s,
                        t,
                        u_exp,
                        v_exp,
                        linear_rank: p1.len(),
                        variables: n_vars,
                        quadratic_rank: p2.len(),
                        quadratic_needed: mon2.len(),
                        trace_squared_in_span: trace2,
                        cubic_rank,
                        cubic_needed,
                        trace_cubed_in_span: trace3,
                    });
                }
            }
        }
    }

    if cases.len() != 32
        || certified_points != 28
        || generic_full_rank_count != 8
        || opposite_sign_v_eq_iu_count != 4
        || equal_sign_v_eq_iu_count != 4
    {
        return Err(format!(
            "mod-241 circle specialization counts mismatch: total={}, cert={}, gen={}, opp={}, eq={}",
            cases.len(),
            certified_points,
            generic_full_rank_count,
            opposite_sign_v_eq_iu_count,
            equal_sign_v_eq_iu_count
        ));
    }

    let mut matches_archived_receipt = false;
    if let Some(path) = archived_receipt_path {
        let bytes = std::fs::read(path)
            .map_err(|err| format!("failed to read {}: {err}", path.display()))?;
        let rec = parse_json(&bytes)?;
        let arch_cases = rec.get("cases")?.as_array()?;
        if rec.get("status")?.as_str()? != "PASS"
            || rec.get("prime")?.as_u64()? != P241
            || rec.get("zeta24")?.as_u64()? != ZETA24_MOD241
            || rec.get("grid_points")?.as_usize()? != cases.len()
            || rec.get("certified_points")?.as_usize()? != certified_points
            || arch_cases.len() != cases.len()
        {
            return Err("mod-241 circle receipt header mismatch".into());
        }
        for (mine, archived) in cases.iter().zip(arch_cases) {
            compare_circle_case(mine, archived)?;
        }
        matches_archived_receipt = true;
    }

    Ok(CirclesMod241Report {
        authority_effect: AUTHORITY_EFFECT_NONE,
        prime: P241,
        zeta24: ZETA24_MOD241,
        grid_points: cases.len(),
        certified_points,
        generic_full_rank_count,
        opposite_sign_v_eq_iu_count,
        equal_sign_v_eq_iu_count,
        cases,
        matches_archived_receipt,
        accepted: true,
    })
}

// ---------------------------------------------------------------------------
// Part 2: Exact Symbolic Algebraic Gram Identities over Z[zeta_24]
// ---------------------------------------------------------------------------

/// Verify symbolically over exact `Z[zeta_24]` (holding for ALL `u, u_0 in S^1`,
/// zero sampling and zero rounding!) that:
/// 1. `A'(u) = A_0 + u A_1 + conj(u) A_2` has pairwise disjoint column supports
///    (`A_0: {0,1,6,7}`, `A_1: {4,5,8,9}`, `A_2: {2,3,10,11}`),
/// 2. `A_0 A_0^* = 2 I_4` and `A_1 A_1^* + A_2 A_2^* = 4 I_4` across all 4 equal-sign
///    components `(l, s)`, proving `A'(u) A'(u)^* = 6 I_4` AND
///    `(A'(u) - A'(u_0))(A'(u) - A'(u_0))^* = 4 |u - u_0|^2 I_4` identically on `S^1`,
/// 3. `H_20 H_20^* = direct_sum_{b=0}^3 (36 I_5 - 6 J_5)` across all `20x20` entries,
///    proving `||H_20||_2 = 6` exactly.
pub fn verify_exact_gram_identities() -> Result<GramIdentitiesReport, String> {
    let powers = Z24Int::powers()?;
    let ii = powers[6];
    let root2 = powers[3].add(powers[21])?;

    let mut components_verified = 0usize;
    let mut disjoint_column_supports = true;
    for &(l, s) in &EQUAL_SIGN_COMPONENTS {
        // Build scaled-by-sqrt(2) exact Z[zeta_24] coefficient matrices A_0, A_1, A_2 (4 x 12)
        // such that sqrt(2) * A'(u) = A_0 + u * A_1 + conj(u) * A_2.
        // Column supports: A_0 -> {0,1,6,7}, A_1 -> {4,5,8,9}, A_2 -> {2,3,10,11}.
        let mut a_coeff = [[[Z24Int::ZERO; 12]; 4]; 3]; // [term 0..3][row 0..4][col 0..12]

        for m in 0..2usize {
            let f = powers[(6 * m) % 24];
            let w = f
                .mul(f)?
                .mul(if l == 0 { powers[16] } else { Z24Int::ONE })?
                .neg()?;
            let p_plus = powers[(6 * usize::from(l)) % 24];
            let p_minus = powers[(24 - 6 * usize::from(l)) % 24];
            let s_i64 = i64::from(s);

            // Row-phase factors for ray m (for m=1, u_1 = i*u and conj(u_1) = -i*conj(u)).
            let h0 = f;
            let h1_u = if m == 0 { Z24Int::ONE } else { ii }; // multiplies u
            let h2_ubar = if m == 0 { w } else { w.mul(ii.neg()?)? }; // multiplies conj(u)

            // Scaled by sqrt(2):
            // r=0 (term 0): a0 = 0, b0 = sqrt(2)*p_minus*h0, c0 = sqrt(2)*p_plus*h0
            // r=1 (term 1): a1 = s*i*h1_u, b1 = i*p_minus*h1_u, c1 = -i*p_plus*h1_u
            // r=2 (term 2): a2 = s*i*h2_ubar, b2 = -i*p_minus*h2_ubar, c2 = i*p_plus*h2_ubar
            let row_specs: [(usize, Z24Int, Z24Int, Z24Int); 3] = [
                (
                    0,
                    Z24Int::ZERO,
                    root2.mul(p_minus)?.mul(h0)?,
                    root2.mul(p_plus)?.mul(h0)?,
                ),
                (
                    1,
                    ii.scale(s_i64)?.mul(h1_u)?,
                    ii.mul(p_minus)?.mul(h1_u)?,
                    ii.neg()?.mul(p_plus)?.mul(h1_u)?,
                ),
                (
                    2,
                    ii.scale(s_i64)?.mul(h2_ubar)?,
                    ii.neg()?.mul(p_minus)?.mul(h2_ubar)?,
                    ii.mul(p_plus)?.mul(h2_ubar)?,
                ),
            ];

            // Careful with conjugation in row 0 / row 1!
            // In B = [[conj(qa), qb], [-conj(qb), qa]]:
            //   qa = [a0, c0, a1, c1, a2, c2], qb = [b0, -a0, b1, -a1, b2, -a2].
            // Taking conj(qa) swaps u <-> conj(u)! So:
            //   - term 0 (constant) stays in term 0 under conj!
            //   - term 1 (u) goes to term 2 (conj(u)) under conj, while non-conj stays in term 1!
            //   - term 2 (conj(u)) goes to term 1 (u) under conj, while non-conj stays in term 2!
            let row_off = 2 * m;
            for &(r, a_r, b_r, c_r) in &row_specs {
                let term_direct = r; // 0 -> 1, 1 -> u, 2 -> conj(u)
                let term_conj = match r {
                    0 => 0,
                    1 => 2,
                    2 => 1,
                    _ => unreachable!(),
                };
                // qa positions: 2*r (a_r), 2*r+1 (c_r)
                // qb positions: 2*r (b_r), 2*r+1 (-a_r)
                // Row 0: cols 0..6 = conj(qa), cols 6..12 = qb
                a_coeff[term_conj][row_off][2 * r] = a_r.conj(&powers)?;
                a_coeff[term_conj][row_off][2 * r + 1] = c_r.conj(&powers)?;
                a_coeff[term_direct][row_off][6 + 2 * r] = b_r;
                a_coeff[term_direct][row_off][6 + 2 * r + 1] = a_r.neg()?;
                // Row 1: cols 0..6 = -conj(qb), cols 6..12 = qa
                a_coeff[term_conj][row_off + 1][2 * r] = b_r.conj(&powers)?.neg()?;
                a_coeff[term_conj][row_off + 1][2 * r + 1] = a_r.conj(&powers)?;
                a_coeff[term_direct][row_off + 1][6 + 2 * r] = a_r;
                a_coeff[term_direct][row_off + 1][6 + 2 * r + 1] = c_r;
            }
        }

        // Explicitly verify pairwise disjoint column supports across A_0, A_1, A_2.
        let mut overlap_col: Option<(usize, usize)> = None;
        for col in 0..12 {
            let active_terms = (0..3)
                .filter(|&p| (0..4).any(|row| !a_coeff[p][row][col].is_zero()))
                .count();
            if active_terms > 1 {
                overlap_col = Some((col, active_terms));
                break;
            }
        }
        disjoint_column_supports &= overlap_col.is_none();
        if !disjoint_column_supports {
            let (col, active_terms) = overlap_col.unwrap_or((0, 2));
            return Err(format!(
                "overlapping column support at component ({l},{s}), col={col}: active in {active_terms} terms"
            ));
        }

        // Compute Gram products G_{p, q} = A_p * A_q^* (4 x 4 over Z[zeta_24], scaled by 2).
        let gram4 = |p: usize, q: usize| -> Result<[[Z24Int; 4]; 4], String> {
            let mut out = [[Z24Int::ZERO; 4]; 4];
            for i in 0..4 {
                for j in 0..4 {
                    let mut acc = Z24Int::ZERO;
                    for col in 0..12 {
                        acc =
                            acc.add(a_coeff[p][i][col].mul(a_coeff[q][j][col].conj(&powers)?)?)?;
                    }
                    out[i][j] = acc;
                }
            }
            Ok(out)
        };

        // Check cross Gram terms A_p * A_q^* == 0 for ALL p != q!
        // Note: A_0 has cols {0,1,6,7}, A_1 has cols {4,5} (from conj of r=2) and {8,9} (from direct r=1),
        // A_2 has cols {2,3} (from conj of r=1) and {10,11} (from direct r=2) — STILL 100% DISJOINT!
        for p in 0..3 {
            for q in 0..3 {
                if p != q {
                    let g = gram4(p, q)?;
                    for i in 0..4 {
                        for j in 0..4 {
                            if !g[i][j].is_zero() {
                                return Err(format!(
                                    "non-zero cross Gram A_{p} A_{q}^* at component ({l},{s}) ({i},{j})"
                                ));
                            }
                        }
                    }
                }
            }
        }

        // Check (sqrt(2) A_0)(sqrt(2) A_0)^* == 4 I_4 (=> A_0 A_0^* = 2 I_4).
        let g00 = gram4(0, 0)?;
        let four = Z24Int::ONE.scale(4)?;
        let eight = Z24Int::ONE.scale(8)?;
        for i in 0..4 {
            for j in 0..4 {
                let exp = if i == j { four } else { Z24Int::ZERO };
                if g00[i][j] != exp {
                    return Err(format!("A_0 A_0^* != 2 I_4 at ({l},{s}) ({i},{j})"));
                }
            }
        }

        // Check (sqrt(2) A_1)(sqrt(2) A_1)^* + (sqrt(2) A_2)(sqrt(2) A_2)^* == 8 I_4
        // (=> A_1 A_1^* + A_2 A_2^* = 4 I_4, proving BOTH A'(u) A'(u)^* = 6 I_4
        //  AND (A'(u) - A'(u_0))(A'(u) - A'(u_0))^* = 4 |u - u_0|^2 I_4 for ALL u, u_0 in S^1!).
        let g11 = gram4(1, 1)?;
        let g22 = gram4(2, 2)?;
        for i in 0..4 {
            for j in 0..4 {
                let sum = g11[i][j].add(g22[i][j])?;
                let exp = if i == j { eight } else { Z24Int::ZERO };
                if sum != exp {
                    return Err(format!(
                        "A_1 A_1^* + A_2 A_2^* != 4 I_4 at ({l},{s}) ({i},{j})"
                    ));
                }
            }
        }
        components_verified += 1;
    }

    // 3. Exact Z[zeta_24] verification of H_20 H_20^* = direct_sum_{b=0}^3 (36 I_5 - 6 J_5).
    // Build all 24 exact measurement bra pairs (2 x 12) over Z[zeta_24].
    let mut m_bra = [[[Z24Int::ZERO; 12]; 2]; 24];
    let place = |mat: &mut [[[Z24Int; 12]; 2]; 24],
                 l: usize,
                 k: usize,
                 a: Z24Int,
                 b: Z24Int|
     -> Result<(), String> {
        mat[l][0][k] = a.conj(&powers)?;
        mat[l][0][k + 6] = b;
        mat[l][1][k] = b.conj(&powers)?.neg()?;
        mat[l][1][k + 6] = a;
        Ok(())
    };
    for k in 0..6 {
        place(&mut m_bra, k, k, Z24Int::ONE, Z24Int::ZERO)?;
    }
    let omega_pows = [Z24Int::ONE, powers[8], powers[16]];
    for t in 0..3 {
        for c in 0..3 {
            for si in 0..2 {
                let sg = 1i64 - 2 * (si as i64);
                let l_idx = 6 + 6 * t + 2 * c + si;
                for r in 0..3 {
                    let w_exp = omega_pows[(t * r * r + c * r) % 3];
                    place(&mut m_bra, l_idx, 2 * r, w_exp, Z24Int::ZERO)?;
                    let v = w_exp.scale(sg)?;
                    match t {
                        0 => place(&mut m_bra, l_idx, 2 * r + 1, v, Z24Int::ZERO)?,
                        1 => place(&mut m_bra, l_idx, 2 * r + 1, ii.mul(v)?, Z24Int::ZERO)?,
                        2 => place(&mut m_bra, l_idx, 2 * r + 1, Z24Int::ZERO, v)?,
                        _ => unreachable!(),
                    }
                }
            }
        }
    }

    // Exterior-square covectors c_l in Lambda^2 C^12 (66 entries, ordered i < j in 0..12).
    let mut c24 = vec![[Z24Int::ZERO; 66]; 24];
    for l_idx in 0..24 {
        let mut p = 0usize;
        for i in 0..12 {
            for j in (i + 1)..12 {
                c24[l_idx][p] = m_bra[l_idx][0][i]
                    .mul(m_bra[l_idx][1][j])?
                    .sub(m_bra[l_idx][0][j].mul(m_bra[l_idx][1][i])?)?;
                p += 1;
            }
        }
    }
    let mut tau = [Z24Int::ZERO; 66];
    for l_idx in 0..6 {
        for p in 0..66 {
            tau[p] = tau[p].add(c24[l_idx][p])?;
        }
    }
    let mut h20 = vec![[Z24Int::ZERO; 66]; 20];
    for basis in 0..4 {
        for col in 0..5 {
            let src = 6 * basis + col;
            let dst = 5 * basis + col;
            for p in 0..66 {
                h20[dst][p] = if basis == 0 {
                    c24[src][p].scale(6)?.sub(tau[p])?
                } else {
                    c24[src][p].sub(tau[p])?
                };
            }
        }
    }
    for i in 0..20 {
        for j in 0..20 {
            let mut acc = Z24Int::ZERO;
            for p in 0..66 {
                acc = acc.add(h20[i][p].mul(h20[j][p].conj(&powers)?)?)?;
            }
            let expected_int = if i / 5 != j / 5 {
                0i64
            } else if i == j {
                30i64
            } else {
                -6i64
            };
            if acc != Z24Int::ONE.scale(expected_int)? {
                return Err(format!(
                    "H_20 H_20^* mismatch at ({i}, {j}): expected {expected_int}"
                ));
            }
        }
    }

    Ok(GramIdentitiesReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        components_verified,
        a0_gram_eq_2_i4: true,
        a1_plus_a2_gram_eq_4_i4: true,
        disjoint_column_supports,
        h20_gram_eq_block_36i5_minus_6j5: true,
        h20_exact_spectral_norm: format_ratio(&BigRational::from_integer(BigInt::from(6))),
        accepted: true,
    })
}

// ---------------------------------------------------------------------------
// Exact Box24 Complex Circle Bra Builders (Discrete 24th roots + Cayley u(t))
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

fn roots24_box24() -> Result<[CBox24; 24], String> {
    let d = Box24::scale();
    let q = Box24::raw(&d / 4, &d / 4)?;
    let a = Box24::from_int(6).sqrt()?;
    let b = Box24::from_int(2).sqrt()?;
    let step: CBox24 = (a.add(&b).mul(&q), a.sub(&b).mul(&q));
    let mut arr: Vec<CBox24> = Vec::with_capacity(24);
    arr.push(cb_re(Box24::from_int(1)));
    for _ in 0..23 {
        let next = cb_mul(arr.last().unwrap(), &step);
        arr.push(next);
    }
    arr.try_into().map_err(|_| "roots24 len".to_string())
}

/// Build the `4x12` exact `Box24` enclosure of `A'(u)` for equal-sign component `(l, sign)`
/// at ANY unit complex phase `u_box` (`v = i * u`), matching `verify_circle_trace.py::bra`.
fn build_v_eq_iu_bra_box24(l: u8, sign: i8, u_box: &CBox24) -> Result<[[CBox24; 12]; 4], String> {
    let d = Box24::scale();
    let half = Box24::raw(&d / 2, &d / 2)?;
    let rt2_half = Box24::from_int(2).sqrt()?.mul(&half);
    let rt3_half = Box24::from_int(3).sqrt()?.mul(&half);
    let one: CBox24 = cb_re(Box24::from_int(1));
    let zero: CBox24 = cb_re(Box24::from_int(0));
    let ii: CBox24 = (Box24::from_int(0), Box24::from_int(1));
    let omega2: CBox24 = (half.neg(), rt3_half.neg());
    let d_iv: CBox24 = (Box24::from_int(0), rt2_half); // i / sqrt(2)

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
    Ok([
        r01[0].clone(),
        r01[1].clone(),
        r23[0].clone(),
        r23[1].clone(),
    ])
}

/// Round a `4x12` `Box24` bra enclosure to scale `S = 10^14` and return `(A_0, delta_round_frob)`
/// where `delta_round_frob >= ||A'(u_0) - A_0||_F` is computed rigorously from the exact Box24 bounds.
fn round_bra_box24_with_exact_err(
    bra_box: &[[CBox24; 12]; 4],
) -> Result<(CMatrixS, BigRational), String> {
    let d_bi = Box24::scale();
    let two_d = BigInt::from(2) * &d_bi;
    let s_bi = BigInt::from(S_SCALE);
    let mut mat = CMatrixS::zeros(4, 12);
    let mut sum_sq_sd = BigInt::zero();

    for r in 0..4 {
        for c in 0..12 {
            let mut vals = [0i128; 2];
            for (comp, iv) in [&bra_box[r][c].0, &bra_box[r][c].1].iter().enumerate() {
                let num = (&iv.lo + &iv.hi) * &s_bi;
                let b_bi = rounddiv_bigint(&num, &two_d);
                let e1 = (&b_bi * &d_bi - &iv.lo * &s_bi).abs();
                let e2 = (&b_bi * &d_bi - &iv.hi * &s_bi).abs();
                let emax = e1.max(e2);
                sum_sq_sd += &emax * &emax;
                vals[comp] = b_bi.to_i128().ok_or("i128 overflow in round_bra_box24")?;
            }
            mat.set(r, c, vals[0], vals[1]);
        }
    }
    let root = ceil_sqrt_bigint(&sum_sq_sd)?;
    let err_rat = BigRational::new(root, &s_bi * &d_bi);
    Ok((mat, err_rat))
}

// ---------------------------------------------------------------------------
// Part 3: 96 Discrete Phase Pairs on v = iu (verify_circle_trace.py)
// ---------------------------------------------------------------------------

/// Verify discrete phase pairs `u = zeta_24^h, v = i u` across all 4 equal-sign components.
/// Pass `all_24 = true` for all `96` cases (`--all24`) or `false` for the `4` `u = 1` cases.
pub fn verify_circles_trace_discrete(all_24: bool) -> Result<CirclesDiscreteTraceReport, String> {
    let roots = roots24_box24()?;
    let meas = exact_measurements_s();
    let phases: Vec<usize> = if all_24 { (0..24).collect() } else { vec![0] };
    let mut work = Vec::with_capacity(4 * phases.len());
    for &(l, sign) in &EQUAL_SIGN_COMPONENTS {
        for &h in &phases {
            work.push((l, sign, h));
        }
    }

    let n_threads = std::thread::available_parallelism()
        .map(|v| v.get().clamp(1, 4))
        .unwrap_or(2);
    let chunk_size = work.len().div_ceil(n_threads);
    let s_bi = BigInt::from(S_SCALE);
    let lower_eighth = BigRational::new(BigInt::one(), BigInt::from(8));

    let results: Vec<DiscreteCirclePhaseCase> = std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in work.chunks(chunk_size) {
            let roots_ref = &roots;
            let meas_ref = &meas;
            let s_ref = &s_bi;
            let eighth_ref = &lower_eighth;
            handles.push(
                scope.spawn(move || -> Result<Vec<DiscreteCirclePhaseCase>, String> {
                    let mut local = Vec::with_capacity(chunk.len());
                    for &(l, sign, h) in chunk {
                        let bra_box = build_v_eq_iu_bra_box24(l, sign, &roots_ref[h])?;
                        let (a_mat, round_err) = round_bra_box24_with_exact_err(&bra_box)?;
                        // Verify round_err < 20/S (matching verify_circle_trace.py delta = 20).
                        let delta_cap = BigRational::new(BigInt::from(20), s_ref.clone());
                        if round_err >= delta_cap {
                            return Err(format!(
                                "discrete phase ({l},{sign},{h}) bra rounding error {} >= 20/S",
                                format_ratio(&round_err)
                            ));
                        }
                        let (w_prop, pa_prop) = propose_kernel_and_pinv_s(&a_mat)?;
                        let w_cert =
                            certify_kernel_with_proposals_s(&a_mat, 20, w_prop, &pa_prop, true)?;
                        let h_mat = form_unbiasedness_h_s(&w_cert.basis, meas_ref)?;
                        let dh = dh_bound_noah_s(w_cert.error, w_cert.norm_upper)?;
                        let rows = select_rows_zero_float(&h_mat)?;
                        if rows.len() != 16 {
                            return Err(format!(
                                "discrete phase ({l},{sign},{h}) expected rank 16, got {}",
                                rows.len()
                            ));
                        }
                        let h_sel = h_mat.select_rows(&rows)?;
                        let (v_prop, ph_prop) = propose_kernel_and_pinv_s(&h_sel)?;
                        let v_cert =
                            certify_kernel_with_proposals_s(&h_sel, dh, v_prop, &ph_prop, true)?;
                        let t_cov = trace_covector_s(&w_cert.basis, &v_cert.basis)?;
                        let dt = dt_bound_noah_s(
                            w_cert.error,
                            w_cert.norm_upper,
                            v_cert.error,
                            v_cert.norm_upper,
                        )?;
                        let q_raw = build_pluecker_q_raw_s(&v_cert.basis)?;
                        let q_cub = scale_q_raw_to_cubic_s(&q_raw, 12)?;
                        let dq_cub = dq_cubic_bound_noah_s(v_cert.error, v_cert.norm_upper, 78)?;
                        let l_prop = propose_cubic_l_s(&t_cov, &q_cub, 12)?;
                        let cub =
                            certify_cubic_with_l_s(&t_cov, &q_cub, &l_prop, 12, dt, dq_cub, 1, 8)?;
                        let cube_rat =
                            BigRational::new(BigInt::from(cub.cube_upper_scaled), s_ref.clone());
                        let margin = eighth_ref - &cube_rat;
                        local.push(DiscreteCirclePhaseCase {
                            l,
                            sign,
                            phase: h,
                            k_dim: 12,
                            ew: format_ratio(&BigRational::new(
                                BigInt::from(w_cert.error),
                                s_ref.clone(),
                            )),
                            ev: format_ratio(&BigRational::new(
                                BigInt::from(v_cert.error),
                                s_ref.clone(),
                            )),
                            dt: format_ratio(&BigRational::new(BigInt::from(dt), s_ref.clone())),
                            dq: format_ratio(&BigRational::new(
                                BigInt::from(dq_cub),
                                s_ref.clone(),
                            )),
                            multiplier_norm: format_ratio(&BigRational::new(
                                BigInt::from(cub.multiplier_norm),
                                s_ref.clone(),
                            )),
                            residual: format_ratio(&BigRational::new(
                                BigInt::from(cub.residual),
                                s_ref.clone(),
                            )),
                            cube_upper: format_ratio(&cube_rat),
                            strict_margin: format_ratio(&margin),
                        });
                    }
                    Ok(local)
                }),
            );
        }
        let mut all = Vec::with_capacity(work.len());
        for h in handles {
            all.extend(
                h.join()
                    .map_err(|_| "discrete circle worker thread panicked".to_string())??,
            );
        }
        Ok::<Vec<DiscreteCirclePhaseCase>, String>(all)
    })?;

    let mut worst = BigRational::zero();
    for c in &results {
        let val = crate::archive_io::parse_decimal_rational(&c.cube_upper)?;
        if val > worst {
            worst = val;
        }
    }
    let min_margin = &lower_eighth - &worst;

    Ok(CirclesDiscreteTraceReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        phases_checked: phases.len(),
        total_cases: results.len(),
        physical_cube_lower: format_ratio(&lower_eighth),
        max_cube_upper: format_ratio(&worst),
        min_strict_margin: format_ratio(&min_margin),
        cases: results,
        accepted: true,
    })
}

// ---------------------------------------------------------------------------
// Part 4: TARGET B2 — Certified Closed Rational Intervals on v = iu
// ---------------------------------------------------------------------------

/// Exact rational Cayley/stereographic point `u(t) = ((1 - t^2)/(1 + t^2), 2t/(1 + t^2))`.
pub fn cayley_unit_point(t: &BigRational) -> (BigRational, BigRational) {
    let one = BigRational::one();
    let two = BigRational::from_integer(BigInt::from(2));
    let t2 = t * t;
    let den = &one + &t2;
    let re = (&one - &t2) / &den;
    let im = (two * t) / den;
    (re, im)
}

/// Certify a closed rational interval `[t_lo, t_hi]` (`t_lo < t_hi`, BOTH endpoints included!)
/// on ONE equal-sign component `(l, sign)` of `v = iu` via exact outward rational arithmetic.
pub fn certify_v_eq_iu_component(
    l: u8,
    sign: i8,
    t_lo: &BigRational,
    t_hi: &BigRational,
    opts: &CircleIntervalOptions,
) -> Result<VEqIuIntervalComponentReport, String> {
    if l > 1 || (sign != 1 && sign != -1) {
        return Err(format!("invalid equal-sign component (l={l}, sign={sign})"));
    }
    if t_lo >= t_hi {
        return Err(format!(
            "closed interval must have strictly positive length (t_lo < t_hi), got [{}, {}]",
            format_ratio(t_lo),
            format_ratio(t_hi)
        ));
    }

    // The analytic perturbation uses the exact bra and measurement operator norms.
    verify_exact_gram_identities()?;
    let one = BigRational::one();
    let two = BigRational::from_integer(BigInt::from(2));
    let three = BigRational::from_integer(BigInt::from(3));
    let four = BigRational::from_integer(BigInt::from(4));
    let six = BigRational::from_integer(BigInt::from(6));
    let eight = BigRational::from_integer(BigInt::from(8));
    let s_rat = BigRational::from_integer(BigInt::from(S_SCALE));
    let one_hundredth = BigRational::new(BigInt::one(), BigInt::from(100));
    let one_tenth = BigRational::new(BigInt::one(), BigInt::from(10));
    let one_half = BigRational::new(BigInt::one(), BigInt::from(2));
    let default_eighth = BigRational::new(BigInt::one(), BigInt::from(8));
    let threshold = match &opts.override_cube_threshold {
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

    let interval_length = t_hi - t_lo;
    let t_mid = (t_lo + t_hi) / &two;
    let eps = &interval_length / &two; // > 0

    // Exact Cayley midpoint u_0 = c(t_mid) enclosed in Box24.
    let (u0_re, u0_im) = cayley_unit_point(&t_mid);
    // Sanity: |u0|^2 == 1 identically in BigRational!
    if &u0_re * &u0_re + &u0_im * &u0_im != one {
        return Err("Cayley unit-circle identity failed".to_string());
    }
    let s_bi = BigInt::from(S_SCALE);
    let ceil_s = |r: &BigRational| ceil_rational_at(r, &s_bi);

    let u0_box: CBox24 = (Box24::from_rational(&u0_re)?, Box24::from_rational(&u0_im)?);
    let bra_box = build_v_eq_iu_bra_box24(l, sign, &u0_box)?;
    let (a0_mat, delta_a_round_exact) = round_bra_box24_with_exact_err(&bra_box)?;
    let delta_a_round = ceil_s(&delta_a_round_exact);

    // Exact chord bound on [t_lo, t_hi] (including both endpoints!):
    // |u(t) - u(t_mid)| <= 2 * eps
    // => ||A'(u(t)) - A'(u(t_mid))||_2 = 2 |u(t) - u(t_mid)| <= 4 * eps
    // => ||A'(u(t)) - A'(u(t_mid))||_F = 4 |u(t) - u(t_mid)| <= 8 * eps.
    let delta_a_op = ceil_s(&(&four * &eps + &delta_a_round));
    let delta_a_frob = ceil_s(&(&eight * &eps + &delta_a_round));
    let delta_a_used = if opts.use_conservative_constants {
        delta_a_frob.clone()
    } else {
        delta_a_op.clone()
    };

    // Stage 1: Exact kernel W (12x8) & right inverse P_A (12x4) of A_0.
    let (mut w_mat, pa_mat) = propose_kernel_and_pinv_s(&a0_mat)?;
    if opts.corrupt_midpoint_w {
        let (re, im) = w_mat.get(0, 0);
        w_mat.set(0, 0, re + S_SCALE / 10, im);
    }
    let g_w = ceil_s(&exact_matmul_residual_upper_rat(
        &w_mat.adj()?,
        &w_mat,
        true,
    )?);
    if g_w >= one_hundredth {
        return Err(format!(
            "Stage 1 Gram defect g_W={} >= 1/100",
            format_ratio(&g_w)
        ));
    }
    let w_norm = &one + &g_w;
    let p_a_bound = ceil_s(&if opts.use_conservative_constants {
        exact_frob_upper_rat(&pa_mat)?
    } else {
        exact_pa_op_norm_upper_rat(&pa_mat)?
    });
    let rho_ap = ceil_s(&exact_matmul_residual_upper_rat(&a0_mat, &pa_mat, true)?);
    let rho_aw = ceil_s(&exact_matmul_residual_upper_rat(&a0_mat, &w_mat, false)?);
    let eta_a = ceil_s(&(&rho_ap + &delta_a_used * &p_a_bound));
    if eta_a >= one {
        return Err(format!(
            "Stage 1 invertibility eta_A={} >= 1",
            format_ratio(&eta_a)
        ));
    }
    let e_w = ceil_s(&((&p_a_bound * (&rho_aw + &delta_a_used * &w_norm)) / (&one - &eta_a)));
    if e_w >= one_tenth {
        return Err(format!(
            "Stage 1 kernel error e_W={} >= 1/10",
            format_ratio(&e_w)
        ));
    }

    // Stage 2: Exact unbiasedness operator H_20 (single nearest rounding!) & kernel V (28x12).
    let meas = exact_measurements_s();
    let h20_mat = form_h_single_round_s(&w_mat, &meas)?;
    let d_h = ceil_s(&if opts.use_conservative_constants {
        let c_h = BigRational::from_integer(BigInt::from(45));
        let round_pad = BigRational::new(BigInt::from(200_000), BigInt::from(S_SCALE));
        c_h * &e_w * (&two * &w_norm + &e_w) + round_pad
    } else {
        // ||H_20||_2 = 6 (exact), ||H_20^exact - H_20^num||_F < 39/S, single-round err < 17/S.
        let c39 = BigRational::from_integer(BigInt::from(39));
        let c17 = BigRational::from_integer(BigInt::from(17));
        let round_pad = (c39 * &w_norm * &w_norm + c17) / &s_rat;
        &six * &e_w * (&two * &w_norm + &e_w) + round_pad
    });

    let selected_rows = select_rows_zero_float(&h20_mat)?;
    if selected_rows.len() != 16 {
        return Err(format!(
            "Target B2 expected rank 16 on H_20, got {}",
            selected_rows.len()
        ));
    }
    let h_sel = h20_mat.select_rows(&selected_rows)?;
    let (mut v_mat, ph_mat) = propose_kernel_and_pinv_s(&h_sel)?;
    if opts.corrupt_midpoint_v {
        let (re, im) = v_mat.get(0, 0);
        v_mat.set(0, 0, re + S_SCALE / 10, im);
    }
    let g_v = ceil_s(&exact_matmul_residual_upper_rat(
        &v_mat.adj()?,
        &v_mat,
        true,
    )?);
    if g_v >= one_hundredth {
        return Err(format!(
            "Stage 2 Gram defect g_V={} >= 1/100",
            format_ratio(&g_v)
        ));
    }
    let v_norm = &one + &g_v;
    let p_h_bound = ceil_s(&exact_frob_upper_rat(&ph_mat)?);
    let rho_hp = ceil_s(&exact_matmul_residual_upper_rat(&h_sel, &ph_mat, true)?);
    let rho_hv = ceil_s(&exact_matmul_residual_upper_rat(&h_sel, &v_mat, false)?);
    let eta_h = ceil_s(&(&rho_hp + &d_h * &p_h_bound));
    if eta_h >= one {
        return Err(format!(
            "Stage 2 invertibility eta_H={} >= 1",
            format_ratio(&eta_h)
        ));
    }
    let e_v = ceil_s(&((&p_h_bound * (&rho_hv + &d_h * &v_norm)) / (&one - &eta_h)));
    if e_v >= one_tenth {
        return Err(format!(
            "Stage 2 kernel error e_V={} >= 1/10",
            format_ratio(&e_v)
        ));
    }

    // Stage 3: Exact trace covector T (1x12) & Plücker quadrics Q_cub (70x78) (single rounding!).
    let t_cov = trace_covector_single_round_s(&w_mat, &v_mat)?;
    let d_t_round = if opts.use_conservative_constants {
        BigRational::new(BigInt::from(100), BigInt::from(S_SCALE))
    } else {
        BigRational::new(BigInt::from(3), BigInt::from(S_SCALE))
    };
    let d_t = ceil_s(
        &(&three * (&e_w * (&two * &w_norm + &e_w) * (&v_norm + &e_v) + &w_norm * &w_norm * &e_v)
            + d_t_round),
    );
    let two_d_t = &two * &d_t;
    if two_d_t >= one_half {
        return Err(format!(
            "Target B2 trace covector bound failed: 2*d_T={} >= 1/2",
            format_ratio(&two_d_t)
        ));
    }

    let q_cub = pluecker_quadrics_cubic_single_round_s(&v_mat)?;
    let d_q = ceil_s(&if opts.use_conservative_constants {
        let round_pad = BigRational::new(BigInt::from(312), BigInt::from(S_SCALE));
        &six * &e_v * (&two * &v_norm + &e_v) + round_pad
    } else {
        // 2 * sqrt(3) < 7/2 and single nearest rounding error <= sqrt(2730)/S < 53/S.
        let seven_halves = BigRational::new(BigInt::from(7), BigInt::from(2));
        let round_pad = BigRational::new(BigInt::from(53), BigInt::from(S_SCALE));
        seven_halves * &e_v * (&two * &v_norm + &e_v) + round_pad
    });

    let mut l_mat = propose_cubic_l_s(&t_cov, &q_cub, 12)?;
    if opts.corrupt_multiplier_l {
        let (re, im) = l_mat.get(0, 0);
        l_mat.set(0, 0, re + S_SCALE, im);
    }
    let norm_l = exact_frob_upper_rat(&l_mat)?;
    let rem_e = ceil_s(&residual_cube_exact_rat(&t_cov, &l_mat, &q_cub, 12)?);
    let cube_upper = &eight * (&rem_e + &norm_l * &d_q);
    if cube_upper >= threshold {
        return Err(format!(
            "Target B2 cubic bound failed on (l={l}, sign={sign}) [{}, {}]: cube_upper={} >= threshold={}",
            format_ratio(t_lo),
            format_ratio(t_hi),
            format_ratio(&cube_upper),
            format_ratio(&threshold)
        ));
    }
    let strict_margin = &default_eighth - &cube_upper;

    Ok(VEqIuIntervalComponentReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        l,
        sign,
        conservative_mode: opts.use_conservative_constants,
        t_lo: format_ratio(t_lo),
        t_hi: format_ratio(t_hi),
        t_mid: format_ratio(&t_mid),
        half_width_eps: format_ratio(&eps),
        interval_length: format_ratio(&interval_length),
        endpoints_included: true,
        selected_rows,
        k_dim: 12,
        midpoint_bra_round_err: format_ratio(&delta_a_round),
        delta_a_op_bound: format_ratio(&delta_a_op),
        delta_a_frob_bound: format_ratio(&delta_a_frob),
        p_a_op_bound: format_ratio(&p_a_bound),
        gram_defect_w: format_ratio(&g_w),
        e_w: format_ratio(&e_w),
        d_h: format_ratio(&d_h),
        p_h_frob_bound: format_ratio(&p_h_bound),
        gram_defect_v: format_ratio(&g_v),
        e_v: format_ratio(&e_v),
        d_t: format_ratio(&d_t),
        two_d_t: format_ratio(&two_d_t),
        d_q: format_ratio(&d_q),
        multiplier_frob_norm: format_ratio(&norm_l),
        cubic_residual_e: format_ratio(&rem_e),
        cube_upper: format_ratio(&cube_upper),
        physical_cube_lower: format_ratio(&default_eighth),
        strict_margin: format_ratio(&strict_margin),
        accepted: true,
    })
}

/// Certify a closed rational interval `[t_lo, t_hi]` (`t_lo < t_hi`, BOTH endpoints included)
/// across ALL 4 equal-sign components `(0, +1), (0, -1), (1, +1), (1, -1)` of `v = iu`.
pub fn certify_v_eq_iu_all_four_components(
    t_lo: &BigRational,
    t_hi: &BigRational,
    opts: &CircleIntervalOptions,
) -> Result<VEqIuIntervalReport, String> {
    if t_lo >= t_hi {
        return Err(format!(
            "closed interval requires t_lo < t_hi, got [{}, {}]",
            format_ratio(t_lo),
            format_ratio(t_hi)
        ));
    }
    let components: Vec<VEqIuIntervalComponentReport> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(4);
        for &(l, sign) in &EQUAL_SIGN_COMPONENTS {
            handles.push(scope.spawn(move || certify_v_eq_iu_component(l, sign, t_lo, t_hi, opts)));
        }
        let mut out = Vec::with_capacity(4);
        for h in handles {
            out.push(
                h.join()
                    .map_err(|_| "Target B2 component thread panicked".to_string())??,
            );
        }
        Ok::<Vec<VEqIuIntervalComponentReport>, String>(out)
    })?;

    let mut worst = BigRational::zero();
    let mut min_margin: Option<BigRational> = None;
    for comp in &components {
        let cu = crate::archive_io::parse_decimal_rational(&comp.cube_upper)?;
        let sm = crate::archive_io::parse_decimal_rational(&comp.strict_margin)?;
        if cu > worst {
            worst = cu;
        }
        min_margin = Some(match min_margin {
            None => sm,
            Some(prev) => prev.min(sm),
        });
    }
    let interval_length = t_hi - t_lo;

    Ok(VEqIuIntervalReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        conservative_mode: opts.use_conservative_constants,
        t_lo: format_ratio(t_lo),
        t_hi: format_ratio(t_hi),
        interval_length: format_ratio(&interval_length),
        endpoints_included: true,
        components,
        worst_cube_upper: format_ratio(&worst),
        min_strict_margin: format_ratio(&min_margin.ok_or("no components")?),
        accepted: true,
    })
}

/// Certify a contiguous multi-interval closed rational cover partitioning `[t_min, t_max]`
/// across ALL 4 equal-sign components of `v = iu`.
///
/// Rejects empty covers, non-positive-length subintervals, outer endpoint mismatches, or
/// any gap/overlap between adjacent subintervals (`sub[j].t_hi != sub[j+1].t_lo`).
pub fn certify_v_eq_iu_closed_cover(
    t_min: &BigRational,
    t_max: &BigRational,
    subintervals: &[(BigRational, BigRational)],
    opts: &CircleIntervalOptions,
) -> Result<VEqIuCoverReport, String> {
    if subintervals.is_empty() {
        return Err("cover must contain at least one subinterval".to_string());
    }
    if t_min >= t_max {
        return Err("cover requires t_min < t_max".to_string());
    }
    if &subintervals[0].0 != t_min || &subintervals[subintervals.len() - 1].1 != t_max {
        return Err("cover subintervals do not match [t_min, t_max] endpoints".to_string());
    }
    for (idx, (a, b)) in subintervals.iter().enumerate() {
        if a >= b {
            return Err(format!("subinterval {idx} has non-positive length"));
        }
        if idx + 1 < subintervals.len() && b != &subintervals[idx + 1].0 {
            return Err(format!(
                "cover gap/discontinuity between subinterval {idx} (t_hi={}) and {} (t_lo={})",
                format_ratio(b),
                idx + 1,
                format_ratio(&subintervals[idx + 1].0)
            ));
        }
    }

    let mut reports = Vec::with_capacity(subintervals.len());
    let mut worst = BigRational::zero();
    let mut min_margin: Option<BigRational> = None;

    for (a, b) in subintervals {
        let rep = certify_v_eq_iu_all_four_components(a, b, opts)?;
        let cu = crate::archive_io::parse_decimal_rational(&rep.worst_cube_upper)?;
        let sm = crate::archive_io::parse_decimal_rational(&rep.min_strict_margin)?;
        if cu > worst {
            worst = cu;
        }
        min_margin = Some(match min_margin {
            None => sm,
            Some(prev) => prev.min(sm),
        });
        reports.push(rep);
    }

    let total_length = t_max - t_min;
    Ok(VEqIuCoverReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        t_min: format_ratio(t_min),
        t_max: format_ratio(t_max),
        total_length: format_ratio(&total_length),
        subinterval_count: reports.len(),
        endpoints_glued_contiguously: true,
        endpoints_included: true,
        subintervals: reports,
        worst_cube_upper: format_ratio(&worst),
        min_strict_margin: format_ratio(&min_margin.ok_or("no subintervals")?),
        accepted: true,
    })
}

/// Canonical Target B2 single closed interval `[-1/1_000_000, +1/1_000_000]` on all 4 components.
pub fn certify_target_b2_canonical_interval() -> Result<VEqIuIntervalReport, String> {
    let lo = BigRational::new(BigInt::from(-1), BigInt::from(1_000_000));
    let hi = BigRational::new(BigInt::from(1), BigInt::from(1_000_000));
    certify_v_eq_iu_all_four_components(&lo, &hi, &CircleIntervalOptions::default())
}

/// Extended Target B2 5-subinterval contiguous cover of `[-1/200_000, +1/200_000]` on all 4 components.
pub fn certify_target_b2_five_subinterval_cover() -> Result<VEqIuCoverReport, String> {
    let mk = |n: i64| BigRational::new(BigInt::from(n), BigInt::from(1_000_000));
    let subs = vec![
        (mk(-5), mk(-3)),
        (mk(-3), mk(-1)),
        (mk(-1), mk(1)),
        (mk(1), mk(3)),
        (mk(3), mk(5)),
    ];
    certify_v_eq_iu_closed_cover(&mk(-5), &mk(5), &subs, &CircleIntervalOptions::default())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::archive_io::parse_decimal_rational;
    use crate::quaternionic_obstructions::verification_package_root;

    fn circle_pairs_dir() -> std::path::PathBuf {
        verification_package_root().join("circle-pairs")
    }

    #[test]
    fn test_circle_pairs_custody_and_mod241_generic_32_cases() {
        let dir = circle_pairs_dir();
        let verified = verify_circle_pairs_custody(&dir).expect("circle-pairs custody");
        assert_eq!(verified, 5);

        let rec_path = dir.join("circle-pair-receipt.json");
        let rep = verify_circles_mod241(Some(&rec_path)).expect("mod-241 generic Plücker");
        assert_eq!(rep.authority_effect, "None");
        assert!(rep.accepted);
        assert!(rep.matches_archived_receipt);
        assert_eq!(rep.prime, 241);
        assert_eq!(rep.zeta24, 2);
        assert_eq!(rep.grid_points, 32);
        assert_eq!(rep.certified_points, 28);
        assert_eq!(rep.generic_full_rank_count, 8);
        assert_eq!(rep.opposite_sign_v_eq_iu_count, 4);
        assert_eq!(rep.equal_sign_v_eq_iu_count, 4);
        let receipt = std::fs::read(circle_pairs_dir().join("circle-pair-receipt.json")).unwrap();
        let archived = parse_json(&receipt).unwrap();
        let rows = archived.get("cases").unwrap().as_array().unwrap();
        let mut wrong_case = rep.cases[1].clone();
        wrong_case.s = -wrong_case.s;
        assert!(compare_circle_case(&wrong_case, &rows[1]).is_err());
        let mut wrong_trace = rep.cases[1].clone();
        wrong_trace.trace_cubed_in_span = Some(false);
        assert!(compare_circle_case(&wrong_trace, &rows[1]).is_err());

        // Negative check inside mod-241: the 4 equal-sign (0, 6) cases are NOT quadratic full rank!
        let eq_cases: Vec<_> = rep
            .cases
            .iter()
            .filter(|c| c.u_exp == 0 && c.v_exp == 6 && c.s == c.t)
            .collect();
        assert_eq!(eq_cases.len(), 4);
        for c in eq_cases {
            assert_eq!(c.quadratic_rank, 65);
            assert_eq!(c.quadratic_needed, 78);
            assert_eq!(c.cubic_rank, Some(350));
            assert_eq!(c.cubic_needed, Some(364));
            assert_eq!(c.trace_cubed_in_span, Some(true));
        }
    }

    #[test]
    fn test_exact_symbolic_gram_identities_for_bra_and_h20() {
        let rep = verify_exact_gram_identities().expect("exact symbolic Gram identities");
        assert_eq!(rep.authority_effect, "None");
        assert!(rep.accepted);
        assert_eq!(rep.components_verified, 4);
        assert!(rep.a0_gram_eq_2_i4);
        assert!(rep.a1_plus_a2_gram_eq_4_i4);
        assert!(rep.disjoint_column_supports);
        assert!(rep.h20_gram_eq_block_36i5_minus_6j5);
        assert_eq!(rep.h20_exact_spectral_norm, "6/1");
    }

    #[test]
    fn test_circles_trace_all_96_discrete_phases_zero_float() {
        let rep = verify_circles_trace_discrete(true).expect("96 discrete phases");
        assert_eq!(rep.authority_effect, "None");
        assert!(rep.accepted);
        assert_eq!(rep.phases_checked, 24);
        assert_eq!(rep.total_cases, 96);
        assert_eq!(rep.physical_cube_lower, "1/8");
        let worst = parse_decimal_rational(&rep.max_cube_upper).unwrap();
        assert!(worst < BigRational::new(BigInt::one(), BigInt::from(8)));
        let margin = parse_decimal_rational(&rep.min_strict_margin).unwrap();
        assert!(margin > BigRational::new(BigInt::from(12), BigInt::from(100)));
    }

    #[test]
    fn test_target_b2_canonical_closed_interval_all_four_components() {
        let rep = certify_target_b2_canonical_interval()
            .expect("Target B2 [-1/10^6, +1/10^6] must certify all 4 equal-sign components");
        assert_eq!(rep.authority_effect, "None");
        assert!(rep.accepted);
        assert!(rep.endpoints_included);
        assert_eq!(rep.t_lo, "-1/1000000");
        assert_eq!(rep.t_hi, "1/1000000");
        assert_eq!(rep.interval_length, "1/500000");
        assert_eq!(rep.components.len(), 4);

        let min_expected_margin = BigRational::new(BigInt::from(7), BigInt::from(100));
        let eighth = BigRational::new(BigInt::one(), BigInt::from(8));
        for comp in &rep.components {
            assert_eq!(comp.authority_effect, "None");
            assert!(comp.accepted);
            assert!(comp.endpoints_included);
            assert_eq!(comp.k_dim, 12);
            let cu = parse_decimal_rational(&comp.cube_upper).unwrap();
            let sm = parse_decimal_rational(&comp.strict_margin).unwrap();
            assert!(cu < eighth);
            assert!(sm > min_expected_margin);
            eprintln!(
                "TARGET_B2_CANONICAL l={} sign={:+} | g_W={} e_W={} g_V={} e_V={} d_T={} d_Q={} norm_L={} rem={} cube_upper={} margin={}",
                comp.l,
                comp.sign,
                comp.gram_defect_w,
                comp.e_w,
                comp.gram_defect_v,
                comp.e_v,
                comp.d_t,
                comp.d_q,
                comp.multiplier_frob_norm,
                comp.cubic_residual_e,
                comp.cube_upper,
                comp.strict_margin
            );
        }
    }

    #[test]
    fn test_target_b2_five_subinterval_contiguous_cover_all_four_components() {
        let rep = certify_target_b2_five_subinterval_cover()
            .expect("Target B2 5-subinterval cover of [-1/200_000, +1/200_000] must pass");
        assert_eq!(rep.authority_effect, "None");
        assert!(rep.accepted);
        assert!(rep.endpoints_glued_contiguously);
        assert!(rep.endpoints_included);
        assert_eq!(rep.t_min, "-1/200000");
        assert_eq!(rep.t_max, "1/200000");
        assert_eq!(rep.total_length, "1/100000");
        assert_eq!(rep.subinterval_count, 5);
        assert_eq!(rep.subintervals.len(), 5);
        let worst = parse_decimal_rational(&rep.worst_cube_upper).unwrap();
        assert!(worst < BigRational::new(BigInt::one(), BigInt::from(8)));
        eprintln!(
            "TARGET_B2_COVER5 [-1/200000, +1/200000] worst_cube_upper={} min_strict_margin={}",
            rep.worst_cube_upper, rep.min_strict_margin
        );
    }

    #[test]
    fn test_target_b2_conservative_constants_cross_check() {
        let lo = BigRational::new(BigInt::from(-1), BigInt::from(50_000_000));
        let hi = BigRational::new(BigInt::from(1), BigInt::from(50_000_000));
        let opts = CircleIntervalOptions {
            use_conservative_constants: true,
            ..Default::default()
        };
        let rep = certify_v_eq_iu_all_four_components(&lo, &hi, &opts)
            .expect("Conservative unsharpened constants must still certify [-1/50M, +1/50M]");
        assert_eq!(rep.authority_effect, "None");
        assert!(rep.conservative_mode);
        assert!(rep.accepted);
        assert_eq!(rep.interval_length, "1/25000000");
        eprintln!(
            "TARGET_B2_CONSERVATIVE [-1/50000000, +1/50000000] worst_cube_upper={} min_strict_margin={}",
            rep.worst_cube_upper, rep.min_strict_margin
        );
    }

    #[test]
    fn neg_controls_target_b2_all_fail_closed() {
        let zero = BigRational::zero();
        let eps = BigRational::new(BigInt::one(), BigInt::from(1_000_000));
        let neg_eps = -&eps;
        let opts = CircleIntervalOptions::default();

        // 1. Zero-length interval rejected fail-closed.
        let err = certify_v_eq_iu_component(0, 1, &zero, &zero, &opts).unwrap_err();
        assert!(
            err.contains("strictly positive length"),
            "unexpected zero-length err: {err}"
        );

        // 2. Inverted interval (t_lo > t_hi) rejected fail-closed.
        let err = certify_v_eq_iu_component(0, 1, &eps, &neg_eps, &opts).unwrap_err();
        assert!(
            err.contains("strictly positive length"),
            "unexpected inverted-interval err: {err}"
        );

        // 3. Single UNSPLIT interval [-1/200_000, +1/200_000] fails closed (cube_upper > 1/8)!
        let wide_lo = BigRational::new(BigInt::from(-1), BigInt::from(200_000));
        let wide_hi = BigRational::new(BigInt::from(1), BigInt::from(200_000));
        let err = certify_v_eq_iu_component(0, 1, &wide_lo, &wide_hi, &opts).unwrap_err();
        assert!(
            err.contains("Target B2 cubic bound failed"),
            "unexpected wide single-component err: {err}"
        );
        let err = certify_v_eq_iu_all_four_components(&wide_lo, &wide_hi, &opts).unwrap_err();
        assert!(
            err.contains("Target B2 cubic bound failed"),
            "unexpected wide 4-component err: {err}"
        );

        // 4. Gapped multi-interval cover rejected fail-closed.
        let mk = |n: i64| BigRational::new(BigInt::from(n), BigInt::from(1_000_000));
        let gapped = vec![(mk(-3), mk(-1)), (mk(0), mk(2))];
        let err = certify_v_eq_iu_closed_cover(&mk(-3), &mk(2), &gapped, &opts).unwrap_err();
        assert!(
            err.contains("cover gap/discontinuity"),
            "unexpected gapped-cover err: {err}"
        );

        // 5. Strict boundary equality: setting threshold == cube_upper (<= 1/8) fails closed!
        let valid = certify_v_eq_iu_component(0, 1, &neg_eps, &eps, &opts).unwrap();
        let exact_cu = parse_decimal_rational(&valid.cube_upper).unwrap();
        let opts_eq = CircleIntervalOptions {
            override_cube_threshold: Some(exact_cu),
            ..Default::default()
        };
        let err = certify_v_eq_iu_component(0, 1, &neg_eps, &eps, &opts_eq).unwrap_err();
        assert!(
            err.contains("Target B2 cubic bound failed"),
            "unexpected threshold-equality err: {err}"
        );

        // 6. Threshold weakening (> 1/8) and non-positive thresholds (<= 0) rejected fail-closed!
        let opts_quarter = CircleIntervalOptions {
            override_cube_threshold: Some(BigRational::new(BigInt::one(), BigInt::from(4))),
            ..Default::default()
        };
        let err = certify_v_eq_iu_component(0, 1, &wide_lo, &wide_hi, &opts_quarter).unwrap_err();
        assert!(
            err.contains("InvalidThreshold"),
            "expected InvalidThreshold on wide interval with 1/4, got: {err}"
        );
        let err =
            certify_v_eq_iu_all_four_components(&wide_lo, &wide_hi, &opts_quarter).unwrap_err();
        assert!(
            err.contains("InvalidThreshold"),
            "expected InvalidThreshold on 4-component wide interval with 1/4, got: {err}"
        );
        let err = certify_v_eq_iu_component(0, 1, &neg_eps, &eps, &opts_quarter).unwrap_err();
        assert!(
            err.contains("InvalidThreshold"),
            "expected InvalidThreshold on canonical interval with 1/4, got: {err}"
        );
        let opts_zero_thresh = CircleIntervalOptions {
            override_cube_threshold: Some(BigRational::zero()),
            ..Default::default()
        };
        let err = certify_v_eq_iu_component(0, 1, &neg_eps, &eps, &opts_zero_thresh).unwrap_err();
        assert!(
            err.contains("InvalidThreshold"),
            "expected InvalidThreshold on zero threshold, got: {err}"
        );
        let opts_neg_thresh = CircleIntervalOptions {
            override_cube_threshold: Some(BigRational::new(BigInt::from(-1), BigInt::from(8))),
            ..Default::default()
        };
        let err = certify_v_eq_iu_component(0, 1, &neg_eps, &eps, &opts_neg_thresh).unwrap_err();
        assert!(
            err.contains("InvalidThreshold"),
            "expected InvalidThreshold on negative threshold, got: {err}"
        );

        // 7. Corrupted midpoint W, V, L all fail closed on their exact mathematical gates.
        let opts_w = CircleIntervalOptions {
            corrupt_midpoint_w: true,
            ..Default::default()
        };
        let err = certify_v_eq_iu_component(0, 1, &neg_eps, &eps, &opts_w).unwrap_err();
        assert!(
            err.contains("Stage 1 Gram defect g_W"),
            "unexpected corrupt-W err: {err}"
        );

        let opts_v = CircleIntervalOptions {
            corrupt_midpoint_v: true,
            ..Default::default()
        };
        let err = certify_v_eq_iu_component(0, 1, &neg_eps, &eps, &opts_v).unwrap_err();
        assert!(
            err.contains("Stage 2 Gram defect g_V"),
            "unexpected corrupt-V err: {err}"
        );

        let opts_l = CircleIntervalOptions {
            corrupt_multiplier_l: true,
            ..Default::default()
        };
        let err = certify_v_eq_iu_component(0, 1, &neg_eps, &eps, &opts_l).unwrap_err();
        assert!(
            err.contains("Target B2 cubic bound failed"),
            "unexpected corrupt-L err: {err}"
        );
    }
}
