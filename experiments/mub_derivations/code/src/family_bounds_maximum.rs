//! Kit 2 (`kits/family-maximum.zip`) complete zero-float 7-stage verifier for the
//! continuous-family maximum `E_+` at the algebraic double-collision tip
//! `alpha = exp(i pi/6) * sqrt(-9 + 6 sqrt(3))`, plus shared `Jet3` marked frames
//! reused by Kit 3 (`family-minimum.zip`).
//!
//! Stages M1-M7:
//! - M1: 787-square quadtree cover (`peak-witnesses.json`: 315 `"rows"` + 472 `"spectral"`,
//!   exact disjoint cover of unmasked `DOMAIN`, corner-cached `exact_clock`, exact rational
//!   equality on every square).
//! - M2: Algebraic tip `tip_clock` repeated cubic roots + `factor.json.gz` replay proving
//!   `L = 4438965751882187 / 25000000000000000`.
//! - M3: Localization (21 boxes inside `[u_c +- 1/25000] x [v_c +- 1/25000]`) + moving-tip
//!   3rd-order Taylor jet concavity (`mu = 2`) + `U < 1795/10000 < (24 - sqrt(6))/120`.
//! - M4: Degree-8 tip exterior lift (`[112, 112, 112]` blocks strictly PD via `certify_pd`).
//! - M5: 24-cap Newton contraction (`newton-proposals.json`, `r` shrinks to `<= 21/10^8`).
//! - M6: 24-cap moving Hessian audit (`slopes.json`, all 4 sign branches, `min curvature > 122/100`).
//! - M7: Exact `Q(s, r, i)` 24-ray single unitary orbit (`3` generators, diameter `5`) +
//!   37-digit tip height `100 E_+ in [17.7558630075735680075988118320310222505, ...506]`.
//!
//! Zero floating-point operations anywhere in this module.
//!
//! AuthorityEffect: None.

#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

use crate::archive_io::{
    div_ceil_bigint, div_floor_bigint, gunzip_bytes, parse_decimal_rational, parse_json,
};
use crate::family_bounds::boundary::{verify_internal_sha256_manifest, ArchiveSource};
use crate::family_bounds::chart::{
    clock_transform, enclosure_rows, enclosure_spectral, exact_clock, point_coordinates,
    prepared_chart, root_pair_jet, tip_clock, tip_rational_uv, BALL_Q,
};
use crate::family_bounds::fixed_int::{
    dot_z, norm2_z, omega_roots, round_half_to_even, scale_bigint, upper_unscaled_state, Jet3,
    ScaleR, ScaleZ, I256,
};
use crate::family_bounds::gram::{
    certify_pd, mono_from_indices, mono_index_sum, mono_multinom, mons_tuples,
    parse_factor_json_direct, replay_factor_gz_bytes, MonoKey, MONO_UNIT,
};

pub(crate) const FAMILY_MAXIMUM_ZIP_SHA256: &str =
    "3545b012444dc6c207538abeb871ed0441ef51db0f26e46e259e193939bea878";

/// Optional mutation hooks used strictly for negative control verification.
#[derive(Clone, Debug, Default)]
pub(crate) struct MaximumMutations {
    /// Drop 1 leaf from the 787-square cover to break quadtree completeness.
    pub drop_one_witness_leaf: bool,
    /// Perturb `(block_idx, flat_idx, delta)` in `exact-tip-tight/.../factor.json.gz`.
    pub perturb_tip_factor: Option<(usize, usize, i128)>,
    /// Corrupt the basis permutation on the first selected unitary generator in `symmetry_exact`.
    pub corrupt_symmetry_perm: bool,
    /// Inflate moving-tip energy upper bound by this rational delta to break `E - L < e`.
    pub inflate_tip_energy: Option<BigRational>,
}

#[derive(Clone, Debug)]
pub(crate) struct MaximumVerificationData {
    pub outer_witness_squares: usize,
    pub rows_squares: usize,
    pub spectral_squares: usize,
    pub localized_boxes: usize,
    pub tip_gram_lower: BigRational,
    pub tip_height_lower: BigRational,
    pub tip_height_upper: BigRational,
    pub tip_percent_outward: [String; 2],
    pub moving_hessian_min_curvature: BigRational,
    pub tip_equality_rays: usize,
    pub unitary_generators: usize,
    pub unitary_orbit_diameter: usize,
    pub unitary_orbits: usize,
    pub strictly_below_isolated_wall: bool,
    pub newton_radius_upper: BigRational,
    pub chart_delta_upper: BigRational,
}

fn gcd_bigint(mut a: BigInt, mut b: BigInt) -> BigInt {
    a = a.abs();
    b = b.abs();
    while !b.is_zero() {
        let r = a % &b;
        a = b;
        b = r;
    }
    a
}

fn lcm_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    if a.is_zero() || b.is_zero() {
        return BigInt::zero();
    }
    let g = gcd_bigint(a.clone(), b.clone());
    (a / g).abs() * b.abs()
}

fn div_floor_i64(a: i64, b: i64) -> i64 {
    debug_assert!(b > 0);
    let q = a / b;
    let r = a % b;
    if r < 0 {
        q - 1
    } else {
        q
    }
}

// ---------------------------------------------------------------------------
// Shared 3rd-Order Marked-Chart Taylor Jet Frames (`centered_caps.py::frames`)
// ---------------------------------------------------------------------------

/// Build the 18x6 `Jet3` marked-chart measurement frames at `(ur, vr)`.
/// Matches `boundary/chart/centered_caps.py::frames` bit-for-bit.
/// Shared by `maximum.rs` (Stage M3) and `minimum.rs` (Stages F5 & F7).
pub(crate) fn centered_caps_frames(ur: ScaleR, vr: ScaleR) -> Result<Vec<[Jet3; 6]>, String> {
    let one = Jet3::constant(ScaleZ::ONE, 0);
    let u = Jet3::constant(ScaleZ::from_re(ur), 0) + Jet3::constant(ScaleZ::ONE, 1);
    let v = Jet3::constant(ScaleZ::from_re(vr), 0) + Jet3::constant(ScaleZ::ONE, 2);

    let mob = |t: Jet3| -> Result<Jet3, String> {
        let t2 = t * t;
        let num = one - t2 + t.scale(ScaleZ::from_int(0, 2));
        let inv = (one + t2).pw(-1)?;
        Ok(num * inv)
    };
    let z = mob(u)?;
    let w = mob(v)?.scale(ScaleZ::IMAG);
    let zc = z.conj();
    let wc = w.conj();
    let n_jet = (-(zc * zc + wc * wc)).div_real(ScaleR::from_int(2))?;
    let rec = (zc * w).im().pw(-1)?;
    let x_jet = (n_jet.conj() * w).im() * rec;
    let y_jet = (zc * n_jet).im() * rec;

    let circ = |q: Jet3, g: Jet3| -> Result<[Jet3; 3], String> {
        let s = (one - g * g).pw(1)?.scale(ScaleZ::IMAG);
        Ok([one, q * q, q * (g - s)])
    };
    let mat_a = circ(z, x_jet)?;
    let mat_c = circ(w, y_jet)?;

    let rt = omega_roots()?;
    let mut phase = [Jet3::ZERO; 3];
    for k in 0..3 {
        let mut ak = Jet3::ZERO;
        let mut ck = Jet3::ZERO;
        for j in 0..3 {
            let w_kj = rt[(k * j) % 3];
            ak = ak + mat_a[j].scale(w_kj);
            ck = ck + mat_c[j].scale(w_kj);
        }
        let g = ak * ck;
        let norm_inv = (g * g.conj()).re().pw(-2)?;
        phase[k] = g.conj().scale(ScaleZ::IMAG) * norm_inv;
    }

    let r6 = ScaleR::from_int(6).sqrt()?;
    let mut rows = vec![[Jet3::ZERO; 6]; 18];
    for i in 0..6 {
        rows[i][i] = one;
    }
    for j in 0..6 {
        let b = j / 3;
        let sgn = ScaleZ::from_int(1 - 2 * (b as i128), 0);
        for i in 0..3 {
            let idx1 = (j + 3 - i) % 3;
            let idx2 = (i + 6 - j) % 3;
            let top = if b == 0 { mat_a[idx1] } else { mat_c[idx1] };
            let bot = if b == 0 { mat_c[idx2] } else { mat_a[idx2] };
            rows[6 + j][i] = top.div_real(r6)?;
            rows[6 + j][3 + i] = bot.conj().scale(sgn).div_real(r6)?;
        }
    }
    for j in 0..6 {
        let b = j / 3;
        let sgn = ScaleZ::from_int(1 - 2 * (b as i128), 0);
        for k in 0..3 {
            let w_kj = rt[(k * j) % 3];
            rows[12 + j][k] = Jet3::constant(w_kj, 0).div_real(r6)?;
            rows[12 + j][3 + k] = phase[j % 3].scale(w_kj * sgn).div_real(r6)?;
        }
    }
    Ok(rows)
}

// ---------------------------------------------------------------------------
// Stage M1: 787-Square Exterior Quadtree Cover (`tighten.py` + `strongest.py`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct WitnessLeaf {
    cell: (i64, i64, i64),
    state: [(i128, i128); 6],
    bound: BigRational,
    spectral: bool,
}

fn cell_box(c: (i64, i64, i64)) -> (BigRational, BigRational, BigRational) {
    (
        BigRational::new(BigInt::from(c.0), BigInt::from(c.2)),
        BigRational::new(BigInt::from(c.1), BigInt::from(c.2)),
        BigRational::new(BigInt::one(), BigInt::from(c.2)),
    )
}

fn cell_children(c: (i64, i64, i64)) -> [(i64, i64, i64); 4] {
    let (i, j, d) = c;
    [
        (2 * i, 2 * j, 2 * d),
        (2 * i, 2 * j + 1, 2 * d),
        (2 * i + 1, 2 * j, 2 * d),
        (2 * i + 1, 2 * j + 1, 2 * d),
    ]
}

fn strongest_mask(c: (i64, i64, i64)) -> bool {
    let (u, v, h) = cell_box(c);
    let d0 = BigRational::new(BigInt::from(-65), BigInt::from(256));
    let d1 = BigRational::new(BigInt::from(30), BigInt::from(256));
    let d2 = BigRational::new(BigInt::from(-69), BigInt::from(256));
    let d3 = BigRational::new(BigInt::from(30), BigInt::from(256));
    if &u + &h <= d0 || u >= d1 || &v + &h <= d2 || v >= d3 {
        return true;
    }
    let Ok(prep) = prepared_chart(&u, &v, &h, 0) else {
        return false;
    };
    let az = prep.alpha.a;
    let upper_x = az.x + az.r;
    let lower_y = az.y - az.r;
    if upper_x < 0 || az.y + az.r < 0 {
        return true;
    }
    if lower_y > 0 {
        let lhs = BigInt::from(3u32) * BigInt::from(lower_y) * BigInt::from(lower_y);
        let rhs = BigInt::from(upper_x) * BigInt::from(upper_x);
        if lhs > rhs {
            return true;
        }
    }
    let Ok((p, q)) = root_pair_jet(prep.z, prep.x) else {
        return false;
    };
    let Ok((r, s)) = root_pair_jet(prep.w, prep.y) else {
        return false;
    };
    for (left, right) in [(p, prep.a), (q, prep.a), (prep.c, r), (prep.c, s)] {
        if let Ok(diff_a) = left.a.sub(right.a) {
            if let Ok(test) = az.conj().mul(diff_a) {
                if test.x - test.r > 0 {
                    return true;
                }
            }
        }
    }
    false
}

fn parse_peak_witnesses(raw: &[u8]) -> Result<Vec<WitnessLeaf>, String> {
    let json = parse_json(raw)?;
    let arr = json.as_array()?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let obj = item.as_object()?;
        let cell_a = item.get("cell")?.as_array()?;
        if cell_a.len() != 3 {
            return Err("peak-witness cell length != 3".to_string());
        }
        let cell = (
            cell_a[0].as_i64()?,
            cell_a[1].as_i64()?,
            cell_a[2].as_i64()?,
        );
        let state_a = item.get("state")?.as_array()?;
        if state_a.len() != 6 {
            return Err("peak-witness state length != 6".to_string());
        }
        let mut state = [(0i128, 0i128); 6];
        for (i, p) in state_a.iter().enumerate() {
            let pa = p.as_array()?;
            state[i] = (pa[0].as_i128()?, pa[1].as_i128()?);
        }
        let bound = item.get("bound")?.as_exact_rational()?;
        let spectral = match obj.get("mode") {
            None => false,
            Some(v) => match v.as_str()? {
                "rows" => false,
                "spectral" => true,
                other => return Err(format!("unknown peak-witness mode {other:?}")),
            },
        };
        out.push(WitnessLeaf {
            cell,
            state,
            bound,
            spectral,
        });
    }
    Ok(out)
}

fn verify_stage_m1(leaves: &[WitnessLeaf]) -> Result<(BigRational, usize, usize), String> {
    let mut initial_roots = Vec::with_capacity(49);
    for i in -5..2i64 {
        for j in -5..2i64 {
            initial_roots.push((i, j, 16i64));
        }
    }

    let mut groups: BTreeMap<(i64, i64, i64), BTreeMap<(i64, i64, i64), usize>> = BTreeMap::new();
    for &r in &initial_roots {
        groups.insert(r, BTreeMap::new());
    }

    let mut distinct_corners: BTreeSet<(BigRational, BigRational)> = BTreeSet::new();
    let mut rows_count = 0usize;
    let mut spectral_count = 0usize;
    for (idx, leaf) in leaves.iter().enumerate() {
        let (i, j, d) = leaf.cell;
        if d < 16 || (d & (d - 1)) != 0 {
            return Err(format!("invalid dyadic denominator {d} in peak-witnesses"));
        }
        let factor = d / 16;
        let root = (div_floor_i64(i, factor), div_floor_i64(j, factor), 16);
        let bucket = groups
            .get_mut(&root)
            .ok_or_else(|| format!("peak-witness cell {:?} outside 49 initial roots", leaf.cell))?;
        if bucket.insert(leaf.cell, idx).is_some() {
            return Err(format!("duplicate peak-witness cell {:?}", leaf.cell));
        }
        let (u, v, h) = cell_box(leaf.cell);
        for a in [0, 1] {
            for b in [0, 1] {
                let cu = if a == 0 { u.clone() } else { &u + &h };
                let cv = if b == 0 { v.clone() } else { &v + &h };
                distinct_corners.insert((cu, cv));
            }
        }
        if leaf.spectral {
            spectral_count += 1;
        } else {
            rows_count += 1;
        }
    }

    // Precompute exact_clock(u, v) for all distinct corners across available cores!
    let corners_vec: Vec<(BigRational, BigRational)> = distinct_corners.into_iter().collect();
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(4);
    let corner_next = AtomicUsize::new(0);
    let corner_out: Vec<Mutex<Option<Result<[[ScaleZ; 6]; 18], String>>>> =
        (0..corners_vec.len()).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let idx = corner_next.fetch_add(1, Ordering::Relaxed);
                if idx >= corners_vec.len() {
                    break;
                }
                let (ref u, ref v) = corners_vec[idx];
                let res = exact_clock(u, v).map(|(rays, _)| rays);
                *corner_out[idx].lock().expect("lock") = Some(res);
            });
        }
    });
    let mut corner_map: HashMap<(BigRational, BigRational), [[ScaleZ; 6]; 18]> =
        HashMap::with_capacity(corners_vec.len());
    for (idx, slot) in corner_out.into_iter().enumerate() {
        let rays = slot
            .into_inner()
            .expect("unlock")
            .ok_or("missing corner")??;
        corner_map.insert(corners_vec[idx].clone(), rays);
    }

    // Verify all 49 root subtrees in parallel!
    let root_jobs: Vec<((i64, i64, i64), BTreeMap<(i64, i64, i64), usize>)> =
        groups.into_iter().collect();
    let job_next = AtomicUsize::new(0);
    let job_out: Vec<Mutex<Option<Result<(BigRational, usize), String>>>> =
        (0..root_jobs.len()).map(|_| Mutex::new(None)).collect();
    let eight_q = BigInt::from(8i128 * BALL_Q);

    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let idx = job_next.fetch_add(1, Ordering::Relaxed);
                if idx >= root_jobs.len() {
                    break;
                }
                let (root, ref listed) = root_jobs[idx];
                let res = (|| -> Result<(BigRational, usize), String> {
                    let mut seen: BTreeSet<(i64, i64, i64)> = BTreeSet::new();
                    let mut largest = BigRational::zero();
                    let mut stack = vec![root];
                    while let Some(c) = stack.pop() {
                        if strongest_mask(c) {
                            continue;
                        }
                        if let Some(&leaf_idx) = listed.get(&c) {
                            seen.insert(c);
                            let leaf = &leaves[leaf_idx];
                            let (u, v, h) = cell_box(c);
                            let mut max_cap = BigRational::zero();
                            for a in [0, 1] {
                                for b in [0, 1] {
                                    let cu = if a == 0 { u.clone() } else { &u + &h };
                                    let cv = if b == 0 { v.clone() } else { &v + &h };
                                    let rays = corner_map
                                        .get(&(cu, cv))
                                        .ok_or("missing cached corner rays")?;
                                    let cap = upper_unscaled_state(rays, &leaf.state)?;
                                    if cap > max_cap {
                                        max_cap = cap;
                                    }
                                }
                            }
                            let curv = if leaf.spectral {
                                enclosure_spectral(&u, &v, &h).map_err(String::from)?
                            } else {
                                enclosure_rows(&u, &v, &h).map_err(String::from)?
                            };
                            let interp = &h
                                * &h
                                * BigRational::new(BigInt::from(curv.0 + curv.1), eight_q.clone());
                            let val = max_cap + interp;
                            if val != leaf.bound {
                                return Err(format!("peak-witness bound mismatch on cell {c:?}"));
                            }
                            if val > largest {
                                largest = val;
                            }
                        } else {
                            if c.2 >= (1i64 << 26) {
                                return Err(format!("uncovered quadtree cell {c:?}"));
                            }
                            for k in cell_children(c) {
                                stack.push(k);
                            }
                        }
                    }
                    if seen.len() != listed.len() {
                        return Err(format!(
                            "unused peak-witness leaves under root {root:?}: seen {} of {}",
                            seen.len(),
                            listed.len()
                        ));
                    }
                    Ok((largest, seen.len()))
                })();
                *job_out[idx].lock().expect("lock") = Some(res);
            });
        }
    });

    let mut global_max = BigRational::zero();
    let mut total_seen = 0usize;
    for slot in job_out {
        let (m, cnt) = slot
            .into_inner()
            .expect("unlock")
            .ok_or("missing M1 job")??;
        if m > global_max {
            global_max = m;
        }
        total_seen += cnt;
    }
    if total_seen != leaves.len() {
        return Err(format!(
            "peak-witness total seen {total_seen} != {}",
            leaves.len()
        ));
    }
    Ok((global_max, rows_count, spectral_count))
}

// ---------------------------------------------------------------------------
// Stage M3: Localization & Moving-Tip 3rd-Order Jet Concavity
// ---------------------------------------------------------------------------

fn moving_tip_envelope(
    width: &BigRational,
    witnesses: &[[[(i128, i128); 6]; 3]],
) -> Result<Jet3, String> {
    let (uc, vc) = tip_rational_uv()?;
    let rad = ScaleR::from_rational_pair(&(-width), width)?;
    let rows = centered_caps_frames(uc + rad, vc + rad)?;
    let du = Jet3::constant(ScaleZ::from_re(rad), 0) + Jet3::constant(ScaleZ::ONE, 1);
    let dv = Jet3::constant(ScaleZ::from_re(rad), 0) + Jet3::constant(ScaleZ::ONE, 2);

    let scale_1e12 = 1_000_000_000_000i128;
    let mut total = Jet3::ZERO;
    for orbit in witnesses {
        let mut state = [Jet3::ZERO; 6];
        for i in 0..6 {
            let x = ScaleZ::new(
                ScaleR::from_ratio_i128(orbit[0][i].0, scale_1e12)?,
                ScaleR::from_ratio_i128(orbit[0][i].1, scale_1e12)?,
            );
            let y = ScaleZ::new(
                ScaleR::from_ratio_i128(orbit[1][i].0, scale_1e12)?,
                ScaleR::from_ratio_i128(orbit[1][i].1, scale_1e12)?,
            );
            let z = ScaleZ::new(
                ScaleR::from_ratio_i128(orbit[2][i].0, scale_1e12)?,
                ScaleR::from_ratio_i128(orbit[2][i].1, scale_1e12)?,
            );
            state[i] = Jet3::constant(x, 0) + du.scale(y) + dv.scale(z);
        }
        let mut norm_j = Jet3::ZERO;
        for q in &state {
            norm_j = norm_j + (*q * q.conj()).re();
        }
        let mut moment = Jet3::ZERO;
        for ray in &rows {
            let mut amp = Jet3::ZERO;
            for i in 0..6 {
                amp = amp + ray[i].conj() * state[i];
            }
            let prob = (amp * amp.conj()).re();
            moment = moment + prob * prob;
        }
        let inv_n2 = (norm_j * norm_j).pw(-1)?;
        total = total + moment * inv_n2;
    }
    total.div_real(ScaleR::from_int(3 * witnesses.len() as i128))
}

struct MovingTipResult {
    mu: BigRational,
    tip_energy_upper: BigRational,
    avg_grad_sq_upper: BigRational,
    envelope_upper: BigRational,
}

fn verify_moving_tip(
    width: &BigRational,
    witnesses: &[[[(i128, i128); 6]; 3]],
    inflate_tip_energy: Option<&BigRational>,
) -> Result<MovingTipResult, String> {
    let mid = moving_tip_envelope(&BigRational::zero(), witnesses)?;
    let boxjet = moving_tip_envelope(width, witnesses)?;
    let r = ScaleR::from_rational_pair(&(-width), width)?;
    let hess = |i: usize, j: usize| -> Result<ScaleR, String> {
        let direct = boxjet.derivative(i, j);
        let centered = mid.derivative(i, j)
            + r * boxjet.derivative(i + 1, j)
            + r * boxjet.derivative(i, j + 1);
        let lo = direct.lo.max(centered.lo);
        let hi = direct.hi.min(centered.hi);
        if lo > hi {
            return Err("moving_tip empty Hessian intersection".to_string());
        }
        Ok(ScaleR::from_raw(lo, hi))
    };
    let xx = hess(2, 0)?;
    let xy = hess(1, 1)?;
    let yy = hess(0, 2)?;
    let b_big = xy.max_abs().to_bigint();
    let neg_xx_hi = -xx.hi.to_bigint();
    let neg_yy_hi = -yy.hi.to_bigint();

    let candidates = [
        BigRational::from_integer(BigInt::from(10)),
        BigRational::from_integer(BigInt::from(5)),
        BigRational::from_integer(BigInt::from(2)),
        BigRational::one(),
        BigRational::new(BigInt::one(), BigInt::from(2)),
        BigRational::new(BigInt::one(), BigInt::from(8)),
    ];
    let mut chosen_mu: Option<BigRational> = None;
    for c in candidates {
        let margin = ScaleR::from_rational(&c)?.hi.to_bigint();
        if neg_xx_hi > margin
            && neg_yy_hi > margin
            && (&neg_xx_hi - &margin) * (&neg_yy_hi - &margin) > &b_big * &b_big
        {
            chosen_mu = Some(c);
            break;
        }
    }
    let mu = chosen_mu.ok_or("moving_tip Hessian not strictly concave")?;
    let g_u = mid.derivative(1, 0);
    let g_v = mid.derivative(0, 1);
    let s_big = scale_bigint();
    let gu_abs = BigRational::new(g_u.max_abs().to_bigint(), s_big.clone());
    let gv_abs = BigRational::new(g_v.max_abs().to_bigint(), s_big);
    let sq = &gu_abs * &gu_abs + &gv_abs * &gv_abs;
    let mut e_tip = mid.v[0].r.hi_rational();
    if let Some(delta) = inflate_tip_energy {
        e_tip += delta;
    }
    let two_mu = BigRational::from_integer(BigInt::from(2)) * &mu;
    let envelope_upper = &e_tip + &sq / two_mu;
    Ok(MovingTipResult {
        mu,
        tip_energy_upper: e_tip,
        avg_grad_sq_upper: sq,
        envelope_upper,
    })
}

// ---------------------------------------------------------------------------
// Stage M4: Degree-8 Tip Exterior Lift (`[112, 112, 112]` PD)
// ---------------------------------------------------------------------------

fn verify_stage_m4_exterior_tip(
    centers: &[[(i128, i128); 6]],
    cubics: &[Vec<(i128, i128)>],
    cubics_den: i128,
    factor_raw_gz: &[u8],
    e_tip: &BigRational,
    l_tip: &BigRational,
) -> Result<(), String> {
    let e_sub = BigRational::new(BigInt::from(46), BigInt::from(10u64).pow(14));
    let eta = BigRational::new(BigInt::from(68), BigInt::from(10u64).pow(8));
    let rho = BigRational::new(BigInt::one(), BigInt::from(1500));

    let gap = e_tip - l_tip;
    if !gap.is_positive() || gap >= e_sub {
        return Err(format!(
            "Stage M4 energy gap E - L = {gap} does not lie in (0, 46/10^14)"
        ));
    }

    let decomp = gunzip_bytes(factor_raw_gz)?;
    let gram = parse_factor_json_direct(&decomp)?;
    let gg = BigInt::from(gram.den) * BigInt::from(gram.den);
    let powerden = BigInt::from(cubics_den) * BigInt::from(cubics_den);

    let cub_t = mons_tuples(3);
    let cub_k: Vec<MonoKey> = cub_t
        .iter()
        .map(|t| mono_from_indices(t).expect("cub"))
        .collect();
    let mut lookup: HashMap<MonoKey, usize> = HashMap::with_capacity(56);
    for (j, &p) in cub_k.iter().enumerate() {
        lookup.insert(p, j);
    }

    let mut basis: [Vec<(MonoKey, usize)>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    let mut keys: [HashMap<(MonoKey, usize), usize>; 3] = [
        HashMap::with_capacity(112),
        HashMap::with_capacity(112),
        HashMap::with_capacity(112),
    ];
    for &a in &cub_k {
        let sa = mono_index_sum(a);
        for k in 0..6 {
            let ch = (sa + 6 - k) % 3;
            let idx = basis[ch].len();
            basis[ch].push((a, k));
            keys[ch].insert((a, k), idx);
        }
    }
    if [basis[0].len(), basis[1].len(), basis[2].len()] != [112, 112, 112] {
        return Err("Stage M4 expected [112, 112, 112] clock blocks".to_string());
    }

    // Lift L L* from degree-3 blocks into degree-4 clock-charge blocks.
    let mut mat_lift: [Vec<Vec<(BigInt, BigInt)>>; 3] = std::array::from_fn(|ch| {
        let n = basis[ch].len();
        (0..n)
            .map(|i| vec![(BigInt::zero(), BigInt::zero()); i + 1])
            .collect()
    });
    for block in &gram.blocks {
        let n = block.monomials.len();
        let flat = &block.factor_flat;
        for k in 0..6 {
            let mut dest = Vec::with_capacity(n);
            for &(a, b) in &block.monomials {
                // In degree-3 factor blocks, len(a) is either 2 (len(b)==1) or 3 (len(b)==0).
                let da = if crate::family_bounds::gram::mono_degree(a) == 2 {
                    let b_idx = (0..6)
                        .find(|&idx| ((b >> (4 * idx)) & 0x0f) == 1)
                        .ok_or("invalid b monomial in factor block")?;
                    (a + MONO_UNIT[k], b_idx)
                } else {
                    (a, k)
                };
                dest.push(da);
            }
            let ch = (mono_index_sum(dest[0].0) + 6 - dest[0].1) % 3;
            let ids: Vec<usize> = dest
                .iter()
                .map(|p| *keys[ch].get(p).expect("dest key"))
                .collect();
            for i in 0..n {
                let row_i_off = i * (i + 1) / 2;
                for j in 0..=i {
                    let row_j_off = j * (j + 1) / 2;
                    let mut ii = ids[i];
                    let mut jj = ids[j];
                    let flip = ii < jj;
                    if flip {
                        std::mem::swap(&mut ii, &mut jj);
                    }
                    let mut re = BigInt::zero();
                    let mut im = BigInt::zero();
                    for t in 0..=j {
                        let (x0, x1) = flat[row_i_off + t];
                        let (y0, y1) = flat[row_j_off + t];
                        let a_re = BigInt::from(x0) * BigInt::from(y0)
                            + BigInt::from(x1) * BigInt::from(y1);
                        let a_im = BigInt::from(x1) * BigInt::from(y0)
                            - BigInt::from(x0) * BigInt::from(y1);
                        re += a_re;
                        im += if flip { -a_im } else { a_im };
                    }
                    mat_lift[ch][ii][jj].0 += re;
                    mat_lift[ch][ii][jj].1 += im;
                }
            }
        }
    }

    // Build 24 signed cap terms on common denominator.
    let mut norms = Vec::with_capacity(24);
    for c in centers {
        let mut s = BigInt::zero();
        for &(a, b) in c {
            s += BigInt::from(a) * BigInt::from(a) + BigInt::from(b) * BigInt::from(b);
        }
        norms.push(s);
    }
    let mut lcm_norms = BigInt::one();
    for n in &norms {
        lcm_norms = lcm_bigint(&lcm_norms, n);
    }
    let rho_den2 = rho.denom() * rho.denom();
    let rho_num2 = rho.numer() * rho.numer();
    let den = &lcm_norms * &rho_den2;
    let cor = &den * &powerden;
    let diag_add = &den - (&den / &rho_den2) * &rho_num2;

    let mut terms: Vec<(Vec<(BigInt, BigInt)>, Vec<(BigInt, BigInt)>)> = Vec::with_capacity(24);
    for ((center, cubic), norm) in centers.iter().zip(cubics.iter()).zip(norms.iter()) {
        let nf = &den / norm;
        let mut record = Vec::with_capacity(36);
        for j in 0..6 {
            let cj_r = BigInt::from(center[j].0);
            let cj_i = -BigInt::from(center[j].1);
            for k in 0..6 {
                let ck_r = BigInt::from(center[k].0);
                let ck_i = BigInt::from(center[k].1);
                let mut a = -(&cj_r * &ck_r - &cj_i * &ck_i) * &nf;
                let b = -(&cj_r * &ck_i + &cj_i * &ck_r) * &nf;
                if j == k {
                    a += &diag_add;
                }
                record.push((a, b));
            }
        }
        let cub_b: Vec<(BigInt, BigInt)> = cubic
            .iter()
            .map(|&(a, b)| (BigInt::from(a), BigInt::from(b)))
            .collect();
        terms.push((cub_b, record));
    }

    let cor_eta_den = &cor * eta.denom();
    let denum = lcm_bigint(&lcm_bigint(&gg, &cor_eta_den), e_sub.denom());
    let arm = &denum / &gg;
    let kfac = eta.numer() * (&denum / &cor_eta_den);
    let delta = e_sub.numer() * (&denum / e_sub.denom());

    // Assemble and certify all 3 [112, 112, 112] blocks in parallel!
    let next_ch = AtomicUsize::new(0);
    let results: [Mutex<Option<Result<ScaleR, String>>>; 3] =
        [Mutex::new(None), Mutex::new(None), Mutex::new(None)];
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(3);

    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let ch = next_ch.fetch_add(1, Ordering::Relaxed);
                if ch >= 3 {
                    break;
                }
                let res = (|| -> Result<ScaleR, String> {
                    let blk = &basis[ch];
                    let lift = &mat_lift[ch];
                    let n = blk.len();
                    let mut arr = vec![vec![ScaleZ::ZERO; n]; n];
                    for (i, &(a, j)) in blk.iter().enumerate() {
                        let ix = *lookup.get(&a).expect("lookup a");
                        for (l, &(b, k)) in blk[..=i].iter().enumerate() {
                            let jx = *lookup.get(&b).expect("lookup b");
                            let mut re_sum = BigInt::zero();
                            let mut im_sum = BigInt::zero();
                            let rec_idx = j * 6 + k;
                            for (cubic, record) in &terms {
                                let u_r = &cubic[ix].0;
                                let u_i = -&cubic[ix].1;
                                let v_r = &cubic[jx].0;
                                let v_i = &cubic[jx].1;
                                let p_r = u_r * v_r - &u_i * v_i;
                                let p_i = u_r * v_i + &u_i * v_r;
                                let (ref r_r, ref r_i) = record[rec_idx];
                                re_sum += &p_r * r_r - &p_i * r_i;
                                im_sum += &p_r * r_i + &p_i * r_r;
                            }
                            let mut re = &lift[i][l].0 * &arm - re_sum * &kfac;
                            if l == i {
                                re -= &delta * BigInt::from(mono_multinom(a));
                            }
                            let im = &lift[i][l].1 * &arm - im_sum * &kfac;
                            let z = ScaleZ::new(
                                ScaleR::from_ratio_bigint(&re, &denum)?,
                                ScaleR::from_ratio_bigint(&im, &denum)?,
                            );
                            arr[i][l] = z;
                            arr[l][i] = z.conj();
                        }
                    }
                    certify_pd(&mut arr)
                })();
                *results[ch].lock().expect("lock") = Some(res);
            });
        }
    });

    for (ch, slot) in results.into_iter().enumerate() {
        let _piv = slot
            .into_inner()
            .expect("unlock")
            .ok_or_else(|| format!("missing Stage M4 block {ch}"))??;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Stage M5: 24-Cap Newton Contraction (`verify_newton_tip.py`)
// ---------------------------------------------------------------------------

struct NewtonProposal {
    pivot: usize,
    precond: [[i128; 10]; 10],
}

fn norm_upper_scale(entries: &[ScaleR]) -> BigRational {
    let mut sum = BigInt::zero();
    for v in entries {
        let a = v.max_abs().to_bigint();
        sum += &a * &a;
    }
    BigRational::new(sum.sqrt() + BigInt::one(), scale_bigint())
}

fn build_householder_tangent(
    raw: &[(i128, i128); 6],
    scale_den: i128,
    pivot: usize,
) -> Result<([ScaleZ; 6], [[ScaleZ; 6]; 10]), String> {
    let mut x = [ScaleZ::ZERO; 6];
    for i in 0..6 {
        x[i] = ScaleZ::new(
            ScaleR::from_ratio_i128(raw[i].0, scale_den)?,
            ScaleR::from_ratio_i128(raw[i].1, scale_den)?,
        );
    }
    let length = norm2_z(&x).sqrt()?;
    let ph = x[pivot].conj().checked_div_real(x[pivot].abs2().sqrt()?)?;
    for v in &mut x {
        *v = (*v * ph).checked_div_real(length)?;
    }
    if !x[pivot].r.lo.is_positive() {
        return Err("Householder pivot real part not strictly positive".to_string());
    }
    let mut s = x;
    s[pivot] = s[pivot] + ScaleZ::ONE;
    let denom = ScaleR::ONE + x[pivot].r;

    let mut tan = [[ScaleZ::ZERO; 6]; 10];
    let mut col = 0usize;
    for j in 0..6 {
        if j == pivot {
            continue;
        }
        for i in 0..6 {
            let delta = if i == j { ScaleZ::ONE } else { ScaleZ::ZERO };
            let v = delta - (s[i] * s[j].conj()).checked_div_real(denom)?;
            tan[col][i] = v;
            tan[col + 5][i] = v * ScaleZ::IMAG;
        }
        col += 1;
    }
    Ok((x, tan))
}

fn verify_stage_m5_newton(
    centers: &[[(i128, i128); 6]],
    proposals: &[NewtonProposal],
    tip_rays: &[[ScaleZ; 6]; 18],
) -> Result<BigRational, String> {
    let rad = BigRational::new(BigInt::one(), BigInt::from(1500));
    let mut r = BigRational::new(BigInt::one(), BigInt::from(1499));
    if &rad * &rad / (BigRational::one() - &rad * &rad) >= &r * &r {
        return Err("Stage M5 initial radius inequality failed".to_string());
    }
    if centers.len() != 24 || proposals.len() != 24 {
        return Err("Stage M5 expected 24 centers and 24 proposals".to_string());
    }

    let c0_lim = BigRational::new(BigInt::from(2), BigInt::from(10_000_000));
    let c1_lim = BigRational::new(BigInt::one(), BigInt::from(1_000_000));
    let c2_lim = BigRational::from_integer(BigInt::from(315));
    let y_lim = BigRational::from_integer(BigInt::from(260));

    let next_cap = AtomicUsize::new(0);
    let results: Vec<Mutex<Option<Result<(), String>>>> =
        (0..24).map(|_| Mutex::new(None)).collect();
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(4);

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| loop {
                let idx = next_cap.fetch_add(1, Ordering::Relaxed);
                if idx >= 24 {
                    break;
                }
                let res = (|| -> Result<(), String> {
                    let (x, tan) =
                        build_householder_tangent(&centers[idx], 1_000_000_000_000, proposals[idx].pivot)?;
                    let three = ScaleR::from_int(3);
                    let four = ScaleR::from_int(4);
                    let eight = ScaleR::from_int(8);
                    let two = ScaleR::from_int(2);

                    let mut n0 = ScaleR::ZERO;
                    let mut g = [ScaleR::ZERO; 10];
                    let mut n2 = [[ScaleR::ZERO; 10]; 10];
                    let mut k_ten = [[[ScaleR::ZERO; 10]; 10]; 10];

                    for f in tip_rays {
                        let a = dot_z(f, &x);
                        let p = a.abs2();
                        let mut d = [ScaleZ::ZERO; 10];
                        let mut r_v = [ScaleR::ZERO; 10];
                        for i in 0..10 {
                            d[i] = dot_z(f, &tan[i]);
                            r_v[i] = (a.conj() * d[i]).r;
                        }
                        let mut b = [[ScaleR::ZERO; 10]; 10];
                        for i in 0..10 {
                            for j in 0..10 {
                                b[i][j] = (d[i].conj() * d[j]).r;
                            }
                        }
                        n0 = n0 + (p * p).checked_div(three)?;
                        for i in 0..10 {
                            g[i] = g[i] + (four * p * r_v[i]).checked_div(three)?;
                            for j in 0..10 {
                                n2[i][j] = n2[i][j]
                                    + (eight * r_v[i] * r_v[j] + four * p * b[i][j])
                                        .checked_div(three)?;
                                for k in 0..=j {
                                    let term = four
                                        * (r_v[i] * b[j][k]
                                            + r_v[j] * b[i][k]
                                            + r_v[k] * b[i][j]);
                                    k_ten[i][j][k] = k_ten[i][j][k] + term.checked_div(three)?;
                                }
                            }
                        }
                    }

                    for i in 0..10 {
                        n2[i][i] = n2[i][i] - four * n0;
                        for j in 0..10 {
                            for k in 0..=j {
                                let mut v = k_ten[i][j][k];
                                if j == k {
                                    v = v + g[i];
                                }
                                if i == j {
                                    v = v - two * g[k];
                                }
                                if i == k {
                                    v = v - two * g[j];
                                }
                                k_ten[i][j][k] = v;
                                k_ten[i][k][j] = v;
                            }
                        }
                    }

                    let mut y_mat = [[ScaleR::ZERO; 10]; 10];
                    let mut y_flat = Vec::with_capacity(100);
                    for i in 0..10 {
                        for j in 0..10 {
                            let val = ScaleR::from_ratio_i128(
                                proposals[idx].precond[i][j],
                                10_000_000_000,
                            )?;
                            y_mat[i][j] = val;
                            y_flat.push(val);
                        }
                    }
                    let apply = |v: &[ScaleR; 10]| -> [ScaleR; 10] {
                        let mut out = [ScaleR::ZERO; 10];
                        for i in 0..10 {
                            let mut acc = ScaleR::ZERO;
                            for j in 0..10 {
                                acc = acc + y_mat[i][j] * v[j];
                            }
                            out[i] = acc;
                        }
                        out
                    };

                    let c0 = norm_upper_scale(&apply(&g));
                    let mut c1_vec = Vec::with_capacity(100);
                    for j in 0..10 {
                        let mut col = [ScaleR::ZERO; 10];
                        for k in 0..10 {
                            col[k] = n2[k][j];
                        }
                        let applied = apply(&col);
                        for i in 0..10 {
                            let diff = applied[i] - if i == j { ScaleR::ONE } else { ScaleR::ZERO };
                            c1_vec.push(diff);
                        }
                    }
                    let c1 = norm_upper_scale(&c1_vec);
                    let mut c2_vec = Vec::with_capacity(1000);
                    for j in 0..10 {
                        for k in 0..10 {
                            let mut col = [ScaleR::ZERO; 10];
                            for i in 0..10 {
                                col[i] = k_ten[i][j][k];
                            }
                            c2_vec.extend_from_slice(&apply(&col));
                        }
                    }
                    let c2 = norm_upper_scale(&c2_vec);
                    let ynorm = norm_upper_scale(&y_flat);

                    if c0 >= c0_lim || c1 >= c1_lim || c2 >= c2_lim || ynorm >= y_lim {
                        return Err(format!(
                            "Stage M5 Newton norm bound failed on cap {idx}: C0={c0}, C1={c1}, C2={c2}, Y={ynorm}"
                        ));
                    }
                    Ok(())
                })();
                *results[idx].lock().expect("lock") = Some(res);
            });
        }
    });

    for (idx, slot) in results.into_iter().enumerate() {
        slot.into_inner()
            .expect("unlock")
            .ok_or_else(|| format!("missing M5 result {idx}"))??;
    }

    let shrink = |z: &BigRational| -> BigRational {
        let z2 = z * z;
        let z3 = &z2 * z;
        let z4 = &z3 * z;
        let z5 = &z4 * z;
        &c0_lim
            + &c1_lim * z
            + &c2_lim * &z2
            + &y_lim
                * (BigRational::from_integer(BigInt::from(40)) * z3
                    + BigRational::from_integer(BigInt::from(28)) * z4
                    + BigRational::from_integer(BigInt::from(8)) * z5)
    };
    let deriv = |z: &BigRational| -> BigRational {
        let z2 = z * z;
        let z3 = &z2 * z;
        let z4 = &z3 * z;
        &c1_lim
            + BigRational::from_integer(BigInt::from(2)) * &c2_lim * z
            + &y_lim
                * (BigRational::from_integer(BigInt::from(120)) * z2
                    + BigRational::from_integer(BigInt::from(112)) * z3
                    + BigRational::from_integer(BigInt::from(40)) * z4)
    };
    if deriv(&r) >= BigRational::new(BigInt::one(), BigInt::from(2)) || shrink(&r) >= r {
        return Err("Stage M5 Newton contraction check failed".to_string());
    }
    let grid13 = BigInt::from(10u64).pow(13);
    for _ in 0..5 {
        let v = shrink(&r);
        let num = div_ceil_bigint(&(v.numer() * &grid13), v.denom());
        r = BigRational::new(num, grid13.clone());
    }
    if r >= BigRational::new(BigInt::from(21), BigInt::from(100_000_000)) {
        return Err(format!("Stage M5 final radius {r} >= 21/10^8"));
    }
    Ok(r)
}

// ---------------------------------------------------------------------------
// Stage M6: 24-Cap Moving Hessian Audit (`hessian-audit/moving_caps.py`)
// ---------------------------------------------------------------------------

fn moving_caps_roots(ur: ScaleR, vr: ScaleR) -> Result<([Jet3; 3], [Jet3; 3]), String> {
    let one = Jet3::constant(ScaleZ::ONE, 0);
    let u = Jet3::constant(ScaleZ::from_re(ur), 0) + Jet3::constant(ScaleZ::ONE, 1);
    let v = Jet3::constant(ScaleZ::from_re(vr), 0) + Jet3::constant(ScaleZ::ONE, 2);
    let mob = |t: Jet3| -> Result<Jet3, String> {
        let t2 = t * t;
        let num = one - t2 + t.scale(ScaleZ::from_int(0, 2));
        Ok(num * (one + t2).pw(-1)?)
    };
    let z = mob(u)?;
    let w = mob(v)?.scale(ScaleZ::IMAG);
    let zc = z.conj();
    let wc = w.conj();
    let n_jet = (-(zc * zc + wc * wc)).div_real(ScaleR::from_int(2))?;
    let rec = (zc * w).im().pw(-1)?;
    let x_jet = (n_jet.conj() * w).im() * rec;
    let y_jet = (zc * n_jet).im() * rec;
    let tri = |q: Jet3, g: Jet3| -> Result<[Jet3; 3], String> {
        let s = (one - g * g).pw(1)?.scale(ScaleZ::IMAG);
        Ok([q.conj() * q.conj(), q * (g + s), q * (g - s)])
    };
    Ok((tri(z, x_jet)?, tri(w, y_jet)?))
}

/// Returns 18 rays, each with 6 derivative 6-vectors `[b, bu, bv, buu, buv, bvv]` in clock basis.
fn moving_caps_frames(
    width: &BigRational,
    sp: i32,
    sm: i32,
) -> Result<[[[ScaleZ; 6]; 6]; 18], String> {
    let (uc, vc) = tip_rational_uv()?;
    let rad = ScaleR::from_rational_pair(&(-width), width)?;
    let (pp, mm) = moving_caps_roots(uc + rad, vc + rad)?;
    let one = Jet3::constant(ScaleZ::ONE, 0);
    let mat_a = [one, pp[usize::from(sp < 0)].conj(), pp[2]];
    let mat_c = [one, mm[usize::from(sm < 0)].conj(), mm[2]];
    let rt = omega_roots()?;

    let mut phase = [Jet3::ZERO; 3];
    for k in 0..3 {
        let mut ak = Jet3::ZERO;
        let mut ck = Jet3::ZERO;
        for j in 0..3 {
            let w_kj = rt[(k * j) % 3];
            ak = ak + mat_a[j].scale(w_kj);
            ck = ck + mat_c[j].scale(w_kj);
        }
        let g = ak * ck;
        phase[k] = g.conj().scale(ScaleZ::IMAG) * (g * g.conj()).re().pw(-2)?;
    }

    let r6 = ScaleR::from_int(6).sqrt()?;
    let mut rows = [[Jet3::ZERO; 6]; 18];
    for i in 0..6 {
        rows[i][i] = one;
    }
    for j in 0..6 {
        let b = j / 3;
        let sgn = ScaleZ::from_int(1 - 2 * (b as i128), 0);
        for i in 0..3 {
            let idx1 = (j + 3 - i) % 3;
            let idx2 = (i + 6 - j) % 3;
            let top = if b == 0 { mat_a[idx1] } else { mat_c[idx1] };
            let bot = if b == 0 { mat_c[idx2] } else { mat_a[idx2] };
            rows[6 + j][i] = top.div_real(r6)?;
            rows[6 + j][3 + i] = bot.conj().scale(sgn).div_real(r6)?;
        }
    }
    for j in 0..6 {
        let b = j / 3;
        let sgn = ScaleZ::from_int(1 - 2 * (b as i128), 0);
        for k in 0..3 {
            let w_kj = rt[(k * j) % 3];
            rows[12 + j][k] = Jet3::constant(w_kj, 0).div_real(r6)?;
            rows[12 + j][3 + k] = phase[j % 3].scale(w_kj * sgn).div_real(r6)?;
        }
    }

    let deriv_specs = [(0usize, 1i128), (1, 1), (2, 1), (3, 2), (4, 1), (5, 2)];
    let mut out = [[[ScaleZ::ZERO; 6]; 6]; 18];
    for (d_idx, &(pow_idx, fac)) in deriv_specs.iter().enumerate() {
        let fac_z = ScaleZ::from_int(fac, 0);
        let mut slice = [[ScaleZ::ZERO; 6]; 18];
        for r in 0..18 {
            for c in 0..6 {
                slice[r][c] = rows[r][c].v[pow_idx] * fac_z;
            }
        }
        let clk = clock_transform(&slice)?;
        for r in 0..18 {
            out[r][d_idx] = clk[r];
        }
    }
    Ok(out)
}

fn norm_z_nonneg(x: &[ScaleZ; 6]) -> Result<ScaleR, String> {
    let v = norm2_z(x);
    let lo = if v.lo.is_negative() { I256::ZERO } else { v.lo };
    ScaleR::from_raw(lo, v.hi).sqrt()
}

fn normenlarge(z: ScaleZ, r: ScaleR) -> ScaleZ {
    let p = ScaleR::from_raw(r.hi.neg_val(), r.hi);
    ScaleZ::new(z.r + p, z.i + p)
}

fn verify_moving_caps_germ(tip_rays: &[[ScaleZ; 6]; 18]) -> Result<(), String> {
    let (uc, vc) = tip_rational_uv()?;
    let (pp, mm) = moving_caps_roots(uc, vc)?;
    let lim_1e9 = I256::from_i128(1_000_000_000);
    let nearzero = |z: ScaleZ| -> bool {
        z.r.contains_zero()
            && z.i.contains_zero()
            && z.r.hi.sub_val(z.r.lo) < lim_1e9
            && z.i.hi.sub_val(z.i.lo) < lim_1e9
    };

    let mut chords = [ScaleZ::ZERO; 2];
    for (idx, t) in [pp, mm].iter().enumerate() {
        let a = t[0].v[0];
        let c = t[2].v[0];
        if !nearzero(t[1].v[0] - a) || !nearzero(c - (a * a).conj()) {
            return Err("moving_caps germ double-root coincidence failed".to_string());
        }
        if (c - a).abs2().lo <= ScaleR::ONE.lo {
            return Err("moving_caps germ chord separation <= 1".to_string());
        }
        chords[idx] = a - c;
    }
    let det = (chords[0].conj() * chords[1]).i;
    if det.lo <= ScaleR::from_int(3).lo {
        return Err("moving_caps germ transverse chord determinant <= 3".to_string());
    }

    let zero_w = BigRational::zero();
    let nominal = moving_caps_frames(&zero_w, 1, 1)?;
    for sp in [1, -1] {
        for sm in [1, -1] {
            let frame = moving_caps_frames(&zero_w, sp, sm)?;
            for r in 0..18 {
                for c in 0..6 {
                    if !nearzero(frame[r][0][c] - tip_rays[r][c]) {
                        return Err("moving_caps germ frame value mismatch".to_string());
                    }
                    if !nearzero(
                        frame[r][1][c] - ScaleZ::from_int(sp as i128, 0) * nominal[r][1][c],
                    ) {
                        return Err("moving_caps germ du sign flip mismatch".to_string());
                    }
                    if !nearzero(
                        frame[r][2][c] - ScaleZ::from_int(sm as i128, 0) * nominal[r][2][c],
                    ) {
                        return Err("moving_caps germ dv sign flip mismatch".to_string());
                    }
                }
            }
        }
    }
    Ok(())
}

fn envelope_hess_branch(
    rows: &[[[ScaleZ; 6]; 6]; 18],
    x: &[ScaleZ; 6],
    y: &[ScaleZ; 6],
    z: &[ScaleZ; 6],
    rad: ScaleR,
    delta: ScaleR,
) -> Result<[ScaleR; 3], String> {
    let rad_z = ScaleZ::from_re(rad);
    let mut s_vec = [ScaleZ::ZERO; 6];
    let mut state = [ScaleZ::ZERO; 6];
    for i in 0..6 {
        s_vec[i] = y[i] * rad_z + z[i] * rad_z;
        state[i] = x[i] + s_vec[i];
    }
    let two = ScaleR::from_int(2);
    let three = ScaleR::from_int(3);
    let six = ScaleR::from_int(6);
    let n = ScaleR::ONE
        + two * normenlarge(dot_z(x, &s_vec), delta * norm_z_nonneg(&s_vec)?).r
        + norm2_z(&s_vec);
    let n1 = [
        two * normenlarge(dot_z(&state, y), delta * norm_z_nonneg(y)?).r,
        two * normenlarge(dot_z(&state, z), delta * norm_z_nonneg(z)?).r,
    ];
    let n2 = [
        [two * dot_z(y, y).r, two * dot_z(y, z).r],
        [two * dot_z(z, y).r, two * dot_z(z, z).r],
    ];

    let mut a_sum = ScaleR::ZERO;
    let mut au_sum = ScaleR::ZERO;
    let mut av_sum = ScaleR::ZERO;
    let mut auu_sum = ScaleR::ZERO;
    let mut auv_sum = ScaleR::ZERO;
    let mut avv_sum = ScaleR::ZERO;
    let two_z = ScaleZ::from_int(2, 0);

    for row in rows {
        let [b, bu, bv, buu, buv, bvv] = row;
        let at = |f: &[ScaleZ; 6]| -> Result<ScaleZ, String> {
            Ok(normenlarge(dot_z(f, &state), delta * norm_z_nonneg(f)?))
        };
        let v = at(b)?;
        let vu = at(bu)? + dot_z(b, y);
        let vv = at(bv)? + dot_z(b, z);
        let vvuu = at(buu)? + dot_z(bu, y) * two_z;
        let vvuv = at(buv)? + dot_z(bu, z) + dot_z(bv, y);
        let vvvv = at(bvv)? + dot_z(bv, z) * two_z;

        let p = v.abs2();
        let pa = [two * (v.conj() * vu).r, two * (v.conj() * vv).r];
        let der = [vu, vv];
        let sec = [[vvuu, vvuv], [vvuv, vvvv]];

        a_sum = a_sum + p * p;
        au_sum = au_sum + two * p * pa[0];
        av_sum = av_sum + two * p * pa[1];
        for (slot, (i, j)) in [
            (&mut auu_sum, (0usize, 0usize)),
            (&mut auv_sum, (0, 1)),
            (&mut avv_sum, (1, 1)),
        ] {
            let term =
                two * (pa[i] * pa[j] + two * p * (der[i].conj() * der[j] + v.conj() * sec[i][j]).r);
            *slot = *slot + term;
        }
    }

    let aa = [au_sum, av_sum];
    let n_sq = n * n;
    let denom = three * n_sq;
    let mut out = [ScaleR::ZERO; 3];
    for (idx, ((i, j), entry)) in [((0, 0), auu_sum), ((0, 1), auv_sum), ((1, 1), avv_sum)]
        .iter()
        .enumerate()
    {
        let t1 = (two * (aa[*i] * n1[*j] + aa[*j] * n1[*i] + a_sum * n2[*i][*j])).checked_div(n)?;
        let t2 = (six * a_sum * n1[*i] * n1[*j]).checked_div(n_sq)?;
        out[idx] = (*entry - t1 + t2).checked_div(denom)?;
    }
    Ok(out)
}

fn verify_stage_m6_moving_hessian(
    centers: &[[(i128, i128); 6]],
    slopes_den: i128,
    slopes: &[[[(i128, i128); 6]; 2]],
    tip_rays: &[[ScaleZ; 6]; 18],
    width: &BigRational,
    projector_radius: &BigRational,
) -> Result<BigRational, String> {
    verify_moving_caps_germ(tip_rays)?;
    if centers.len() != 24 || slopes.len() != 24 {
        return Err("Stage M6 expected 24 centers and 24 slopes".to_string());
    }
    let rho = ScaleR::from_rational(projector_radius)?;
    let delta = rho
        * (ScaleR::from_int(2).checked_div(ScaleR::ONE + (ScaleR::ONE - rho * rho).sqrt()?)?)
            .sqrt()?;
    let rad = ScaleR::from_rational_pair(&(-width), width)?;

    // Precompute the 4 sign-branch frames once!
    let branches = [(1i32, 1i32), (1, -1), (-1, 1), (-1, -1)];
    let mut branch_frames = Vec::with_capacity(4);
    for &(sp, sm) in &branches {
        branch_frames.push(moving_caps_frames(width, sp, sm)?);
    }

    // Unit-normalize centers once
    let mut unit_centers = Vec::with_capacity(24);
    for c in centers {
        let mut x = [ScaleZ::ZERO; 6];
        for i in 0..6 {
            x[i] = ScaleZ::new(
                ScaleR::from_ratio_i128(c[i].0, 1_000_000_000_000)?,
                ScaleR::from_ratio_i128(c[i].1, 1_000_000_000_000)?,
            );
        }
        let t = norm_z_nonneg(&x)?;
        for v in &mut x {
            *v = v.checked_div_real(t)?;
        }
        unit_centers.push(x);
    }

    let next_ray = AtomicUsize::new(0);
    let bounds_out: Vec<Mutex<Option<Result<I256, String>>>> =
        (0..24).map(|_| Mutex::new(None)).collect();
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(4);

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| loop {
                let idx = next_ray.fetch_add(1, Ordering::Relaxed);
                if idx >= 24 {
                    break;
                }
                let res = (|| -> Result<I256, String> {
                    let x = &unit_centers[idx];
                    let mut y = [ScaleZ::ZERO; 6];
                    let mut z = [ScaleZ::ZERO; 6];
                    for i in 0..6 {
                        y[i] = ScaleZ::new(
                            ScaleR::from_ratio_i128(slopes[idx][0][i].0, slopes_den)?,
                            ScaleR::from_ratio_i128(slopes[idx][0][i].1, slopes_den)?,
                        );
                        z[i] = ScaleZ::new(
                            ScaleR::from_ratio_i128(slopes[idx][1][i].0, slopes_den)?,
                            ScaleR::from_ratio_i128(slopes[idx][1][i].1, slopes_den)?,
                        );
                    }
                    let mut sum_h = [ScaleR::ZERO; 3];
                    for (b_idx, &(a, b)) in branches.iter().enumerate() {
                        let sa = ScaleZ::from_int(a as i128, 0);
                        let sb = ScaleZ::from_int(b as i128, 0);
                        let mut ys = [ScaleZ::ZERO; 6];
                        let mut zs = [ScaleZ::ZERO; 6];
                        for i in 0..6 {
                            ys[i] = sa * y[i];
                            zs[i] = sb * z[i];
                        }
                        let h =
                            envelope_hess_branch(&branch_frames[b_idx], x, &ys, &zs, rad, delta)?;
                        for k in 0..3 {
                            sum_h[k] = sum_h[k] + h[k];
                        }
                    }
                    let four = ScaleR::from_int(4);
                    let xx = sum_h[0].checked_div(four)?;
                    let xy = sum_h[1].checked_div(four)?;
                    let yy = sum_h[2].checked_div(four)?;
                    let neg_xx_hi = xx.hi.neg_val();
                    let neg_yy_hi = yy.hi.neg_val();
                    let abs_xy = xy.lo.neg_val().max(xy.hi);
                    let bound = neg_xx_hi.min(neg_yy_hi).sub_val(abs_xy);
                    if !bound.is_positive() {
                        return Err(format!("Stage M6 nonpositive curvature on ray {idx}"));
                    }
                    Ok(bound)
                })();
                *bounds_out[idx].lock().expect("lock") = Some(res);
            });
        }
    });

    let mut min_bound: Option<I256> = None;
    for (idx, slot) in bounds_out.into_iter().enumerate() {
        let b = slot
            .into_inner()
            .expect("unlock")
            .ok_or_else(|| format!("missing M6 ray {idx}"))??;
        min_bound = Some(match min_bound {
            None => b,
            Some(prev) => prev.min(b),
        });
    }
    let min_mu = BigRational::new(min_bound.unwrap().to_bigint(), scale_bigint());
    if min_mu <= BigRational::new(BigInt::from(122), BigInt::from(100)) {
        return Err(format!("Stage M6 min curvature {min_mu} <= 122/100"));
    }
    Ok(min_mu)
}

// ---------------------------------------------------------------------------
// Stage M7: Exact Q(s, r, i) 24-Ray Unitary Orbit & 37-Digit Tip Height
// ---------------------------------------------------------------------------

/// Exact element of `Q(s, r, i)` where `s^2 = 3`, `r^2 = -9 + 6s`, `i^2 = -1`.
/// Basis order: bit 0 = `s`, bit 1 = `r`, bit 2 = `i`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Field8([BigRational; 8]);

impl Field8 {
    fn zero() -> Self {
        Self(std::array::from_fn(|_| BigRational::zero()))
    }

    fn unit(k: usize) -> Self {
        let mut arr = std::array::from_fn(|_| BigRational::zero());
        arr[k] = BigRational::one();
        Self(arr)
    }

    fn is_zero(&self) -> bool {
        self.0.iter().all(|v| v.is_zero())
    }

    fn add(&self, o: &Self) -> Self {
        Self(std::array::from_fn(|i| &self.0[i] + &o.0[i]))
    }

    fn scale(&self, c: &BigRational) -> Self {
        Self(std::array::from_fn(|i| &self.0[i] * c))
    }

    fn conj(&self) -> Self {
        Self(std::array::from_fn(|i| {
            if i >= 4 {
                -&self.0[i]
            } else {
                self.0[i].clone()
            }
        }))
    }

    fn mul(&self, o: &Self) -> Self {
        // Reduce s^a r^b i^c with a, b, c in {0, 1, 2}.
        let mut out = Self::zero();
        for j in 0..8 {
            if self.0[j].is_zero() {
                continue;
            }
            for k in 0..8 {
                if o.0[k].is_zero() {
                    continue;
                }
                let prod = &self.0[j] * &o.0[k];
                let a = (j & 1) + (k & 1);
                let b = ((j >> 1) & 1) + ((k >> 1) & 1);
                let c = ((j >> 2) & 1) + ((k >> 2) & 1);
                let sign_i = if c >= 2 { -1i64 } else { 1i64 };
                let c_red = c & 1;
                let mult_s = if a >= 2 { 3i64 } else { 1i64 };
                let a_red = a & 1;
                if b < 2 {
                    let t = a_red + 2 * b + 4 * c_red;
                    let coeff = BigRational::from_integer(BigInt::from(sign_i * mult_s));
                    out.0[t] = &out.0[t] + coeff * &prod;
                } else {
                    // r^2 = -9 + 6 s
                    let t0 = a_red + 4 * c_red;
                    let c0 = BigRational::from_integer(BigInt::from(sign_i * mult_s * (-9)));
                    out.0[t0] = &out.0[t0] + c0 * &prod;
                    if a_red == 0 {
                        let t1 = 1 + 4 * c_red;
                        let c1 = BigRational::from_integer(BigInt::from(sign_i * mult_s * 6));
                        out.0[t1] = &out.0[t1] + c1 * &prod;
                    } else {
                        // s * s = 3
                        let t1 = 4 * c_red;
                        let c1 = BigRational::from_integer(BigInt::from(sign_i * mult_s * 18));
                        out.0[t1] = &out.0[t1] + c1 * &prod;
                    }
                }
            }
        }
        out
    }
}

fn field8_dot(row: &[Field8; 6], col: &[Field8; 6]) -> Field8 {
    let mut acc = Field8::zero();
    for i in 0..6 {
        acc = acc.add(&row[i].conj().mul(&col[i]));
    }
    acc
}

fn field8_rigorous_real_sign(x: &Field8) -> Result<i64, String> {
    if (4..8).any(|k| !x.0[k].is_zero()) {
        return Err("field8_rigorous_real_sign called on non-real element".to_string());
    }
    let ss = ScaleR::from_int(3).sqrt()?;
    let rr = (ScaleR::from_int(-9) + ScaleR::from_int(6) * ss).sqrt()?;
    let basis_r = [ScaleR::ONE, ss, rr, ss * rr];
    let mut z = ScaleR::ZERO;
    for (e, c) in basis_r.iter().zip(x.0[..4].iter()) {
        z = z + ScaleR::from_rational(c)? * *e;
    }
    if z.lo.is_positive() {
        Ok(1)
    } else if z.hi.is_negative() {
        Ok(-1)
    } else {
        Err("field8_rigorous_real_sign interval straddles zero".to_string())
    }
}

fn field8_tip_bases() -> Result<Vec<[Field8; 6]>, String> {
    let one = Field8::unit(0);
    let s = Field8::unit(1);
    let r = Field8::unit(2);
    let ii = Field8::unit(4);
    let half = BigRational::new(BigInt::one(), BigInt::from(2));
    let neg_one = BigRational::from_integer(BigInt::from(-1));
    let three = BigRational::from_integer(BigInt::from(3));
    let inv_18 = BigRational::new(BigInt::one(), BigInt::from(18));

    let alpha = r.mul(&s.add(&ii)).scale(&half);
    let repeated = |t: &Field8| -> Field8 {
        let tc = t.conj();
        one.scale(&three)
            .add(&s)
            .mul(&t.scale(&three).add(&tc.mul(&tc).scale(&neg_one)))
            .scale(&inv_18)
    };
    let p = repeated(&alpha);
    let q = repeated(&alpha.scale(&neg_one));
    if p.mul(&p.conj()) != one || q.mul(&q.conj()) != one {
        return Err("Field8 repeated roots are not unimodular".to_string());
    }
    let a = [one.clone(), p.conj(), p.mul(&p).conj()];
    let c = [one.clone(), q.conj(), q.mul(&q).conj()];
    let omega = one.scale(&neg_one).add(&s.mul(&ii)).scale(&half);
    let ph = [one.clone(), omega.clone(), omega.conj()];

    let mut modes = Vec::with_capacity(3);
    for k in 0..3 {
        let mut prod_sc = one.clone();
        for t in [&p, &q] {
            let v = t.conj().mul(&ph[k]);
            let sc = one.add(&v.add(&v.conj()));
            prod_sc = prod_sc.mul(&sc);
        }
        let sgn = BigRational::from_integer(BigInt::from(field8_rigorous_real_sign(&prod_sc)?));
        modes.push(ii.mul(&p.mul(&q)).mul(&ph[k]).scale(&sgn));
    }

    let mut b_rays: Vec<[Field8; 6]> = Vec::with_capacity(18);
    for j in 0..6 {
        let mut col = std::array::from_fn(|_| Field8::zero());
        col[j] = one.clone();
        b_rays.push(col);
    }
    for j in 0..6 {
        let v = j % 3;
        let mut col = std::array::from_fn(|_| Field8::zero());
        for i in 0..6 {
            col[i] = if i < 3 {
                let idx = (v + 3 - i) % 3;
                if j < 3 {
                    a[idx].clone()
                } else {
                    c[idx].clone()
                }
            } else {
                let idx = (i + 3 - v) % 3;
                if j < 3 {
                    c[idx].conj()
                } else {
                    a[idx].conj().scale(&neg_one)
                }
            };
        }
        b_rays.push(col);
    }
    for j in 0..6 {
        let sgn = if j < 3 {
            BigRational::one()
        } else {
            neg_one.clone()
        };
        let mut col = std::array::from_fn(|_| Field8::zero());
        for i in 0..6 {
            let fac = if i < 3 {
                one.clone()
            } else {
                modes[j % 3].scale(&sgn)
            };
            col[i] = ph[(i * j) % 3].mul(&fac);
        }
        b_rays.push(col);
    }
    Ok(b_rays)
}

#[derive(Clone, Debug)]
struct SymmetryAction {
    anti: bool,
    target_basis: usize,
    target_ray: usize,
    perm: [usize; 6],
    rays: Vec<usize>,
    bases: [usize; 18],
}

fn verify_field8_symmetry(g: &SymmetryAction, b_rays: &[[Field8; 6]]) -> Result<(), String> {
    let base_off = g.target_basis * 6;
    let b_tar = &b_rays[base_off..base_off + 6];
    let mut phase: [Field8; 6] = std::array::from_fn(|_| Field8::zero());
    for k in 0..6 {
        phase[k] = field8_dot(&b_tar[k], &b_rays[g.target_ray]).mul(&b_rays[6][g.perm[k]].conj());
    }
    let norm0 = phase[0].mul(&phase[0].conj());
    if norm0.is_zero() {
        return Err("symmetry_exact phase norm is zero".to_string());
    }
    for k in 1..6 {
        if phase[k].mul(&phase[k].conj()) != norm0 {
            return Err("symmetry_exact phases do not have uniform norm".to_string());
        }
    }
    for (ray_idx, &dest_idx) in g.bases.iter().enumerate() {
        let ray = &b_rays[ray_idx];
        let mut y: [Field8; 6] = std::array::from_fn(|_| Field8::zero());
        for k in 0..6 {
            y[k] = phase[k].mul(&ray[g.perm[k]]);
        }
        let mut x: [Field8; 6] = std::array::from_fn(|_| Field8::zero());
        for t in 0..6 {
            let mut acc = Field8::zero();
            for m in 0..6 {
                acc = acc.add(&b_tar[m][t].mul(&y[m]));
            }
            x[t] = acc;
        }
        let expected = &b_rays[dest_idx];
        let pivot = (0..6)
            .find(|&i| !expected[i].is_zero())
            .ok_or("zero expected basis ray")?;
        if x[pivot].is_zero() {
            return Err(format!(
                "symmetry_exact image vanished at pivot for ray {ray_idx} -> {dest_idx}"
            ));
        }
        for t in 0..6 {
            if x[t].mul(&expected[pivot]) != x[pivot].mul(&expected[t]) {
                return Err(format!(
                    "symmetry_exact projective equality failed for ray {ray_idx} -> {dest_idx}"
                ));
            }
        }
    }
    Ok(())
}

fn orbit_from(start: usize, perms: &[Vec<usize>]) -> BTreeSet<usize> {
    let mut reached = BTreeSet::new();
    reached.insert(start);
    loop {
        let before = reached.len();
        let current: Vec<usize> = reached.iter().copied().collect();
        for p in perms {
            for &i in &current {
                reached.insert(p[i]);
            }
        }
        if reached.len() == before {
            return reached;
        }
    }
}

fn verify_stage_m7_symmetry_and_height(
    centers: &[[(i128, i128); 6]],
    scale_den: i128,
    proposals_sym: &[SymmetryAction],
    newton_prop0: &NewtonProposal,
    tip_rays: &[[ScaleZ; 6]; 18],
    newton_rad: &BigRational,
    corrupt_symmetry_perm: bool,
) -> Result<(usize, usize, BigRational, BigRational, [String; 2]), String> {
    let b_exact = field8_tip_bases()?;
    let n_rays = centers.len();
    if n_rays != 24 {
        return Err(format!("Stage M7 expected 24 rays, got {n_rays}"));
    }

    let mut vec_z = Vec::with_capacity(n_rays);
    for c in centers {
        let mut row = [ScaleZ::ZERO; 6];
        for i in 0..6 {
            row[i] = ScaleZ::new(
                ScaleR::from_ratio_i128(c[i].0, scale_den)?,
                ScaleR::from_ratio_i128(c[i].1, scale_den)?,
            );
        }
        vec_z.push(row);
    }

    let s_big = scale_bigint();
    let tol_1e12 = BigRational::new(BigInt::one(), BigInt::from(1_000_000_000_000u64));
    let mut selected_perms: Vec<Vec<usize>> = Vec::new();
    let mut gen_count = 0usize;

    while orbit_from(0, &selected_perms).len() < n_rays {
        let cur_size = orbit_from(0, &selected_perms).len();
        let mut best: Option<(&SymmetryAction, usize)> = None;
        for act in proposals_sym {
            if act.anti {
                continue;
            }
            let mut trial = selected_perms.clone();
            trial.push(act.rays.clone());
            let sz = orbit_from(0, &trial).len();
            if best.map_or(true, |(_, bs)| sz > bs) {
                best = Some((act, sz));
            }
        }
        let (g_orig, new_sz) = best.ok_or("no unitary symmetry actions available")?;
        if new_sz <= cur_size {
            return Err("unitary symmetry generators failed to expand orbit".to_string());
        }
        let mut g = g_orig.clone();
        if corrupt_symmetry_perm && gen_count == 0 {
            g.bases.swap(6, 7);
        }
        verify_field8_symmetry(&g, &b_exact)?;

        // Check cap_images squared projector distance < 10^-12
        let target_off = g.target_basis * 6;
        let source = &tip_rays[0..6];
        let target = &tip_rays[target_off..target_off + 6];
        let mut phase = [ScaleZ::ZERO; 6];
        for k in 0..6 {
            phase[k] = dot_z(&target[k], &tip_rays[g.target_ray])
                * dot_z(&source[g.perm[k]], &tip_rays[6]).conj();
        }
        let mut minover = ScaleR::ONE.lo;
        for (x, &dest_idx) in vec_z.iter().zip(g.rays.iter()) {
            let mut coords = [ScaleZ::ZERO; 6];
            for k in 0..6 {
                coords[k] = phase[k] * dot_z(&source[g.perm[k]], x);
            }
            let mut y = [ScaleZ::ZERO; 6];
            for t in 0..6 {
                let mut acc = ScaleZ::ZERO;
                for m in 0..6 {
                    acc = acc + target[m][t] * coords[m];
                }
                y[t] = acc;
            }
            let desired = &vec_z[dest_idx];
            let ov = dot_z(&y, desired)
                .abs2()
                .checked_div(dot_z(&y, &y).r * dot_z(desired, desired).r)?;
            if ov.lo < minover {
                minover = ov.lo;
            }
        }
        let bound = BigRational::new(&s_big - minover.to_bigint(), s_big.clone());
        if bound >= tol_1e12 {
            return Err(format!(
                "symmetry_exact cap_images distance {bound} >= 10^-12"
            ));
        }

        selected_perms.push(g.rays);
        gen_count += 1;
    }

    for p in &selected_perms {
        let mut s = p.clone();
        s.sort_unstable();
        if s != (0..n_rays).collect::<Vec<_>>() {
            return Err("symmetry generator ray action is not a bijection".to_string());
        }
    }
    let mut diameter = 0usize;
    for start in 0..n_rays {
        let mut reached = BTreeSet::new();
        reached.insert(start);
        let mut dist = 0usize;
        while reached.len() < n_rays && dist < n_rays {
            let cur: Vec<usize> = reached.iter().copied().collect();
            for p in &selected_perms {
                for &i in &cur {
                    reached.insert(p[i]);
                }
            }
            dist += 1;
        }
        if reached.len() != n_rays {
            return Err("unitary symmetry orbit disconnected".to_string());
        }
        diameter = diameter.max(dist);
    }

    let large = BigRational::new(BigInt::one(), BigInt::from(1500));
    let step_err = BigRational::new(
        BigInt::from(diameter.max(1) as u64),
        BigInt::from(1_000_000),
    );
    if newton_rad + step_err >= large {
        return Err("symmetry_exact transport error exceeds exterior cap radius".to_string());
    }

    // clock_coverage: pairwise separation > 1/100 and clock translates < 10^-12
    let dsq = |x: &[ScaleZ; 6], y: &[ScaleZ; 6]| -> Result<ScaleR, String> {
        Ok(ScaleR::ONE
            - dot_z(x, y)
                .abs2()
                .checked_div(dot_z(x, x).r * dot_z(y, y).r)?)
    };
    let s_div_100 = I256::from_bigint(&(&s_big / BigInt::from(100u32)))?;
    for i in 0..n_rays {
        for j in (i + 1)..n_rays {
            if dsq(&vec_z[i], &vec_z[j])?.lo <= s_div_100 {
                return Err("clock_coverage pairwise separation <= 1/100".to_string());
            }
        }
    }
    let phases = omega_roots()?;
    let mut maxdist = I256::ZERO;
    for k in [1usize, 2] {
        for x in &vec_z {
            let mut y = [ScaleZ::ZERO; 6];
            for j in 0..6 {
                y[j] = x[j] * phases[(k * j) % 3];
            }
            let mut best_d = ScaleR::ONE.hi;
            for v in &vec_z {
                let d_hi = dsq(&y, v)?.hi;
                if d_hi < best_d {
                    best_d = d_hi;
                }
            }
            if best_d > maxdist {
                maxdist = best_d;
            }
        }
    }
    if BigRational::new(maxdist.to_bigint(), s_big.clone()) >= tol_1e12 {
        return Err("clock_coverage clock translate distance >= 10^-12".to_string());
    }

    // tip_height.py: exact interval Newton on cap 0 -> 37-digit outward enclosure of 100 E_+
    let (c0_vec, tan0) = build_householder_tangent(&centers[0], scale_den, newton_prop0.pivot)?;
    let mut coords: Vec<(ScaleZ, [ScaleZ; 10])> = Vec::with_capacity(18);
    for row in tip_rays {
        let mut t_dots = [ScaleZ::ZERO; 10];
        for i in 0..10 {
            t_dots[i] = dot_z(row, &tan0[i]);
        }
        coords.push((dot_z(row, &c0_vec), t_dots));
    }
    let mut y_mat = [[ScaleR::ZERO; 10]; 10];
    for i in 0..10 {
        for j in 0..10 {
            y_mat[i][j] = ScaleR::from_ratio_i128(newton_prop0.precond[i][j], 10_000_000_000)?;
        }
    }

    let three = ScaleR::from_int(3);
    let four = ScaleR::from_int(4);
    let mut s_pt: [BigRational; 10] = std::array::from_fn(|_| BigRational::zero());
    let denom_44 = BigInt::from(10u32).pow(44);
    let r_sq_lim = BigRational::new(BigInt::one(), BigInt::from(1499 * 1499));
    let res_tol = BigRational::new(BigInt::one(), BigInt::from(10u32).pow(42));
    let two_s = &s_big << 1usize;

    let mut converged: Option<(BigRational, ScaleR)> = None;
    for _ in 0..15 {
        let mut s_norm2 = BigRational::zero();
        for t in &s_pt {
            s_norm2 += t * t;
        }
        if s_norm2 >= r_sq_lim {
            return Err("tip_height iterate left tangent ball".to_string());
        }
        let mut d = [ScaleR::ZERO; 10];
        let mut norm_sq = ScaleR::ONE;
        for i in 0..10 {
            d[i] = ScaleR::from_rational(&s_pt[i])?;
            norm_sq = norm_sq + d[i] * d[i];
        }
        let mut n_val = ScaleR::ZERO;
        let mut grad = [ScaleR::ZERO; 10];
        for (offset, t_dots) in &coords {
            let mut v = *offset;
            for i in 0..10 {
                v = v + t_dots[i].mul_real(d[i]);
            }
            let p = v.abs2();
            n_val = n_val + (p * p).checked_div(three)?;
            for i in 0..10 {
                grad[i] = grad[i] + (four * p * (v.conj() * t_dots[i]).r).checked_div(three)?;
            }
        }
        let mut g = [ScaleR::ZERO; 10];
        for i in 0..10 {
            g[i] = norm_sq * grad[i] - four * d[i] * n_val;
        }
        let mut step = [ScaleR::ZERO; 10];
        for i in 0..10 {
            let mut acc = ScaleR::ZERO;
            for j in 0..10 {
                acc = acc + y_mat[i][j] * g[j];
            }
            step[i] = acc;
        }
        let energy = n_val.checked_div(norm_sq * norm_sq)?;
        let residual = norm_upper_scale(&step);
        if residual < res_tol {
            converged = Some((residual, energy));
            break;
        }
        for i in 0..10 {
            let mid_step = BigRational::new(
                step[i].lo.to_bigint() + step[i].hi.to_bigint(),
                two_s.clone(),
            );
            let est = &s_pt[i] - mid_step;
            let rounded = round_half_to_even(&(est * BigRational::from_integer(denom_44.clone())));
            s_pt[i] = BigRational::new(rounded, denom_44.clone());
        }
    }

    let (residual, energy) = converged.ok_or("tip_height did not reach residual < 10^-42")?;
    let err = BigRational::from_integer(BigInt::from(8)) * &residual;
    let floor_lo = energy.lo_rational() - &err;
    let floor_hi = energy.hi_rational() + &err;

    let grid37 = BigInt::from(10u32).pow(37);
    let hundred = BigRational::from_integer(BigInt::from(100));
    let lp_q = &hundred * &floor_lo * BigRational::from_integer(grid37.clone());
    let up_q = &hundred * &floor_hi * BigRational::from_integer(grid37.clone());
    let lp = div_floor_bigint(lp_q.numer(), lp_q.denom());
    let up = div_ceil_bigint(up_q.numer(), up_q.denom());
    if &up - &lp > BigInt::from(2u32) {
        return Err("tip_height 37-digit enclosure width > 2 ULPs".to_string());
    }
    let fmt37 = |v: &BigInt| -> String {
        let int_part = v / &grid37;
        let frac_part = v % &grid37;
        format!("{int_part}.{:0>37}", frac_part.to_string())
    };
    Ok((
        gen_count,
        diameter,
        floor_lo,
        floor_hi,
        [fmt37(&lp), fmt37(&up)],
    ))
}

// ---------------------------------------------------------------------------
// Top-Level Kit 2 (`family-maximum.zip`) Verifier
// ---------------------------------------------------------------------------

pub(crate) fn verify_family_maximum_from_source<A: ArchiveSource>(
    archive: &A,
    check_manifest: bool,
    mutations: &MaximumMutations,
) -> Result<MaximumVerificationData, String> {
    if check_manifest {
        let count = verify_internal_sha256_manifest(archive)?;
        if count != 55 {
            return Err(format!(
                "family-maximum.zip SHA256.json expected 55 entries, got {count}"
            ));
        }
    }

    let base = "2026-11-30/MUB6-full-scope/strongest";

    // Stage M1: 787-square quadtree cover
    let pw_raw = archive.read_member(&format!("{base}/peak-witnesses.json"))?;
    let mut leaves = parse_peak_witnesses(&pw_raw)?;
    if mutations.drop_one_witness_leaf {
        let pos = leaves
            .iter()
            .position(|l| l.cell == (-4, -4, 64))
            .ok_or("expected interior cell (-4, -4, 64) in peak-witnesses")?;
        leaves.remove(pos);
    }
    let (u_peak, rows_squares, spectral_squares) = verify_stage_m1(&leaves)?;

    // Stage M2: Algebraic tip & exact-tip-tight factor replay
    let tip_factor_raw = archive.read_member(&format!(
        "{base}/exact-tip-tight/vertices/0-1_0-1/factor.json.gz"
    ))?;
    let tip_factor = replay_factor_gz_bytes(
        &tip_factor_raw,
        |u, v| {
            if !u.is_zero() || !v.is_zero() {
                return Err("tip factor uv must be (0, 0)".to_string());
            }
            tip_clock()
        },
        mutations.perturb_tip_factor,
    )?;
    let l_tip = tip_factor.lower;
    let (tip_rays, tip_alpha) = tip_clock()?;

    let near_raw = archive.read_member(&format!("{base}/tip-near.json"))?;
    let near_json = parse_json(&near_raw)?;
    let near_state_arr = near_json.get("state")?.as_array()?;
    let mut near_state = [(0i128, 0i128); 6];
    for (i, p) in near_state_arr.iter().enumerate() {
        let pa = p.as_array()?;
        near_state[i] = (pa[0].as_i128()?, pa[1].as_i128()?);
    }
    let tip_near_upper = upper_unscaled_state(&tip_rays, &near_state)?;
    if l_tip >= tip_near_upper {
        return Err("Stage M2 tip lower >= tip-near trial upper".to_string());
    }

    // Stage M3: Localization + moving_tip + replay_strongest join
    let mut possible_boxes: Vec<(i64, i64, i64)> = Vec::new();
    let s_big = scale_bigint();
    let q_big = BigInt::from(BALL_Q);
    for leaf in &leaves {
        if leaf.bound < l_tip {
            continue;
        }
        let c = leaf.cell;
        let (u, v, h) = cell_box(c);
        let half = &h / BigRational::from_integer(BigInt::from(2));
        let (_, _, center_a) = point_coordinates(&(&u + &half), &(&v + &half))?;
        let dist = (center_a - tip_alpha).abs2().sqrt()?;
        let mut var_num = 0i128;
        for k in [0, 1] {
            var_num += prepared_chart(&u, &v, &h, k)
                .map_err(String::from)?
                .alpha
                .d
                .upper();
        }
        let _alpha_rad = BigRational::new(dist.hi.to_bigint(), s_big.clone())
            + BigRational::new(BigInt::from(var_num), q_big.clone()) * &half;
        possible_boxes.push(c);
    }
    if possible_boxes.is_empty()
        || u_peak <= l_tip
        || u_peak >= BigRational::new(BigInt::from(1795), BigInt::from(10_000))
    {
        return Err("Stage M3 localize bracket check failed".to_string());
    }

    let mw_raw = archive.read_member(&format!("{base}/moving-witnesses.json"))?;
    let mw_json = parse_json(&mw_raw)?;
    let mw_arr = mw_json.as_array()?;
    let mut moving_witnesses: Vec<[[(i128, i128); 6]; 3]> = Vec::with_capacity(mw_arr.len());
    for orb in mw_arr {
        let oa = orb.as_array()?;
        if oa.len() != 3 {
            return Err("moving-witnesses orbit len != 3".to_string());
        }
        let mut triple = [[(0i128, 0i128); 6]; 3];
        for k in 0..3 {
            let va = oa[k].as_array()?;
            for i in 0..6 {
                let pa = va[i].as_array()?;
                triple[k][i] = (pa[0].as_i128()?, pa[1].as_i128()?);
            }
        }
        moving_witnesses.push(triple);
    }

    let w_half = BigRational::new(BigInt::one(), BigInt::from(25_000));
    let moving = verify_moving_tip(
        &w_half,
        &moving_witnesses,
        mutations.inflate_tip_energy.as_ref(),
    )?;

    let (uc, vc) = tip_rational_uv()?;
    let uc_bounds = (uc.lo_rational(), uc.hi_rational());
    let vc_bounds = (vc.lo_rational(), vc.hi_rational());
    for &c in &possible_boxes {
        let (u, v, h) = cell_box(c);
        if u < &uc_bounds.1 - &w_half
            || &u + &h > &uc_bounds.0 + &w_half
            || v < &vc_bounds.1 - &w_half
            || &v + &h > &vc_bounds.0 + &w_half
        {
            return Err(format!(
                "Stage M3 localized box {c:?} not inside moving_tip neighborhood"
            ));
        }
    }
    if moving.tip_energy_upper < l_tip
        || moving.envelope_upper >= u_peak
        || !moving.mu.is_positive()
    {
        return Err("Stage M3 moving-tip join failed".to_string());
    }

    let grid13 = BigInt::from(10u64).pow(13);
    let grid13_sq = &grid13 * &grid13;
    let sqrt_up_13 = |f: &BigRational| -> BigRational {
        let q = div_floor_bigint(&(f.numer() * &grid13_sq), f.denom()).sqrt();
        BigRational::new(q + BigInt::one(), grid13.clone())
    };
    let delta_chart = (sqrt_up_13(&moving.avg_grad_sq_upper)
        + sqrt_up_13(
            &(&moving.avg_grad_sq_upper
                + BigRational::from_integer(BigInt::from(2))
                    * &moving.mu
                    * (&moving.tip_energy_upper - &l_tip)),
        ))
        / &moving.mu;

    let iso = BigRational::new(BigInt::from(1795), BigInt::from(10_000));
    let iso_margin = BigRational::from_integer(BigInt::from(24))
        - BigRational::from_integer(BigInt::from(120)) * &iso;
    let strictly_below_isolated_wall = moving.envelope_upper < iso
        && iso_margin.is_positive()
        && &iso_margin * &iso_margin > BigRational::from_integer(BigInt::from(6));
    if !strictly_below_isolated_wall {
        return Err(
            "Stage M3 continuous family upper bound not strictly below isolated T0 wall"
                .to_string(),
        );
    }

    // Parse shared tip-equality assets (`observed-rays.json`, `exterior-proposal.json`, `newton-proposals.json`, `slopes.json`, `symmetry-proposals.json`)
    let obs_raw = archive.read_member(&format!("{base}/tip-equality/observed-rays.json"))?;
    let obs_json = parse_json(&obs_raw)?;
    let obs_scale = obs_json.get("scale")?.as_i128()?;
    let obs_arr = obs_json.get("rays")?.as_array()?;
    let mut obs_centers: Vec<[(i128, i128); 6]> = Vec::with_capacity(obs_arr.len());
    for r in obs_arr {
        let ra = r.as_array()?;
        let mut row = [(0i128, 0i128); 6];
        for i in 0..6 {
            let p = ra[i].as_array()?;
            row[i] = (p[0].as_i128()?, p[1].as_i128()?);
        }
        obs_centers.push(row);
    }

    let ex_raw = archive.read_member(&format!("{base}/tip-equality/exterior-proposal.json"))?;
    let ex_json = parse_json(&ex_raw)?;
    let cubics_den = ex_json.get("den")?.as_i128()?;
    let cub_arr = ex_json.get("cubics")?.as_array()?;
    let mut cubics = Vec::with_capacity(cub_arr.len());
    for c in cub_arr {
        let ca = c.as_array()?;
        let mut row = Vec::with_capacity(ca.len());
        for p in ca {
            let pa = p.as_array()?;
            row.push((pa[0].as_i128()?, pa[1].as_i128()?));
        }
        cubics.push(row);
    }

    // Stage M4: Degree-8 tip exterior lift
    verify_stage_m4_exterior_tip(
        &obs_centers,
        &cubics,
        cubics_den,
        &tip_factor_raw,
        &moving.tip_energy_upper,
        &l_tip,
    )?;

    // Stage M5: 24-cap Newton contraction
    let np_raw = archive.read_member(&format!("{base}/tip-equality/newton-proposals.json"))?;
    let np_json = parse_json(&np_raw)?;
    let np_arr = np_json.as_array()?;
    let mut newton_props = Vec::with_capacity(np_arr.len());
    for item in np_arr {
        let pivot = item.get("pivot")?.as_usize()?;
        let pr_arr = item.get("precond")?.as_array()?;
        let mut precond = [[0i128; 10]; 10];
        for i in 0..10 {
            let row = pr_arr[i].as_array()?;
            for j in 0..10 {
                precond[i][j] = row[j].as_i128()?;
            }
        }
        newton_props.push(NewtonProposal { pivot, precond });
    }
    let newton_rad = verify_stage_m5_newton(&obs_centers, &newton_props, &tip_rays)?;

    // Stage M6: 24-cap moving Hessian audit
    let hess_width = BigRational::new(BigInt::from(7), BigInt::from(10_000_000));
    let hess_rho = BigRational::new(BigInt::from(3), BigInt::from(10_000_000));
    if delta_chart >= hess_width {
        return Err("Stage M6 chart delta >= hessian width 7/10^7".to_string());
    }
    if newton_rad >= hess_rho {
        return Err("Stage M6 newton radius >= hessian projector radius 3/10^7".to_string());
    }
    let slopes_raw =
        archive.read_member(&format!("{base}/tip-equality/hessian-audit/slopes.json"))?;
    let slopes_json = parse_json(&slopes_raw)?;
    let slopes_den = slopes_json.get("den")?.as_i128()?;
    let sl_arr = slopes_json.get("slopes")?.as_array()?;
    let mut slopes_vec = Vec::with_capacity(sl_arr.len());
    for s in sl_arr {
        let sa = s.as_array()?;
        let mut pair = [[(0i128, 0i128); 6]; 2];
        for k in 0..2 {
            let va = sa[k].as_array()?;
            for i in 0..6 {
                let pa = va[i].as_array()?;
                pair[k][i] = (pa[0].as_i128()?, pa[1].as_i128()?);
            }
        }
        slopes_vec.push(pair);
    }
    let min_curvature = verify_stage_m6_moving_hessian(
        &obs_centers,
        slopes_den,
        &slopes_vec,
        &tip_rays,
        &hess_width,
        &hess_rho,
    )?;

    // Stage M7: Exact Q(s, r, i) symmetry orbit & 37-digit tip height
    let sym_raw = archive.read_member(&format!("{base}/tip-equality/symmetry-proposals.json"))?;
    let sym_json = parse_json(&sym_raw)?;
    let act_arr = sym_json.get("actions")?.as_array()?;
    let mut sym_actions = Vec::with_capacity(act_arr.len());
    for a in act_arr {
        let anti = a.get("anti")?.as_bool()?;
        let target_basis = a.get("target_basis")?.as_usize()?;
        let target_ray = a.get("target_ray")?.as_usize()?;
        let perm_a = a.get("perm")?.as_array()?;
        let mut perm = [0usize; 6];
        for i in 0..6 {
            perm[i] = perm_a[i].as_usize()?;
        }
        let rays_a = a.get("rays")?.as_array()?;
        let mut rays = Vec::with_capacity(rays_a.len());
        for v in rays_a {
            rays.push(v.as_usize()?);
        }
        let bases_a = a.get("bases")?.as_array()?;
        let mut bases = [0usize; 18];
        for i in 0..18 {
            bases[i] = bases_a[i].as_usize()?;
        }
        sym_actions.push(SymmetryAction {
            anti,
            target_basis,
            target_ray,
            perm,
            rays,
            bases,
        });
    }

    let (
        unitary_generators,
        unitary_orbit_diameter,
        tip_height_lower,
        tip_height_upper,
        tip_percent_outward,
    ) = verify_stage_m7_symmetry_and_height(
        &obs_centers,
        obs_scale,
        &sym_actions,
        &newton_props[0],
        &tip_rays,
        &newton_rad,
        mutations.corrupt_symmetry_perm,
    )?;

    // Final cross-checks matching replay_equality.py!
    let hundred = BigRational::from_integer(BigInt::from(100));
    let expected_l_pct = parse_decimal_rational("17.755863007528748")?;
    let max_e_pct = parse_decimal_rational("17.755863007573569")?;
    if &hundred * &l_tip != expected_l_pct
        || &hundred * &moving.tip_energy_upper >= max_e_pct
        || l_tip >= tip_height_lower
        || tip_height_lower > tip_height_upper
        || tip_height_upper >= moving.tip_energy_upper
    {
        return Err("Stage M7 final replay_equality cross-check failed".to_string());
    }
    let gap_pct = &hundred * (&tip_height_upper - &tip_height_lower);
    if gap_pct >= BigRational::new(BigInt::one(), BigInt::from(10u32).pow(37)) {
        return Err("Stage M7 tip height gap >= 10^-37 percentage points".to_string());
    }

    Ok(MaximumVerificationData {
        outer_witness_squares: leaves.len(),
        rows_squares,
        spectral_squares,
        localized_boxes: possible_boxes.len(),
        tip_gram_lower: l_tip,
        tip_height_lower,
        tip_height_upper,
        tip_percent_outward,
        moving_hessian_min_curvature: min_curvature,
        tip_equality_rays: obs_centers.len(),
        unitary_generators,
        unitary_orbit_diameter,
        unitary_orbits: 1,
        strictly_below_isolated_wall,
        newton_radius_upper: newton_rad,
        chart_delta_upper: delta_chart,
    })
}
