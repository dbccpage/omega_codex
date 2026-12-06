//! Kit 3 (`kits/family-minimum.zip`, 184.78 MB hydrated on disk, 6,948 members)
//! complete zero-float streaming 8-stage verifier for the continuous-family global
//! minimum `E_-` over all complex pure states and all triples in the fundamental sector.
//!
//! Uses `ZipFileArchive` (cross-platform positioned reads: `pread` on Unix, `seek_read` on Windows)
//! + `std::thread::scope` + streaming per-worker `.json.gz` decompression so peak RSS stays well under 60 MB.
//!
//! Stages F1-F8:
//! - F1: Fixed `alpha = 1` global proof (`verify_fixed_alpha_core`) + `tight-gram.json.gz`
//!   sharp bracket (`E_-^{hi} - lo < 8.1e-16`, `lo > 17.0791133989/100`).
//! - F2: Whole-sector marked-root chart (`verify_chart`, pure `BigRational` Machin pi
//!   & 10-term Taylor trig bounds).
//! - F3: Infinitesimal 12x12 joint local minimum (`verify_local_family`, 2x2 parameter
//!   Schur complement `> 1/50` for all 4 seeds).
//! - F4: Inner closed disk `|alpha|^2 <= 49/64` — parallel replay of ALL 190 vertex Gram
//!   cards (`nodes/*/gram.json.gz` + `node.json`, matching `sorted_card_digests_sha256`) +
//!   parallel zero-float `verify_disk` (117 proved cells, `uniform_closed_disk_lower > E_-^{hi}`).
//! - F5: Centered local caps on `[-1/5000, +1/5000]^2` (`radius = 101/10000`) for all 4
//!   marked seeds using uniform exact integer weights `[1; 14]` (`mid - row_rad_sum * I` +
//!   exact `pd_pivots` — zero eigensolver, zero float).
//! - F6: Near-square signed exterior — parallel replay of ALL 16 `n5000_*.json.gz` degree-6
//!   Gram cards + `curvature_chart` interpolation error (`lower > STRICT > E_-^{hi}`).
//! - F7: Endpoint 12-ray cap join (`join_caps` + `replay_5000::join_caps`, `worst_d2 < 10^-14`,
//!   `d^2/(1-d^2) < (101/10000)^2`, 90 basis column controls `< 10^-41`).
//! - F8: 10-level marked-chart refinement chain (`outer-128.json`..`outer-65536.json`):
//!   origin gauge transfer (`bind_origin`), `prior_sha256` chain, `4 * parent_open = masked +
//!   accepted + unresolved`, streaming parallel verification of ALL 3,129 distinct
//!   `factor.json.gz` vertices, `curvature_chart` / `curvature_tight` on every cell, all
//!   2,518 strict exterior cells `> 170791133989145609/10^18`, and all 88 terminal open
//!   cells strictly inside `[-1/5000, +1/5000]^2` (`max_coord = 7/65536`).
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

use crate::archive_io::{parse_decimal_rational, parse_json, sha256_hex};
use crate::family_bounds::boundary::{
    add_localizer_exact, localizer_exact_coefficients, parse_and_check_localizer,
    verify_fixed_alpha_core, ArchiveSource, BoundaryMutations, LocalStationaryBox,
};
use crate::family_bounds::chart::{
    alpha1_basis, alpha_curvature, classify_impossible, clock_transform, enclosure_rows,
    enclosure_spectral, ensure_gram, exact_clock, family_basis_build, family_basis_roots,
    point_coordinates, BALL_Q,
};
use crate::family_bounds::fixed_int::{
    dot_z, norm2_z, omega_roots, pd_pivots, scale_bigint, Jet2, Jet3, ScaleR, ScaleZ, I256, U256,
};
use crate::family_bounds::gram::{replay_factor_gz_bytes, verify_gram_gz_bytes, MonoKey};
use crate::family_bounds::maximum::centered_caps_frames;

pub(crate) const FAMILY_MINIMUM_ZIP_SHA256: &str =
    "85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8";

pub(crate) const EXPECTED_DISK_SORTED_DIGESTS_SHA256: &str =
    "633fca2e0257e1b799f030d7668489fed56cb4f2c22d5d1067cc5967f21b7ab4";

/// Optional mutation hooks used strictly for negative control verification.
#[derive(Clone, Debug, Default)]
pub(crate) struct MinimumMutations {
    /// Perturb `(block_idx, flat_idx, delta)` on the first chart vertex `factor.json.gz`.
    pub perturb_first_chart_factor: Option<(usize, usize, i128)>,
    /// Shift one terminal open cell in `outer-65536.json` outside `[-1/5000, +1/5000]^2`.
    pub shift_terminal_cell_outside_near: bool,
    /// Tamper an inner-disk vertex lower bound below `TARGET` before `verify_disk`.
    pub tamper_disk_node_lower: bool,
    /// Tamper a `localizer.json` cap center before `join_caps`.
    pub tamper_localizer_cap_center: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct MinimumVerificationData {
    pub minimum_agreement_lower: BigRational,
    pub minimum_agreement_upper: BigRational,
    pub tight_bracket_lower: BigRational,
    pub disk_radius_squared: BigRational,
    pub disk_vertex_count: usize,
    pub disk_proved_cells: usize,
    pub disk_unresolved_cells: usize,
    pub disk_lower: BigRational,
    pub outer_strict_cells: usize,
    pub terminal_local_cells: usize,
    pub largest_residual_coord: BigRational,
    pub verified_chart_vertices: usize,
    pub near_exterior_cards: usize,
    pub near_halfwidth: BigRational,
    pub least_outer_lower: BigRational,
    pub near_exterior_lower: BigRational,
    pub endpoint_rays_joined: usize,
    pub basis_column_controls: usize,
}

fn strict_target() -> BigRational {
    BigRational::new(
        BigInt::from(170_791_133_989_145_609u64),
        BigInt::from(1_000_000_000_000_000_000u64),
    )
}

fn near_halfwidth_rat() -> BigRational {
    BigRational::new(BigInt::one(), BigInt::from(5000u32))
}

fn worker_count() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(4)
}

fn format_vertex_folder(u: &BigRational, v: &BigRational) -> String {
    format!("{}-{}_{}-{}", u.numer(), u.denom(), v.numer(), v.denom())
}

// ---------------------------------------------------------------------------
// Stage F2: Whole-Sector Marked-Root Chart (`boundary/chart/verify_chart.py`)
// ---------------------------------------------------------------------------

fn fact_bigint(n: usize) -> BigInt {
    let mut acc = BigInt::one();
    for k in 2..=n {
        acc *= BigInt::from(k as u64);
    }
    acc
}

fn rat_pow(x: &BigRational, exp: usize) -> BigRational {
    let mut acc = BigRational::one();
    for _ in 0..exp {
        acc *= x;
    }
    acc
}

fn atanbox(x: &BigRational, m: usize) -> (BigRational, BigRational) {
    let mut s = BigRational::zero();
    for k in 0..m {
        let term =
            rat_pow(x, 2 * k + 1) / BigRational::from_integer(BigInt::from((2 * k + 1) as u64));
        if k % 2 == 0 {
            s += term;
        } else {
            s -= term;
        }
    }
    let last = rat_pow(x, 2 * m + 1) / BigRational::from_integer(BigInt::from((2 * m + 1) as u64));
    let nxt = if m % 2 == 0 { &s + &last } else { &s - &last };
    if s <= nxt {
        (s, nxt)
    } else {
        (nxt, s)
    }
}

fn trigbox(x: &BigRational, odd: bool) -> (BigRational, BigRational) {
    let off = usize::from(odd);
    let mut s = BigRational::zero();
    for k in 0..10 {
        let p = 2 * k + off;
        let term = rat_pow(x, p) / BigRational::from_integer(fact_bigint(p));
        if k % 2 == 0 {
            s += term;
        } else {
            s -= term;
        }
    }
    let abs_x = x.abs();
    let tail = rat_pow(&abs_x, 20 + off) / BigRational::from_integer(fact_bigint(20 + off));
    (&s - &tail, &s + &tail)
}

fn tan_upper(x: &BigRational) -> BigRational {
    trigbox(x, true).1 / trigbox(x, false).0
}

pub(crate) fn verify_stage_f2_chart() -> Result<(), String> {
    let (a, b) = atanbox(&BigRational::new(BigInt::one(), BigInt::from(5)), 12);
    let (c, d) = atanbox(&BigRational::new(BigInt::one(), BigInt::from(239)), 5);
    let r16 = BigRational::from_integer(BigInt::from(16));
    let r4 = BigRational::from_integer(BigInt::from(4));
    let pi0 = &r16 * &a - &r4 * &d;
    let pi1 = &r16 * &b - &r4 * &c;
    if !(parse_decimal_rational("3.14159")? < pi0
        && pi0 < pi1
        && pi1 < parse_decimal_rational("3.14160")?)
    {
        return Err("verify_chart Machin pi bracket failed".to_string());
    }
    let rmax = BigRational::new(BigInt::from(59), BigInt::from(50));
    let rmax2 = &rmax * &rmax;
    if &rmax2 * &rmax2 + BigRational::from_integer(BigInt::from(18)) * &rmax2
        <= BigRational::from_integer(BigInt::from(27))
    {
        return Err("verify_chart rmax quartic inequality failed".to_string());
    }
    let a_c = BigRational::new(BigInt::from(9), BigInt::from(8));
    let delta = &rmax - BigRational::one();
    let one_p_a = BigRational::one() + &a_c;
    if &a_c
        * &a_c
        * (BigRational::from_integer(BigInt::from(4))
            - BigRational::from_integer(BigInt::from(2)) * &one_p_a * &delta)
        <= BigRational::from_integer(BigInt::from(4))
    {
        return Err("verify_chart cubic lower inequality 1 failed".to_string());
    }
    if &a_c * &delta
        >= (BigRational::from_integer(BigInt::from(6))
            - BigRational::from_integer(BigInt::from(2)) * &rmax)
            / BigRational::from_integer(BigInt::from(3))
    {
        return Err("verify_chart cubic lower inequality 2 failed".to_string());
    }
    if &delta * &delta + &rmax * &a_c * &delta >= parse_decimal_rational("0.3")? {
        return Err("verify_chart cubic lower inequality 3 failed".to_string());
    }
    let ang_err = parse_decimal_rational("0.455")?;
    if trigbox(&ang_err, false).1
        >= BigRational::one() - &a_c * &delta / BigRational::from_integer(BigInt::from(2))
    {
        return Err("verify_chart angular error bound failed".to_string());
    }
    let two = BigRational::from_integer(BigInt::from(2));
    let six = BigRational::from_integer(BigInt::from(6));
    let twelve = BigRational::from_integer(BigInt::from(12));
    let lo = -(&pi1 / &six + &ang_err) / &two;
    let hi = &ang_err / &two;
    let smin = (-(&pi1 / &twelve)).min(lo.clone());
    let vmin = (-(&pi1 / &six)).min(lo);
    if tan_upper(&(-&smin / &two)) >= parse_decimal_rational("0.251")?
        || tan_upper(&(-&vmin / &two)) >= parse_decimal_rational("0.269")?
        || tan_upper(&(&hi / &two)) >= parse_decimal_rational("0.115")?
    {
        return Err("verify_chart tan_upper bounds failed".to_string());
    }
    let ul = BigRational::new(BigInt::from(-65), BigInt::from(256));
    let uh = BigRational::new(BigInt::from(30), BigInt::from(256));
    let vl = BigRational::new(BigInt::from(-69), BigInt::from(256));
    let vh = BigRational::new(BigInt::from(30), BigInt::from(256));
    let mut max_q = BigRational::zero();
    for j in [&ul, &uh] {
        for k in [&vl, &vh] {
            let q = (&two * (j - k).abs()) / (BigRational::one() + j * k);
            if q > max_q {
                max_q = q;
            }
        }
    }
    let tanhalf = &max_q / &two;
    let th2 = &tanhalf * &tanhalf;
    let tanq = (&two * &tanhalf) / (BigRational::one() - &th2);
    let cosq = (BigRational::one() - &th2) / (BigRational::one() + &th2);
    if tanq >= BigRational::new(BigInt::from(98), BigInt::from(100))
        || cosq <= BigRational::new(BigInt::from(71), BigInt::from(100))
    {
        return Err("verify_chart full rectangle regularity bounds failed".to_string());
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Stage F3: Infinitesimal 12x12 Joint Local Minimum (`verify_local_family.py`)
// ---------------------------------------------------------------------------

fn jet2_expi(e: Jet2) -> Result<Jet2, String> {
    if !e.c[0].i.lo.is_zero() || !e.c[0].i.hi.is_zero() {
        return Err("jet2_expi requires real constant term".to_string());
    }
    let a = e.c[0].r.max_abs();
    let s_div_10 = U256::from_bigint(&(scale_bigint() / BigInt::from(10u32)))?;
    if a >= s_div_10 {
        return Err("jet2_expi constant term >= 1/10".to_string());
    }
    let a_i = I256::from_u256(a);
    let a_r = ScaleR::from_raw(a_i, a_i);
    let c = ScaleR::ONE - (a_r * a_r).checked_div(ScaleR::from_int(2))?;
    let factor = ScaleZ::new(
        ScaleR::from_raw(c.lo, ScaleR::ONE.lo),
        ScaleR::from_raw(a_i.neg_val(), a_i),
    );
    let mut f = e;
    f.c[0] = ScaleZ::ZERO;
    let series = Jet2::term(ScaleZ::ONE, 0) + f.scale(ScaleZ::IMAG)
        - (f * f).div_real(ScaleR::from_int(2))?;
    Ok(series.scale(factor))
}

fn jet2_normphase(x: Jet2) -> Result<Jet2, String> {
    let mut v = x * x.conj();
    for slot in &mut v.c {
        *slot = ScaleZ::from_re(slot.r);
    }
    let n = v.c[0].r;
    v.c[0] = ScaleZ::ZERO;
    let d = v.div_real(n)?;
    let two = ScaleR::from_int(2);
    let eight = ScaleR::from_int(8);
    let factor = (Jet2::term(ScaleZ::ONE, 0) - d.div_real(two)?
        + (d * d).scale(ScaleZ::from_int(3, 0)).div_real(eight)?)
    .div_real(n.sqrt()?)?;
    Ok(x.conj() * factor.scale(ScaleZ::IMAG))
}

fn verify_stage_f3_local_family(narrow: &LocalStationaryBox) -> Result<(), String> {
    let t = Jet2::term(ScaleZ::ONE, 1);
    let d = Jet2::term(ScaleZ::ONE, 2);
    let u = t.scale(ScaleZ::from_int(4, 0));
    let h_jet = (-(t * t).scale(ScaleZ::from_int(9, 0)) + d * d).div_real(ScaleR::from_int(2))?;

    let mat_a = [
        Jet2::term(ScaleZ::ONE, 0),
        jet2_expi(-u)?,
        jet2_expi(-u.div_real(ScaleR::from_int(2))? - h_jet)?.scale(ScaleZ::from_int(0, -1)),
    ];
    let mat_c = [
        Jet2::term(ScaleZ::ONE, 0),
        jet2_expi(t.scale(ScaleZ::from_int(2, 0)))?,
        -jet2_expi(t - d)?,
    ];
    let root = omega_roots()?;
    let mut kap = [Jet2::ZERO; 3];
    for k in 0..3 {
        let mut sa = Jet2::ZERO;
        let mut sc = Jet2::ZERO;
        for j in 0..3 {
            let w_kj = root[(k * j) % 3];
            sa = sa + mat_a[j].scale(w_kj);
            sc = sc + mat_c[j].scale(w_kj);
        }
        kap[k] = jet2_normphase(sa * sc)?;
    }

    let rt6 = ScaleR::from_int(6).sqrt()?;
    let mut rows = [[Jet2::ZERO; 6]; 18];
    for i in 0..6 {
        rows[i][i] = Jet2::term(ScaleZ::ONE, 0);
    }
    for j in 0..6 {
        let b = j / 3;
        let v = j % 3;
        let sgn = ScaleZ::from_int(if b == 0 { 1 } else { -1 }, 0);
        for i in 0..3 {
            let top = if b == 0 {
                mat_a[(v + 3 - i) % 3]
            } else {
                mat_c[(v + 3 - i) % 3]
            };
            let bot = if b == 0 {
                mat_c[(i + 3 - v) % 3]
            } else {
                mat_a[(i + 3 - v) % 3]
            };
            rows[6 + j][i] = top.div_real(rt6)?;
            rows[6 + j][3 + i] = bot.conj().scale(sgn).div_real(rt6)?;
        }
    }
    for j in 0..6 {
        let k = j % 3;
        let sgn = ScaleZ::from_int(if j < 3 { 1 } else { -1 }, 0);
        for i in 0..3 {
            let w_ik = root[(i * k) % 3];
            rows[12 + j][i] = Jet2::term(w_ik, 0).div_real(rt6)?;
            rows[12 + j][3 + i] = kap[k].scale(w_ik * sgn).div_real(rt6)?;
        }
    }

    // Verify constant terms match alpha1_basis within 10^-45.
    let base = alpha1_basis()?;
    let tol45 = I256::from_bigint(&(scale_bigint() / BigInt::from(10u32).pow(45)))?;
    for r in 0..18 {
        for c in 0..6 {
            for cut in [
                rows[r][c].c[0].r - base[r][c].r,
                rows[r][c].c[0].i - base[r][c].i,
            ] {
                if !cut.contains_zero() || cut.hi.sub_val(cut.lo) >= tol45 {
                    return Err("verify_local_family jet constant term mismatch".to_string());
                }
            }
        }
    }

    let axes_state = [0usize, 1, 3, 4, 5];
    let mut v_seed = [ScaleZ::ZERO; 6];
    for (ai, &idx) in axes_state.iter().enumerate() {
        let re = ScaleR::from_raw(
            narrow.center[2 * ai].lo.sub_val(narrow.rad),
            narrow.center[2 * ai].hi.add_val(narrow.rad),
        );
        let im = ScaleR::from_raw(
            narrow.center[2 * ai + 1].lo.sub_val(narrow.rad),
            narrow.center[2 * ai + 1].hi.add_val(narrow.rad),
        );
        v_seed[idx] = ScaleZ::new(re, im);
    }
    v_seed[2] = ScaleZ::ONE;
    let swap = |a: &[ScaleZ; 6]| -> [ScaleZ; 6] { [a[0], a[2], a[1], a[5], a[4], a[3]] };
    let partner = |a: &[ScaleZ; 6]| -> [ScaleZ; 6] {
        [
            -a[4].conj(),
            -a[3].conj(),
            -a[5].conj(),
            a[1].conj(),
            a[0].conj(),
            a[2].conj(),
        ]
    };
    let h_val = narrow.agreement;
    let two = ScaleR::from_int(2);
    let three = ScaleR::from_int(3);
    let four = ScaleR::from_int(4);
    let lam = ScaleR::from_ratio_i128(1, 50)?;
    let axis_pairs: [(usize, ScaleZ); 10] = [
        (0, ScaleZ::ONE),
        (0, ScaleZ::IMAG),
        (1, ScaleZ::ONE),
        (1, ScaleZ::IMAG),
        (3, ScaleZ::ONE),
        (3, ScaleZ::IMAG),
        (4, ScaleZ::ONE),
        (4, ScaleZ::IMAG),
        (5, ScaleZ::ONE),
        (5, ScaleZ::IMAG),
    ];

    for seed in [
        v_seed,
        partner(&v_seed),
        swap(&v_seed),
        partner(&swap(&v_seed)),
    ] {
        let p = seed[2];
        let p_abs2 = p.abs2();
        let mut x = [ScaleZ::ZERO; 6];
        for i in 0..6 {
            x[i] = (seed[i] * p.conj()).checked_div_real(p_abs2)?;
        }
        x[2] = ScaleZ::ONE;
        let norm = dot_z(&x, &x).r;
        let mut gnorm = [ScaleR::ZERO; 12];
        for (idx, &(j, unit_v)) in axis_pairs.iter().enumerate() {
            gnorm[idx] = two * (x[j].conj() * unit_v).r;
        }
        let mut h_mat = [[ScaleR::ZERO; 12]; 12];
        for i in 0..12 {
            for j in 0..12 {
                let diag = if i == j && j < 10 {
                    four * norm
                } else {
                    ScaleR::ZERO
                };
                h_mat[i][j] = -(h_val * (two * gnorm[i] * gnorm[j] + diag));
            }
        }
        for row in &rows {
            let mut f = [Jet2::ZERO; 6];
            let mut a_jet = Jet2::ZERO;
            for k in 0..6 {
                f[k] = row[k].conj();
                a_jet = a_jet + f[k].scale(x[k]);
            }
            let a0 = a_jet.c[0];
            let mut am = [ScaleZ::ZERO; 12];
            for (idx, &(j, unit_v)) in axis_pairs.iter().enumerate() {
                am[idx] = f[j].c[0] * unit_v;
            }
            am[10] = a_jet.c[1];
            am[11] = a_jet.c[2];
            let prob = a0.abs2();
            let mut dp = [ScaleR::ZERO; 12];
            for i in 0..12 {
                dp[i] = two * (a0.conj() * am[i]).r;
            }
            for i in 0..12 {
                for j in 0..=i {
                    let sec = if i >= 10 && j < 10 {
                        f[axis_pairs[j].0].c[i - 9] * axis_pairs[j].1
                    } else if j >= 10 {
                        let c_idx = match i + j - 20 {
                            0 => 3,
                            1 => 4,
                            _ => 5,
                        };
                        a_jet.c[c_idx] * ScaleZ::from_int(if i == j { 2 } else { 1 }, 0)
                    } else {
                        ScaleZ::ZERO
                    };
                    let ddp = two * (am[i].conj() * am[j] + a0.conj() * sec).r;
                    let delta_h = (two * (dp[i] * dp[j] + prob * ddp)).checked_div(three)?;
                    h_mat[i][j] = h_mat[i][j] + delta_h;
                    h_mat[j][i] = h_mat[i][j];
                }
            }
        }
        let n2 = norm * norm;
        let mut k_mat = [[ScaleR::ZERO; 12]; 12];
        for i in 0..12 {
            for j in 0..12 {
                k_mat[i][j] = h_mat[i][j].checked_div(n2)?;
            }
        }
        for i in 0..12 {
            if i == 10 {
                let a = k_mat[10][10] - lam;
                let b = k_mat[11][10];
                let c = k_mat[11][11] - lam;
                if !a.lo.is_positive() || !(a * c - b * b).lo.is_positive() {
                    return Err("verify_local_family 2x2 Schur complement <= 1/50".to_string());
                }
            }
            let pivot = k_mat[i][i];
            if !pivot.lo.is_positive() {
                return Err(format!("verify_local_family nonpositive pivot {i}"));
            }
            for j in (i + 1)..12 {
                for l in (i + 1)..=j {
                    let u = k_mat[j][l] - (k_mat[j][i] * k_mat[l][i]).checked_div(pivot)?;
                    k_mat[j][l] = u;
                    k_mat[l][j] = u;
                }
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Stage F4: Inner Closed Disk (`replay_disk_cards` + `verify_disk`)
// ---------------------------------------------------------------------------

fn refine_cubic_roots_35(
    a: ScaleZ,
    proposals: &[(BigRational, BigRational); 3],
) -> Result<[ScaleZ; 3], String> {
    let coarse = family_basis_roots(a, proposals)?;
    let rad = ScaleR::from_rational(&BigRational::new(
        BigInt::one(),
        BigInt::from(10u32).pow(35),
    ))?;
    let mut precise = [ScaleZ::ZERO; 3];
    let three_z = ScaleZ::from_int(3, 0);
    let two_z = ScaleZ::from_int(2, 0);
    for (idx, (seed, old)) in proposals.iter().zip(coarse.iter()).enumerate() {
        let mut z = ScaleZ::new(
            ScaleR::from_rational(&seed.0)?,
            ScaleR::from_rational(&seed.1)?,
        );
        let poly = |t: ScaleZ| -> ScaleZ { ((t - a) * t + a.conj()) * t - ScaleZ::ONE };
        let deriv = |t: ScaleZ| -> ScaleZ { (three_z * t - two_z * a) * t + a.conj() };
        for _ in 0..4 {
            let dp = deriv(z);
            z = z - (poly(z) * dp.conj()).checked_div_real(dp.abs2())?;
            z = ScaleZ::new(z.r.exact_mid(), z.i.exact_mid());
        }
        let p_up = I256::from_u256(poly(z).l1_upper_u256());
        let q_up = I256::from_u256((three_z * z - a).l1_upper_u256());
        let left = ScaleR::from_raw(p_up, p_up)
            + ScaleR::from_raw(q_up, q_up) * rad * rad
            + rad * rad * rad;
        let right = deriv(z).abs2().sqrt()? * rad;
        if left.hi >= right.lo {
            return Err(format!("verify_node Rouché 10^-35 failed on root {idx}"));
        }
        let rad_box = ScaleR::from_raw(rad.hi.neg_val(), rad.hi);
        let zz = ScaleZ::new(z.r + rad_box, z.i + rad_box);
        if old.r.lo > zz.r.lo || zz.r.hi > old.r.hi || old.i.lo > zz.i.lo || zz.i.hi > old.i.hi {
            return Err(format!("verify_node refined root {idx} escaped coarse box"));
        }
        precise[idx] = zz;
    }
    for i in 0..3 {
        let inv = precise[i].checked_div_real(precise[i].abs2())?;
        for j in 0..3 {
            if i != j && !(inv - precise[j]).abs2().lo.is_positive() {
                return Err("verify_node roots not unimodularly distinct".to_string());
            }
        }
    }
    let [u, v, w] = precise;
    if !u.i.hi.is_negative()
        || !w.i.lo.is_positive()
        || !v.r.lo.is_positive()
        || !(u.conj() * v).i.lo.is_positive()
        || !(v.conj() * w).i.lo.is_positive()
    {
        return Err("verify_node root ascending principal argument order failed".to_string());
    }
    Ok(precise)
}

fn verify_one_disk_node(
    archive: &impl ArchiveSource,
    prefix: &str,
) -> Result<((BigRational, BigRational), BigRational, String), String> {
    let node_raw = archive.read_member(&format!("{prefix}node.json"))?;
    let gram_raw = archive.read_member(&format!("{prefix}gram.json.gz"))?;
    let rec_raw = archive.read_member(&format!("{prefix}receipt.json"))?;

    let spec = parse_json(&node_raw)?;
    let stored = parse_json(&rec_raw)?;
    if stored.get("status")?.as_str()? != "PASS" {
        return Err(format!("disk node {prefix} stored receipt status != PASS"));
    }

    let i_val = spec.get("i")?.as_i64()?;
    let j_val = spec.get("j")?.as_i64()?;
    let den_val = spec.get("den")?.as_i64()?;
    if den_val <= 0 {
        return Err(format!("disk node {prefix} den <= 0"));
    }
    let alpha_arr = spec.get("alpha")?.as_array()?;
    let a_re = alpha_arr[0].as_exact_rational()?;
    let a_im = alpha_arr[1].as_exact_rational()?;
    let coord = (
        BigRational::new(BigInt::from(i_val), BigInt::from(den_val)),
        BigRational::new(BigInt::from(j_val), BigInt::from(den_val)),
    );
    if a_re != coord.0 || a_im != coord.1 {
        return Err(format!("disk node {prefix} alpha != (i/den, j/den)"));
    }
    let a_z = ScaleZ::new(ScaleR::from_rational(&a_re)?, ScaleR::from_rational(&a_im)?);
    let f2 = a_z.abs2();
    let base = f2 * f2 + ScaleR::from_int(18) * f2 - ScaleR::from_int(27);
    let c_disc = ScaleR::from_int(8) * (a_z * a_z * a_z).r;
    if !(base + c_disc).hi.is_negative() || !(base - c_disc).hi.is_negative() {
        return Err(format!(
            "disk node {prefix} outside cubic discriminant domain"
        ));
    }

    let parse_triple = |key: &str| -> Result<[(BigRational, BigRational); 3], String> {
        let arr = spec.get(key)?.as_array()?;
        if arr.len() != 3 {
            return Err(format!("disk node {prefix} {key} len != 3"));
        }
        let mut out = [
            (BigRational::zero(), BigRational::zero()),
            (BigRational::zero(), BigRational::zero()),
            (BigRational::zero(), BigRational::zero()),
        ];
        for k in 0..3 {
            let p = arr[k].as_array()?;
            out[k] = (p[0].as_exact_rational()?, p[1].as_exact_rational()?);
        }
        Ok(out)
    };
    let plus_prop = parse_triple("plus")?;
    let minus_prop = parse_triple("minus")?;
    let pp = refine_cubic_roots_35(a_z, &plus_prop)?;
    let mm = refine_cubic_roots_35(-a_z, &minus_prop)?;

    let basis = family_basis_build(&pp, &mm)?;
    ensure_gram(&basis)?;
    let clk_vec = clock_transform(&basis)?;
    let clk_rays: [[ScaleZ; 6]; 18] = clk_vec
        .try_into()
        .map_err(|_| "disk node clock len mismatch".to_string())?;

    let gram_res = verify_gram_gz_bytes(
        &gram_raw,
        &clk_rays,
        Some(|_coeff: &mut HashMap<(MonoKey, MonoKey), ScaleZ>| Ok(())),
        0,
    )?;
    if gram_res.degree_per_side != 3 {
        return Err(format!("disk node {prefix} degree_per_side != 3"));
    }

    // Witness upper bound check
    let cs_arr = spec.get("clock_state")?.as_array()?;
    let mut q_vec = [ScaleZ::ZERO; 6];
    for idx in 0..6 {
        let p = cs_arr[idx].as_array()?;
        q_vec[idx] = ScaleZ::new(
            ScaleR::from_ratio_i128(p[0].as_i128()?, 1_000_000_000_000)?,
            ScaleR::from_ratio_i128(p[1].as_i128()?, 1_000_000_000_000)?,
        );
    }
    let q_norm = norm2_z(&q_vec);
    let mut score_sum = ScaleR::ZERO;
    for v in &clk_rays {
        let p = dot_z(v, &q_vec).abs2().checked_div(q_norm)?;
        score_sum = score_sum + p * p;
    }
    let score = score_sum.checked_div(ScaleR::from_int(3))?;
    let lower_rat = parse_decimal_rational(&gram_res.pure_state_lower_decimal)?;
    let upper_rat = parse_decimal_rational(&score.bounds_decimal().1)?;
    if lower_rat > upper_rat {
        return Err(format!("disk node {prefix} lower > witness upper"));
    }

    let stored_lower = stored.get("lower")?.as_str()?;
    if stored_lower != gram_res.pure_state_lower_decimal {
        return Err(format!(
            "disk node {prefix} lower mismatch: computed {}, stored {stored_lower}",
            gram_res.pure_state_lower_decimal
        ));
    }
    let stored_card_sha = stored.get("gram")?.get("card_sha256")?.as_str()?;
    if stored_card_sha != gram_res.card_sha256 {
        return Err(format!("disk node {prefix} card_sha256 mismatch"));
    }

    Ok((coord, lower_rat, gram_res.card_sha256))
}

fn sqmin(i: i64, j: i64, den: i64) -> BigRational {
    let m = (i * i).max(3 * j * j) + j * j;
    BigRational::new(BigInt::from(m), BigInt::from(den * den))
}

fn disk_capture(
    i: i64,
    j: i64,
    den: i64,
    pts: &HashMap<(BigRational, BigRational), BigRational>,
    cache: &mut HashMap<(i64, i64, i64), Option<(i128, i128)>>,
    limit: usize,
    target: &BigRational,
) -> Option<BigRational> {
    let x = BigRational::new(BigInt::from(i), BigInt::from(den));
    let y = BigRational::new(BigInt::from(j), BigInt::from(den));
    let h = BigRational::new(BigInt::one(), BigInt::from(den));
    let mut min_val: Option<BigRational> = None;
    for (a, b) in [(0, 0), (1, 0), (0, 1), (1, 1)] {
        let cx = if a == 0 { x.clone() } else { &x + &h };
        let cy = if b == 0 { y.clone() } else { &y + &h };
        let v = pts.get(&(cx, cy))?;
        min_val = Some(match min_val {
            None => v.clone(),
            Some(prev) => prev.min(v.clone()),
        });
    }
    let vmin = min_val?;
    let gap = &vmin - target;
    if !gap.is_positive() {
        return None;
    }

    fn pair_search(
        ii: i64,
        jj: i64,
        sd: i64,
        depth: usize,
        limit: usize,
        ax: &BigRational,
        ay: &BigRational,
        cache: &mut HashMap<(i64, i64, i64), Option<(i128, i128)>>,
    ) -> Option<(i128, i128)> {
        let rr = *cache.entry((ii, jj, sd)).or_insert_with(|| {
            let x0 = BigRational::new(BigInt::from(ii), BigInt::from(sd));
            let y0 = BigRational::new(BigInt::from(jj), BigInt::from(sd));
            let side = BigRational::new(BigInt::one(), BigInt::from(sd));
            alpha_curvature(&x0, &y0, &side).ok()
        });
        if let Some((r0, r1)) = rr {
            let q = BigInt::from(BALL_Q);
            if BigRational::new(BigInt::from(r0), q.clone()) < *ax
                && BigRational::new(BigInt::from(r1), q) < *ay
            {
                return Some((r0, r1));
            }
        }
        if depth == limit {
            return None;
        }
        let mut m0 = 0i128;
        let mut m1 = 0i128;
        for (a, b) in [(0, 0), (1, 0), (0, 1), (1, 1)] {
            let (c0, c1) = pair_search(
                2 * ii + a,
                2 * jj + b,
                sd * 2,
                depth + 1,
                limit,
                ax,
                ay,
                cache,
            )?;
            m0 = m0.max(c0);
            m1 = m1.max(c1);
        }
        Some((m0, m1))
    }

    let h2 = &h * &h;
    let budget = (BigRational::from_integer(BigInt::from(8)) * &gap) / &h2;
    let splits = [
        BigRational::new(BigInt::from(2), BigInt::from(3)),
        BigRational::new(BigInt::from(3), BigInt::from(4)),
        BigRational::new(BigInt::from(4), BigInt::from(5)),
        BigRational::new(BigInt::from(1), BigInt::from(2)),
        BigRational::new(BigInt::from(7), BigInt::from(8)),
    ];
    let eight_q = BigInt::from(8i128 * BALL_Q);
    for t in &splits {
        let ax = &budget * t;
        let ay = &budget * (BigRational::one() - t);
        if let Some((r0, r1)) = pair_search(i, j, den, 0, limit, &ax, &ay, cache) {
            let lo = &vmin - BigRational::new(BigInt::from(r0 + r1), eight_q.clone()) * &h2;
            if lo > *target {
                return Some(lo);
            }
        }
    }
    None
}

fn verify_stage_f4_disk(
    archive: &impl ArchiveSource,
    stationary_hi: &BigRational,
    tamper_disk_node_lower: bool,
) -> Result<(usize, usize, usize, BigRational, BigRational), String> {
    let base = "2026-11-30/MUB6-family-floor/search/grid";
    let node_prefix = format!("{base}/nodes/");
    let mut node_folders: Vec<String> = archive
        .entries()
        .iter()
        .filter_map(|e| {
            if e.name.starts_with(&node_prefix) && e.name.ends_with("/gram.json.gz") {
                Some(e.name.trim_end_matches("gram.json.gz").to_string())
            } else {
                None
            }
        })
        .collect();
    node_folders.sort();
    if node_folders.len() != 190 {
        return Err(format!(
            "Stage F4 expected 190 inner-disk nodes, got {}",
            node_folders.len()
        ));
    }

    // Parallel replay of all 190 inner-disk Gram cards!
    let next_n = AtomicUsize::new(0);
    let out_nodes: Vec<
        Mutex<Option<Result<((BigRational, BigRational), BigRational, String), String>>>,
    > = (0..node_folders.len()).map(|_| Mutex::new(None)).collect();
    let workers = worker_count();
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let idx = next_n.fetch_add(1, Ordering::Relaxed);
                if idx >= node_folders.len() {
                    break;
                }
                let res = verify_one_disk_node(archive, &node_folders[idx]);
                *out_nodes[idx].lock().expect("lock") = Some(res);
            });
        }
    });

    let mut verified_pts: HashMap<(BigRational, BigRational), BigRational> =
        HashMap::with_capacity(190);
    let mut card_digests = Vec::with_capacity(190);
    for (idx, slot) in out_nodes.into_iter().enumerate() {
        let (coord, lo, digest) = slot
            .into_inner()
            .expect("unlock")
            .ok_or_else(|| format!("missing disk node {idx}"))??;
        verified_pts.insert(coord, lo);
        card_digests.push(digest);
    }

    // Match against search/grid/index.json and sorted_card_digests_sha256!
    let index_raw = archive.read_member(&format!("{base}/index.json"))?;
    let index_json = parse_json(&index_raw)?;
    let rows = index_json.get("nodes")?.as_array()?;
    if rows.len() != verified_pts.len() {
        return Err("Stage F4 index.json node count mismatch".to_string());
    }
    for row in rows {
        let i = row.get("i")?.as_i64()?;
        let j = row.get("j")?.as_i64()?;
        let den = row.get("den")?.as_i64()?;
        let exp_lo = row.get("lower")?.as_exact_rational()?;
        let coord = (
            BigRational::new(BigInt::from(i), BigInt::from(den)),
            BigRational::new(BigInt::from(j), BigInt::from(den)),
        );
        let got = verified_pts
            .get(&coord)
            .ok_or_else(|| format!("Stage F4 missing index coord {coord:?}"))?;
        if *got != exp_lo {
            return Err(format!("Stage F4 index.json lower mismatch at {coord:?}"));
        }
    }
    card_digests.sort();
    let digests_sha = sha256_hex(card_digests.join("\n").as_bytes());
    if digests_sha != EXPECTED_DISK_SORTED_DIGESTS_SHA256 {
        return Err(format!(
            "Stage F4 sorted_card_digests_sha256 mismatch: {digests_sha}"
        ));
    }

    if tamper_disk_node_lower {
        // Mutate inner node (0, 0) lower bound below TARGET to verify verify_disk fails closed!
        let origin = (BigRational::zero(), BigRational::zero());
        verified_pts.insert(
            origin,
            BigRational::new(BigInt::from(17), BigInt::from(100)),
        );
    }

    let (proved, unresolved, radius_sq, uniform_disk_lower) =
        run_verify_disk_partition(&verified_pts, stationary_hi)?;

    Ok((
        verified_pts.len(),
        proved,
        unresolved,
        radius_sq,
        uniform_disk_lower,
    ))
}

/// Execute the exact `verify_disk` depth-3 coarse/fine partition over a map of verified
/// inner-disk vertices. Shared by Stage F4 and negative mutation controls.
pub(crate) fn run_verify_disk_partition(
    verified_pts: &HashMap<(BigRational, BigRational), BigRational>,
    stationary_hi: &BigRational,
) -> Result<(usize, usize, BigRational, BigRational), String> {
    let active = |i: i64, j: i64| -> bool { 3 * j * j < (i + 1) * (i + 1) };
    let mut parents = Vec::new();
    for i in 0..16i64 {
        for j in 0..16i64 {
            if active(i, j) {
                parents.push((i, j));
            }
        }
    }

    let target = strict_target();
    let workers = worker_count();
    let next_p = AtomicUsize::new(0);
    let cell_batches: Vec<Mutex<Vec<(BigRational, Option<BigRational>)>>> =
        (0..parents.len()).map(|_| Mutex::new(Vec::new())).collect();

    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let idx = next_p.fetch_add(1, Ordering::Relaxed);
                if idx >= parents.len() {
                    break;
                }
                let (i, j) = parents[idx];
                let mut cache = HashMap::new();
                let mut out = Vec::new();
                if let Some(lo) = disk_capture(i, j, 16, verified_pts, &mut cache, 3, &target) {
                    out.push((sqmin(i, j, 16), Some(lo)));
                } else {
                    for (a, b) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
                        let k = 2 * i + a;
                        let l = 2 * j + b;
                        if active(k, l) {
                            let res = disk_capture(k, l, 32, verified_pts, &mut cache, 3, &target);
                            out.push((sqmin(k, l, 32), res));
                        }
                    }
                }
                *cell_batches[idx].lock().expect("lock") = out;
            });
        }
    });

    let mut good: Vec<(BigRational, BigRational)> = Vec::new();
    let mut bad_r2: Vec<BigRational> = Vec::new();
    for slot in cell_batches {
        for (r2, res) in slot.into_inner().expect("unlock") {
            match res {
                Some(lo) => good.push((r2, lo)),
                None => bad_r2.push(r2),
            }
        }
    }
    let mut radius_sq = BigRational::one();
    for r2 in &bad_r2 {
        if *r2 < radius_sq {
            radius_sq = r2.clone();
        }
    }
    let expected_r2 = BigRational::new(BigInt::from(49), BigInt::from(64));
    if radius_sq != expected_r2 {
        return Err(format!(
            "Stage F4 disk radius_squared {radius_sq} != 49/64 (proved={}, unresolved={})",
            good.len(),
            bad_r2.len()
        ));
    }
    let mut disk_lower: Option<BigRational> = None;
    for (r2, lo) in &good {
        if *r2 < radius_sq {
            disk_lower = Some(match disk_lower {
                None => lo.clone(),
                Some(prev) => prev.min(lo.clone()),
            });
        }
    }
    let uniform_disk_lower = disk_lower.ok_or("Stage F4 no proved cells inside disk")?;
    if uniform_disk_lower <= *stationary_hi {
        return Err("Stage F4 uniform_closed_disk_lower <= stationary_hi".to_string());
    }

    Ok((good.len(), bad_r2.len(), radius_sq, uniform_disk_lower))
}

// ---------------------------------------------------------------------------
// Stage F5: Centered Local Caps (`centered_caps.py`, uniform integer weights)
// ---------------------------------------------------------------------------

fn marked_seeds(narrow: &LocalStationaryBox) -> Result<([[ScaleZ; 6]; 4], ScaleR), String> {
    let axes = [0usize, 1, 3, 4, 5];
    let mut v = [ScaleZ::ZERO; 6];
    for (ai, &idx) in axes.iter().enumerate() {
        let re = ScaleR::from_raw(
            narrow.center[2 * ai].lo.sub_val(narrow.rad),
            narrow.center[2 * ai].hi.add_val(narrow.rad),
        );
        let im = ScaleR::from_raw(
            narrow.center[2 * ai + 1].lo.sub_val(narrow.rad),
            narrow.center[2 * ai + 1].hi.add_val(narrow.rad),
        );
        v[idx] = ScaleZ::new(re, im);
    }
    v[2] = ScaleZ::ONE;
    let norm = dot_z(&v, &v).r.sqrt()?;
    for slot in &mut v {
        *slot = slot.checked_div_real(norm)?;
    }
    let swap = |a: &[ScaleZ; 6]| -> [ScaleZ; 6] { [a[0], a[2], a[1], a[5], a[4], a[3]] };
    let partner = |a: &[ScaleZ; 6]| -> [ScaleZ; 6] {
        [
            -a[4].conj(),
            -a[3].conj(),
            -a[5].conj(),
            a[1].conj(),
            a[0].conj(),
            a[2].conj(),
        ]
    };
    let mark = |a: &[ScaleZ; 6]| -> [ScaleZ; 6] { [a[0], a[1], a[2], a[4], a[5], a[3]] };
    let sv = swap(&v);
    Ok((
        [mark(&v), mark(&partner(&v)), mark(&sv), mark(&partner(&sv))],
        narrow.agreement,
    ))
}

fn centered_caps_matrices(
    rows: &[[Jet3; 6]],
    w: &[ScaleZ; 6],
    energy: ScaleR,
    radius: &BigRational,
    width: &BigRational,
) -> Result<[Vec<Vec<ScaleR>>; 3], String> {
    let mut all_m = [
        vec![vec![ScaleR::ZERO; 14]; 14],
        vec![vec![ScaleR::ZERO; 14]; 14],
        vec![vec![ScaleR::ZERO; 14]; 14],
    ];
    let add_entry = |mats: &mut [Vec<Vec<ScaleR>>; 3],
                     i: usize,
                     j: usize,
                     z: Jet3,
                     a: usize,
                     b: usize,
                     fac: i128,
                     den: i128|
     -> Result<(), String> {
        let fac_r = ScaleR::from_int(fac);
        let den_r = ScaleR::from_int(den);
        for (m_idx, (c, d)) in [(0usize, 0usize), (1, 0), (0, 1)].iter().enumerate() {
            let term = (z.derivative(a + *c, b + *d) * fac_r).checked_div(den_r)?;
            mats[m_idx][i][j] = mats[m_idx][i][j] + term;
        }
        Ok(())
    };

    let three = ScaleR::from_int(3);
    let mut e_box = ScaleR::ZERO;
    for ray in rows {
        let mut f = [Jet3::ZERO; 6];
        let mut a = Jet3::ZERO;
        for k in 0..6 {
            f[k] = ray[k].conj();
            a = a + f[k].scale(w[k]);
        }
        let m = (a * a.conj()).re();
        e_box = e_box + (m.v[0].r * m.v[0].r).checked_div(three)?;
        let mut b = [Jet3::ZERO; 12];
        let mut ab = [Jet3::ZERO; 12];
        let ac = a.conj();
        for k in 0..6 {
            b[2 * k] = f[k];
            b[2 * k + 1] = f[k].scale(ScaleZ::IMAG);
            ab[2 * k] = (ac * b[2 * k]).re();
            ab[2 * k + 1] = (ac * b[2 * k + 1]).re();
        }
        for i in 0..12 {
            let bi_c = b[i].conj();
            for j in 0..=i {
                let coeff = (m * (bi_c * b[j]).re()).scale(ScaleZ::from_int(2, 0))
                    + (ab[i] * ab[j]).scale(ScaleZ::from_int(4, 0));
                add_entry(&mut all_m, i, j, coeff, 0, 0, 1, 3)?;
            }
            let coeff = m * ab[i];
            add_entry(&mut all_m, 12, i, coeff, 1, 0, 2, 3)?;
            add_entry(&mut all_m, 13, i, coeff, 0, 1, 2, 3)?;
        }
        let pp = m * m;
        add_entry(&mut all_m, 12, 12, pp, 2, 0, 1, 6)?;
        add_entry(&mut all_m, 13, 12, pp, 1, 1, 1, 6)?;
        add_entry(&mut all_m, 13, 13, pp, 0, 2, 1, 6)?;
    }

    let lim_172 = parse_decimal_rational("0.172")?;
    let lim_172_r = ScaleR::from_rational(&lim_172)?;
    if e_box.hi >= lim_172_r.lo {
        let p0 = &all_m[0];
        let d2 = p0[12][12].max_abs().to_bigint()
            + BigInt::from(2u32) * p0[13][12].max_abs().to_bigint()
            + p0[13][13].max_abs().to_bigint();
        let bound = energy.hi_rational() + width * width * BigRational::new(d2, scale_bigint());
        if bound >= lim_172 {
            return Err("centered_caps Ebox Taylor remainder >= 0.172".to_string());
        }
    }

    let mut wp = [ScaleZ::ZERO; 12];
    for k in 0..6 {
        let wc = w[k].conj();
        wp[2 * k] = wc;
        wp[2 * k + 1] = wc * ScaleZ::IMAG;
    }
    let r_96 = parse_decimal_rational("0.96")?;
    let r_171 = parse_decimal_rational("0.171")?;
    let r_206 = parse_decimal_rational("0.206")?;
    let sixth = BigRational::new(BigInt::one(), BigInt::from(6));
    let five_18 = BigRational::new(BigInt::from(5), BigInt::from(18));
    let c_diff = &r_206 - &sixth;
    if &c_diff * &c_diff <= (&lim_172 - &sixth) * &five_18
        || &r_96 * &r_96 <= BigRational::from_integer(BigInt::from(16)) * &r_206 * &five_18
    {
        return Err("centered_caps cubic/quartic remainder constant check failed".to_string());
    }
    let shift_q = &r_96 * radius + (&r_171 - &sixth) * radius * radius;
    let shift = ScaleR::from_rational(&shift_q)?;
    let two = ScaleR::from_int(2);
    for i in 0..12 {
        for j in 0..=i {
            let mut val = all_m[0][i][j] + (wp[i].conj() * wp[j]).r;
            if i == j {
                val = val - two * energy - shift;
            }
            all_m[0][i][j] = val;
        }
    }
    for mat in &mut all_m {
        for i in 0..14 {
            for j in 0..i {
                mat[j][i] = mat[i][j];
            }
        }
    }
    Ok(all_m)
}

/// Zero-float, zero-eigensolver positive-definiteness check using exact uniform integer
/// weights `[1; 14]` (`mid - row_rad_sum * I`) + `pd_pivots`.
fn verify_stage_f5_centered_caps(narrow: &LocalStationaryBox) -> Result<(), String> {
    let width = near_halfwidth_rat(); // 1/5000
    let radius = BigRational::new(BigInt::from(101), BigInt::from(10_000));
    let cut = ScaleR::from_rational_pair(&(-&width), &width)?;
    let (seeds, e_val) = marked_seeds(narrow)?;
    let center = centered_caps_frames(ScaleR::ZERO, ScaleR::ZERO)?;
    let full = centered_caps_frames(cut, cut)?;

    for (s_idx, seed) in seeds.iter().enumerate() {
        let m0 = centered_caps_matrices(&center, seed, e_val, &radius, &BigRational::zero())?;
        let m_full = centered_caps_matrices(&full, seed, e_val, &radius, &width)?;
        let mut mat = vec![vec![ScaleR::ZERO; 14]; 14];
        for i in 0..14 {
            for j in 0..14 {
                mat[i][j] = m0[0][i][j] + cut * m_full[1][i][j] + cut * m_full[2][i][j];
            }
        }
        // Uniform integer weights [1; 14]
        let mut lower = vec![vec![ScaleR::ZERO; 14]; 14];
        for i in 0..14 {
            let mut loss = U256::ZERO;
            for j in 0..14 {
                let mid_ij = mat[i][j].exact_mid();
                lower[i][j] = mid_ij;
                let d1 = mat[i][j].lo.sub_val(mid_ij.lo).abs_u256();
                let d2 = mat[i][j].hi.sub_val(mid_ij.lo).abs_u256();
                loss = loss.add_unchecked(d1.max(d2));
            }
            let loss_i = I256::from_u256(loss);
            lower[i][i] = lower[i][i] - ScaleR::from_raw(loss_i, loss_i);
        }
        let pivs = pd_pivots(&lower).map_err(|err| {
            format!("Stage F5 centered_caps uniform-weight pd_pivots failed on seed {s_idx}: {err}")
        })?;
        if pivs.len() != 14 {
            return Err("Stage F5 expected 14 positive pivots".to_string());
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Stages F6 & F7: Near-Square Signed Exterior (`replay_5000`) & Cap Join
// ---------------------------------------------------------------------------

pub(crate) fn verify_stage_f6_and_f7(
    archive: &impl ArchiveSource,
    narrow: &LocalStationaryBox,
    tamper_localizer_cap_center: bool,
) -> Result<(BigRational, usize, usize), String> {
    let loc_raw =
        archive.read_member("2026-11-30/MUB6-alpha1-global/search/exterior/localizer.json")?;
    let mut cfg = parse_and_check_localizer(&loc_raw)?;
    if cfg.radius != (1, 100) || cfg.epsilon != (1, 1000) {
        return Err("Stage F6/F7 unexpected localizer radius or epsilon".to_string());
    }

    // Precompute the 4 localizer cell exact coefficient maps once!
    let loc_cells: Vec<(HashMap<(MonoKey, MonoKey), (BigInt, BigInt)>, BigInt)> = (0..4)
        .map(|c| localizer_exact_coefficients(&cfg, c))
        .collect();

    // Stage F6: Replay all 16 n5000_{i}_{j}_{c}.json.gz cards in parallel!
    let mut tasks = Vec::with_capacity(16);
    for i in [-1i64, 1i64] {
        for j in [-1i64, 1i64] {
            for c in 0..4usize {
                tasks.push((i, j, c));
            }
        }
    }
    let next_t = AtomicUsize::new(0);
    let card_lowers: Vec<Mutex<Option<Result<BigRational, String>>>> =
        (0..16).map(|_| Mutex::new(None)).collect();
    let workers = worker_count();
    let mult_12 = ScaleZ::from_int(12, 0);

    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let idx = next_t.fetch_add(1, Ordering::Relaxed);
                if idx >= 16 {
                    break;
                }
                let (i, j, c) = tasks[idx];
                let res = (|| -> Result<BigRational, String> {
                    let u = BigRational::new(BigInt::from(i), BigInt::from(5000));
                    let v = BigRational::new(BigInt::from(j), BigInt::from(5000));
                    let (pp, mm, _) = point_coordinates(&u, &v)?;
                    let rays_raw = family_basis_build(&pp, &mm)?;
                    // Pull into original alpha=1 state gauge: w[:3] + [w[5], w[3], w[4]]
                    let mut gauged = [[ScaleZ::ZERO; 6]; 18];
                    for r in 0..18 {
                        let w = rays_raw[r];
                        gauged[r] = [w[0], w[1], w[2], w[5], w[3], w[4]];
                    }
                    let clk_vec = clock_transform(&gauged)?;
                    let clk_rays: [[ScaleZ; 6]; 18] = clk_vec
                        .try_into()
                        .map_err(|_| "n5000 clock len mismatch".to_string())?;
                    let path = format!(
                        "2026-11-30/MUB6-family-floor/chart/near-exterior/n5000_{i}_{j}_{c}.json.gz"
                    );
                    let raw_gz = archive.read_member(&path)?;
                    let (ref loc_map, ref loc_den) = loc_cells[c];
                    let res = verify_gram_gz_bytes(
                        &raw_gz,
                        &clk_rays,
                        Some(|coeff: &mut HashMap<(MonoKey, MonoKey), ScaleZ>| {
                            for (&pq, (x, y)) in loc_map {
                                let z = ScaleZ::new(
                                    ScaleR::from_ratio_bigint(x, loc_den)?,
                                    ScaleR::from_ratio_bigint(y, loc_den)?,
                                );
                                let e = coeff.entry(pq).or_insert(ScaleZ::ZERO);
                                *e = *e + mult_12 * z;
                            }
                            Ok(())
                        }),
                        0,
                    )?;
                    Ok(parse_decimal_rational(&res.pure_state_lower_decimal)?)
                })();
                *card_lowers[idx].lock().expect("lock") = Some(res);
            });
        }
    });

    let mut min_card_lower: Option<BigRational> = None;
    for (idx, slot) in card_lowers.into_iter().enumerate() {
        let lo = slot
            .into_inner()
            .expect("unlock")
            .ok_or_else(|| format!("missing Stage F6 card {idx}"))??;
        min_card_lower = Some(match min_card_lower {
            None => lo,
            Some(prev) => prev.min(lo),
        });
    }
    let h = near_halfwidth_rat(); // 1/5000
    let two_h = BigRational::new(BigInt::one(), BigInt::from(2500));
    let neg_h = -&h;
    let sec = enclosure_rows(&neg_h, &neg_h, &two_h).map_err(String::from)?;
    let interp_err = BigRational::new(BigInt::from(sec.0 + sec.1), BigInt::from(8i128 * BALL_Q))
        * &two_h
        * &two_h;
    let near_exterior_lower = min_card_lower.unwrap() - &interp_err;
    if near_exterior_lower <= strict_target()
        || near_exterior_lower <= narrow.agreement.hi_rational()
    {
        return Err(format!(
            "Stage F6 near_exterior_lower {near_exterior_lower} <= STRICT/stationary_hi"
        ));
    }

    // Stage F7: Endpoint 12-ray cap join (`join_caps.py` + `replay_5000.py:join_caps`)
    if tamper_localizer_cap_center {
        cfg.rows[0].clock_ray[0].0 += 100_000_000;
    }
    let (centers, _energy) = marked_seeds(narrow)?;
    let rt = omega_roots()?;
    let rt3 = ScaleR::from_int(3).sqrt()?;
    let mut shifted: Vec<(usize, usize, [ScaleZ; 6])> = Vec::with_capacity(12);
    for (i, y) in centers.iter().enumerate() {
        let mut yy = *y;
        for k in 0..3 {
            let old = [yy[0], yy[1], yy[2], yy[5], yy[3], yy[4]];
            let mut f = [ScaleZ::ZERO; 6];
            for h_b in 0..2 {
                for m in 0..3 {
                    let mut acc = ScaleZ::ZERO;
                    for j in 0..3 {
                        let idx = (3 - (m * j) % 3) % 3;
                        acc = acc + old[3 * h_b + j] * rt[idx];
                    }
                    f[3 * h_b + m] = acc.checked_div_real(rt3)?;
                }
            }
            shifted.push((i, k, f));
            yy = [yy[2], yy[0], yy[1], yy[5], yy[3], yy[4]];
        }
    }

    let q_r = ScaleR::from_int(cfg.q_scale);
    let tol_1e14 = ScaleR::from_ratio_i128(1, 100_000_000_000_000)?;
    let mut matches: Vec<(usize, usize)> = Vec::with_capacity(12);
    for row in &cfg.rows {
        let mut c = [ScaleZ::ZERO; 6];
        for i in 0..6 {
            c[i] =
                ScaleZ::from_int(row.clock_ray[i].0, row.clock_ray[i].1).checked_div_real(q_r)?;
        }
        let cc = dot_z(&c, &c).r;
        let mut found = Vec::new();
        for &(i, k, ref f) in &shifted {
            let d = ScaleR::ONE - dot_z(&c, f).abs2().checked_div(cc * dot_z(f, f).r)?;
            if d.hi < tol_1e14.lo {
                found.push((i, k));
            }
        }
        if found.len() != 1 {
            return Err(format!(
                "Stage F7 join_caps expected unique match, found {}",
                found.len()
            ));
        }
        matches.push(found[0]);
    }
    matches.sort_unstable();
    let expected_matches: Vec<(usize, usize)> =
        (0..4).flat_map(|i| (0..3).map(move |k| (i, k))).collect();
    if matches != expected_matches {
        return Err("Stage F7 join_caps 12-ray bijection mismatch".to_string());
    }

    let rcap = BigRational::new(BigInt::from(101), BigInt::from(10_000));
    let d_proj = BigRational::new(BigInt::one(), BigInt::from(100))
        + BigRational::new(BigInt::one(), BigInt::from(10_000_000));
    if &d_proj * &d_proj / (BigRational::one() - &d_proj * &d_proj) >= &rcap * &rcap {
        return Err("Stage F7 inner cap does not contain outer rational cap".to_string());
    }

    // 90 = 5 x 18 basis column controls (< 10^-41)
    let tol41 = I256::from_bigint(&(scale_bigint() / BigInt::from(10u32).pow(41)))?;
    let mut controls = 0usize;
    let zero_q = BigRational::zero();
    for (u, v) in [
        (&zero_q, &zero_q),
        (&h, &neg_h),
        (&neg_h, &h),
        (&h, &h),
        (&neg_h, &neg_h),
    ] {
        let frames_b = centered_caps_frames(ScaleR::from_rational(u)?, ScaleR::from_rational(v)?)?;
        let (pp, mm, _) = point_coordinates(u, v)?;
        let reference = family_basis_build(&pp, &mm)?;
        for r in 0..18 {
            for c in 0..6 {
                let err_r = reference[r][c].r - frames_b[r][c].v[0].r;
                let err_i = reference[r][c].i - frames_b[r][c].v[0].i;
                if !err_r.contains_zero()
                    || err_r.hi.sub_val(err_r.lo) >= tol41
                    || !err_i.contains_zero()
                    || err_i.hi.sub_val(err_i.lo) >= tol41
                {
                    return Err("Stage F7 basis column control exceeded 10^-41".to_string());
                }
            }
            controls += 1;
        }
    }
    if controls != 90 {
        return Err(format!(
            "Stage F7 expected 90 basis controls, got {controls}"
        ));
    }

    // Also run replay_5000::join_caps 36 clock-translate verification!
    let mut ref_marked: Vec<[ScaleZ; 6]> = Vec::with_capacity(12);
    for seed in &centers {
        for k in 0..3 {
            let mut rot = [ScaleZ::ZERO; 6];
            for b in 0..2 {
                for j in 0..3 {
                    rot[3 * b + j] = seed[3 * b + (j + 3 - k) % 3];
                }
            }
            ref_marked.push(rot);
        }
    }
    let delta_r = ScaleR::from_ratio_i128(1, 10_000_000)?;
    let fid_min = ScaleR::ONE - delta_r * delta_r;
    let mut assigned = BTreeSet::new();
    for row in &cfg.rows {
        let mut u_v = [ScaleZ::ZERO; 6];
        for i in 0..6 {
            u_v[i] = ScaleZ::from_int(row.clock_ray[i].0, row.clock_ray[i].1);
        }
        let n_u = dot_z(&u_v, &u_v).r;
        for shift in 0..3 {
            let mut freq = [ScaleZ::ZERO; 6];
            for j in 0..6 {
                let p_idx = (j * shift + if j >= 3 { j % 3 } else { 0 }) % 3;
                freq[j] = u_v[j] * rt[p_idx];
            }
            let mut x = [ScaleZ::ZERO; 6];
            for b in 0..2 {
                for j in 0..3 {
                    let mut acc = ScaleZ::ZERO;
                    for k in 0..3 {
                        acc = acc + freq[3 * b + k] * rt[(j * k) % 3];
                    }
                    x[3 * b + j] = acc.checked_div_real(rt3)?;
                }
            }
            let mut choices = Vec::new();
            for (idx, rv) in ref_marked.iter().enumerate() {
                let fid = dot_z(&x, rv).abs2().checked_div(n_u * dot_z(rv, rv).r)?;
                if fid.lo > fid_min.hi {
                    choices.push(idx);
                }
            }
            if choices.len() != 1 {
                return Err(format!(
                    "Stage F7 replay_5000 translate match count {} != 1",
                    choices.len()
                ));
            }
            assigned.insert(choices[0]);
        }
    }
    if assigned.len() != 12 {
        return Err("Stage F7 replay_5000 did not cover all 12 marked seeds".to_string());
    }

    let _ = add_localizer_exact; // keep helper cleanly linked
    Ok((near_exterior_lower, 12, controls))
}

// ---------------------------------------------------------------------------
// Stage F8: 10-Level Marked-Chart Refinement Chain (`outer-128..outer-65536`)
// ---------------------------------------------------------------------------

/// Exact Gaussian-integer check of the origin gauge transfer `D_0 = diag(I, T^{-1})`.
/// Matches `verify_refinements.py::bind_origin` with ZERO floating point.
fn verify_origin_gauge_transfer() -> Result<(), String> {
    const A: [(i32, i32); 3] = [(1, 0), (1, 0), (0, -1)];
    const C: [(i32, i32); 3] = [(1, 0), (1, 0), (-1, 0)];
    const CM: [(i32, i32); 3] = [(1, 0), (-1, 0), (1, 0)];
    for j in 0..3 {
        if CM[j] != C[(j + 1) % 3] {
            return Err("bind_origin C shift check failed".to_string());
        }
    }
    let build_h = |c: [(i32, i32); 3]| -> [[(i32, i32); 6]; 6] {
        let mut m = [[(0, 0); 6]; 6];
        for i in 0..6 {
            for j in 0..6 {
                m[i][j] = if i < 3 {
                    let idx = (j + 6 - i) % 3;
                    if j < 3 {
                        A[idx]
                    } else {
                        c[idx]
                    }
                } else {
                    let idx = (i + 6 - j) % 3;
                    if j < 3 {
                        let (r, im) = c[idx];
                        (r, -im)
                    } else {
                        let (r, im) = A[idx];
                        (-r, im)
                    }
                };
            }
        }
        m
    };
    let order = [0usize, 1, 2, 4, 5, 3];
    let old = build_h(C);
    let m_new = build_h(CM);
    for i in 0..6 {
        for j in 0..6 {
            if m_new[i][j] != old[order[i]][order[j]] {
                return Err("bind_origin H gauge permutation identity failed".to_string());
            }
        }
    }
    for i in 0..3 {
        for k in 0..3 {
            if (order[3 + i] * k + 9 - (i * k + k)) % 3 != 0 {
                return Err("bind_origin K Fourier phase check failed".to_string());
            }
        }
    }
    Ok(())
}

type Cell = (i64, i64, i64);

fn cell_xy(c: Cell) -> (BigRational, BigRational, BigRational) {
    (
        BigRational::new(BigInt::from(c.0), BigInt::from(c.2)),
        BigRational::new(BigInt::from(c.1), BigInt::from(c.2)),
        BigRational::new(BigInt::one(), BigInt::from(c.2)),
    )
}

fn cell_kids(c: Cell) -> [Cell; 4] {
    let (i, j, d) = c;
    [
        (2 * i, 2 * j, 2 * d),
        (2 * i, 2 * j + 1, 2 * d),
        (2 * i + 1, 2 * j, 2 * d),
        (2 * i + 1, 2 * j + 1, 2 * d),
    ]
}

fn cell_vertices(c: Cell) -> [(BigRational, BigRational); 4] {
    let (x, y, h) = cell_xy(c);
    [
        (x.clone(), y.clone()),
        (x.clone(), &y + &h),
        (&x + &h, y.clone()),
        (&x + &h, &y + &h),
    ]
}

fn outer_remove_uncached(c: Cell) -> bool {
    let (u, v, h) = cell_xy(c);
    let u_hi = BigRational::new(BigInt::from(30), BigInt::from(256));
    let u_lo = BigRational::new(BigInt::from(-65), BigInt::from(256));
    let v_lo = BigRational::new(BigInt::from(-69), BigInt::from(256));
    if u >= u_hi || v >= u_hi || &u + &h <= u_lo || &v + &h <= v_lo {
        return true;
    }
    let min_rad = BigRational::new(BigInt::from(7), BigInt::from(8));
    classify_impossible(&u, &v, &h, Some(&min_rad)).unwrap_or(false)
}

fn outer_remove_cached(c: Cell, cache: &mut HashMap<Cell, bool>) -> bool {
    if let Some(&v) = cache.get(&c) {
        return v;
    }
    let v = outer_remove_uncached(c);
    cache.insert(c, v);
    v
}

fn cell_inside_near(c: Cell) -> bool {
    let near = near_halfwidth_rat();
    let max_num =
        c.0.abs()
            .max(c.1.abs())
            .max((c.0 + 1).abs())
            .max((c.1 + 1).abs());
    BigRational::new(BigInt::from(max_num), BigInt::from(c.2)) <= near
}

struct OuterRow {
    cell: Cell,
    vertex_min: Option<BigRational>,
    lower: BigRational,
    derivatives: [i128; 2],
    derivative_depth: Option<usize>,
}

struct OuterDoc {
    max_denominator: i64,
    target: BigRational,
    prior: Option<String>,
    prior_sha256: Option<String>,
    prior_accepted_lower: Option<BigRational>,
    outer_certified_lower: BigRational,
    masked_count: Option<usize>,
    masked_squares: Vec<Cell>,
    certified_squares: Vec<OuterRow>,
    unresolved: Vec<OuterRow>,
    verified_vertices: Option<usize>,
    new_level_vertices: Option<usize>,
}

fn parse_outer_row(item: &crate::archive_io::JsonValue) -> Result<OuterRow, String> {
    let obj = item.as_object()?;
    let ca = item.get("cell")?.as_array()?;
    let cell = (ca[0].as_i64()?, ca[1].as_i64()?, ca[2].as_i64()?);
    let vertex_min = match obj.get("vertex_min") {
        Some(v) => Some(v.as_exact_rational()?),
        None => None,
    };
    let lower = item.get("lower")?.as_exact_rational()?;
    let da = item.get("derivatives")?.as_array()?;
    let derivatives = [da[0].as_i128()?, da[1].as_i128()?];
    let derivative_depth = match obj.get("derivative_depth") {
        Some(v) => Some(v.as_usize()?),
        None => None,
    };
    Ok(OuterRow {
        cell,
        vertex_min,
        lower,
        derivatives,
        derivative_depth,
    })
}

fn parse_outer_doc(raw: &[u8]) -> Result<OuterDoc, String> {
    let json = parse_json(raw)?;
    let obj = json.as_object()?;
    let max_denominator = json.get("max_denominator")?.as_i64()?;
    let target = json.get("target")?.as_exact_rational()?;
    let prior = obj
        .get("prior")
        .and_then(|v| v.as_str().ok())
        .map(|s| s.to_string());
    let prior_sha256 = obj
        .get("prior_sha256")
        .and_then(|v| v.as_str().ok())
        .map(|s| s.to_string());
    let prior_accepted_lower = match obj.get("prior_accepted_lower") {
        None | Some(crate::archive_io::JsonValue::Null) => None,
        Some(v) => Some(v.as_exact_rational()?),
    };
    let outer_certified_lower = json.get("outer_certified_lower")?.as_exact_rational()?;

    let mut masked_count = None;
    let mut masked_squares = Vec::new();
    if let Some(ms) = obj.get("masked_squares") {
        match ms {
            crate::archive_io::JsonValue::Number(_) => {
                masked_count = Some(ms.as_usize()?);
            }
            crate::archive_io::JsonValue::Array(arr) => {
                masked_squares.reserve(arr.len());
                for item in arr {
                    let ca = item.as_array()?;
                    masked_squares.push((ca[0].as_i64()?, ca[1].as_i64()?, ca[2].as_i64()?));
                }
            }
            _ => return Err("unexpected masked_squares JSON type".to_string()),
        }
    }

    let cert_arr = json.get("certified_squares")?.as_array()?;
    let mut certified_squares = Vec::with_capacity(cert_arr.len());
    for item in cert_arr {
        certified_squares.push(parse_outer_row(item)?);
    }
    let unres_arr = json.get("unresolved_at_requested_target")?.as_array()?;
    let mut unresolved = Vec::with_capacity(unres_arr.len());
    for item in unres_arr {
        unresolved.push(parse_outer_row(item)?);
    }
    let verified_vertices = match obj.get("verified_vertices") {
        Some(v) => Some(v.as_usize()?),
        None => None,
    };
    let new_level_vertices = match obj.get("new_level_vertices") {
        Some(v) => Some(v.as_usize()?),
        None => None,
    };

    Ok(OuterDoc {
        max_denominator,
        target,
        prior,
        prior_sha256,
        prior_accepted_lower,
        outer_certified_lower,
        masked_count,
        masked_squares,
        certified_squares,
        unresolved,
        verified_vertices,
        new_level_vertices,
    })
}

/// Stream-verify a batch of distinct `(u, v)` vertices in parallel from the archive,
/// dropping each decompressed `factor.json.gz` immediately after verifying!
pub(crate) fn verify_chart_vertices_batch(
    archive: &impl ArchiveSource,
    todo: &[(BigRational, BigRational)],
    perturb_first: Option<(usize, usize, i128)>,
) -> Result<Vec<((BigRational, BigRational), BigRational, String)>, String> {
    if todo.is_empty() {
        return Ok(Vec::new());
    }
    let next_v = AtomicUsize::new(0);
    let out_slots: Vec<
        Mutex<Option<Result<((BigRational, BigRational), BigRational, String), String>>>,
    > = (0..todo.len()).map(|_| Mutex::new(None)).collect();
    let workers = worker_count();
    let v_base = "2026-11-30/MUB6-family-floor/chart/vertices";

    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let idx = next_v.fetch_add(1, Ordering::Relaxed);
                if idx >= todo.len() {
                    break;
                }
                let (ref u, ref v) = todo[idx];
                let res =
                    (|| -> Result<((BigRational, BigRational), BigRational, String), String> {
                        let folder = format_vertex_folder(u, v);
                        let fac_path = format!("{v_base}/{folder}/factor.json.gz");
                        let rec_path = format!("{v_base}/{folder}/receipt.json");
                        let fac_raw = archive.read_member(&fac_path)?;
                        let rec_raw = archive.read_member(&rec_path)?;
                        let saved = parse_json(&rec_raw)?;
                        let saved_lower = saved.get("lower")?.as_exact_rational()?;
                        let saved_card = saved.get("card")?.as_str()?;

                        let perturb = if idx == 0 { perturb_first } else { None };
                        let fresh = replay_factor_gz_bytes(&fac_raw, exact_clock, perturb)?;
                        if fresh.uv[0] != *u || fresh.uv[1] != *v {
                            return Err(format!("vertex {folder} uv mismatch"));
                        }
                        if fresh.card_sha256 != saved_card {
                            return Err(format!("vertex {folder} factor.json.gz sha256 mismatch"));
                        }
                        if fresh.lower != saved_lower {
                            return Err(format!(
                                "vertex {folder} replayed lower {} != stored receipt {}",
                                fresh.lower, saved_lower
                            ));
                        }
                        Ok(((u.clone(), v.clone()), fresh.lower, fresh.card_sha256))
                    })();
                *out_slots[idx].lock().expect("lock") = Some(res);
            });
        }
    });

    let mut verified = Vec::with_capacity(todo.len());
    for (idx, slot) in out_slots.into_iter().enumerate() {
        verified.push(
            slot.into_inner()
                .expect("unlock")
                .ok_or_else(|| format!("missing vertex result {idx}"))??,
        );
    }
    Ok(verified)
}

fn verify_stage_f8_refinement_chain(
    archive: &impl ArchiveSource,
    origin_floor: &BigRational,
    mutations: &MinimumMutations,
) -> Result<(usize, usize, usize, BigRational, BigRational), String> {
    verify_origin_gauge_transfer()?;
    let strict = strict_target();
    let chart_dir = "2026-11-30/MUB6-family-floor/chart";
    let eight_q = BigInt::from(8i128 * BALL_Q);
    let workers = worker_count();

    // --- Base Level: outer-128.json (`audit_chart_cover.py`) ---
    let base_name = "outer-128.json";
    let base_raw = archive.read_member(&format!("{chart_dir}/{base_name}"))?;
    let mut prev_sha = sha256_hex(&base_raw);
    let base_doc = parse_outer_doc(&base_raw)?;

    let mut base_rows: BTreeMap<Cell, &OuterRow> = BTreeMap::new();
    for r in base_doc
        .certified_squares
        .iter()
        .chain(base_doc.unresolved.iter())
    {
        if base_rows.insert(r.cell, r).is_some() {
            return Err(format!("outer-128 duplicate cell {:?}", r.cell));
        }
    }

    let mut remove_cache: HashMap<Cell, bool> = HashMap::with_capacity(4096);
    let mut remaining: BTreeSet<Cell> = base_rows.keys().copied().collect();
    let mut skipped_cnt = 0usize;
    let mut base_points: BTreeSet<(BigRational, BigRational)> = BTreeSet::new();
    let mut stack: Vec<Cell> = Vec::with_capacity(256);
    for i in -9..4i64 {
        for j in -9..4i64 {
            stack.push((i, j, 32));
        }
    }
    while let Some(c) = stack.pop() {
        let kids = cell_kids(c);
        if outer_remove_cached(c, &mut remove_cache)
            || kids
                .iter()
                .all(|&k| outer_remove_cached(k, &mut remove_cache))
        {
            skipped_cnt += 1;
            continue;
        }
        for v in cell_vertices(c) {
            base_points.insert(v);
        }
        if remaining.remove(&c) {
            continue;
        }
        if c.2 >= base_doc.max_denominator {
            return Err(format!("outer-128 uncovered cell {c:?}"));
        }
        for k in kids {
            stack.push(k);
        }
    }
    if !remaining.is_empty()
        || Some(skipped_cnt) != base_doc.masked_count
        || Some(base_points.len()) != base_doc.verified_vertices
    {
        return Err(format!(
            "outer-128 partition mismatch: remaining={}, skipped={}, points={}",
            remaining.len(),
            skipped_cnt,
            base_points.len()
        ));
    }

    let base_todo: Vec<(BigRational, BigRational)> = base_points.into_iter().collect();
    let base_checked =
        verify_chart_vertices_batch(archive, &base_todo, mutations.perturb_first_chart_factor)?;
    let mut known: HashMap<(BigRational, BigRational), (BigRational, String)> =
        HashMap::with_capacity(3200);
    for (pt, lo, dig) in base_checked {
        known.insert(pt, (lo, dig));
    }

    // Parallel derivative & leaf lower check for outer-128.json
    let base_row_list: Vec<&OuterRow> = base_rows.values().copied().collect();
    let next_b = AtomicUsize::new(0);
    let base_lowers: Vec<Mutex<Option<Result<BigRational, String>>>> =
        (0..base_row_list.len()).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let idx = next_b.fetch_add(1, Ordering::Relaxed);
                if idx >= base_row_list.len() {
                    break;
                }
                let row = base_row_list[idx];
                let res = (|| -> Result<BigRational, String> {
                    let c = row.cell;
                    let mut vmin: Option<&BigRational> = None;
                    for pt in cell_vertices(c) {
                        let lo = &known.get(&pt).ok_or("outer-128 missing vertex lower")?.0;
                        vmin = Some(match vmin {
                            None => lo,
                            Some(p) => p.min(lo),
                        });
                    }
                    let vmin = vmin.unwrap();
                    if row.vertex_min.as_ref() != Some(vmin) {
                        return Err(format!("outer-128 vertex_min mismatch on {c:?}"));
                    }
                    let depth = row
                        .derivative_depth
                        .ok_or("outer-128 missing derivative_depth")?;
                    let boxes: Vec<Cell> = match depth {
                        0 => vec![c],
                        1 => cell_kids(c).to_vec(),
                        other => return Err(format!("outer-128 invalid derivative_depth {other}")),
                    };
                    let mut fresh_d = [0i128; 2];
                    for b in boxes {
                        let (u, v, h) = cell_xy(b);
                        let (d0, d1) = enclosure_rows(&u, &v, &h).map_err(String::from)?;
                        fresh_d[0] = fresh_d[0].max(d0);
                        fresh_d[1] = fresh_d[1].max(d1);
                    }
                    if fresh_d != row.derivatives {
                        return Err(format!("outer-128 derivatives mismatch on {c:?}"));
                    }
                    let d_sq = BigInt::from(c.2) * BigInt::from(c.2);
                    let interp =
                        BigRational::new(BigInt::from(fresh_d[0] + fresh_d[1]), &eight_q * d_sq);
                    let lo = vmin - interp;
                    if lo != row.lower {
                        return Err(format!("outer-128 lower mismatch on {c:?}"));
                    }
                    Ok(lo)
                })();
                *base_lowers[idx].lock().expect("lock") = Some(res);
            });
        }
    });
    let mut base_min_lower: Option<BigRational> = None;
    for slot in base_lowers {
        let lo = slot
            .into_inner()
            .expect("unlock")
            .ok_or("missing base leaf")??;
        base_min_lower = Some(match base_min_lower {
            None => lo,
            Some(prev) => prev.min(lo),
        });
    }
    if base_min_lower.as_ref() != Some(&base_doc.outer_certified_lower) {
        return Err("outer-128 outer_certified_lower mismatch".to_string());
    }

    let mut least_accepted = BigRational::one();
    let mut total_strict_cells = 0usize;
    for r in &base_doc.certified_squares {
        if r.lower <= strict {
            return Err(format!("outer-128 certified cell {:?} <= STRICT", r.cell));
        }
        if r.lower < least_accepted {
            least_accepted = r.lower.clone();
        }
        total_strict_cells += 1;
    }

    // --- Incremental Levels: outer-256.json .. outer-65536.json ---
    let mut prev_doc = base_doc;
    let mut prev_name = base_name.to_string();
    let mut cumulative: Option<BigRational> = None;
    let origin_pt = (BigRational::zero(), BigRational::zero());

    for den in [256i64, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] {
        let name = format!("outer-{den}.json");
        let raw = archive.read_member(&format!("{chart_dir}/{name}"))?;
        let cur_sha = sha256_hex(&raw);
        let doc = parse_outer_doc(&raw)?;

        if doc.prior.as_deref() != Some(prev_name.as_str())
            || doc.prior_sha256.as_deref() != Some(prev_sha.as_str())
        {
            return Err(format!("{name} prior/prior_sha256 chain mismatch"));
        }
        if doc.max_denominator != 2 * prev_doc.max_denominator {
            return Err(format!("{name} max_denominator != 2 * parent"));
        }

        let mut children: BTreeSet<Cell> = BTreeSet::new();
        for p in &prev_doc.unresolved {
            for k in cell_kids(p.cell) {
                children.insert(k);
            }
        }
        if children.len() != 4 * prev_doc.unresolved.len() {
            return Err(format!("{name} child expansion count mismatch"));
        }

        let mut dropped: BTreeSet<Cell> = BTreeSet::new();
        for &q in &children {
            let qkids = cell_kids(q);
            if outer_remove_cached(q, &mut remove_cache)
                || qkids
                    .iter()
                    .all(|&t| outer_remove_cached(t, &mut remove_cache))
            {
                dropped.insert(q);
            }
        }
        let doc_masked: BTreeSet<Cell> = doc.masked_squares.iter().copied().collect();
        if dropped != doc_masked || dropped.len() != doc.masked_squares.len() {
            return Err(format!("{name} masked_squares mismatch"));
        }

        let expected: BTreeSet<Cell> = children.difference(&dropped).copied().collect();
        let mut data_map: BTreeMap<Cell, &OuterRow> = BTreeMap::new();
        for r in doc.certified_squares.iter().chain(doc.unresolved.iter()) {
            if data_map.insert(r.cell, r).is_some() {
                return Err(format!("{name} duplicate cell {:?}", r.cell));
            }
        }
        let data_keys: BTreeSet<Cell> = data_map.keys().copied().collect();
        if expected != data_keys {
            return Err(format!("{name} expected cells != accepted U unresolved"));
        }

        let mut level_points: BTreeSet<(BigRational, BigRational)> = BTreeSet::new();
        for &c in &expected {
            for pt in cell_vertices(c) {
                level_points.insert(pt);
            }
        }
        if Some(level_points.len()) != doc.new_level_vertices {
            return Err(format!(
                "{name} new_level_vertices {} != {:?}",
                level_points.len(),
                doc.new_level_vertices
            ));
        }

        let new_todo: Vec<(BigRational, BigRational)> = level_points
            .iter()
            .filter(|pt| !known.contains_key(*pt))
            .cloned()
            .collect();
        let newly_verified = verify_chart_vertices_batch(archive, &new_todo, None)?;
        for (pt, lo, dig) in newly_verified {
            known.insert(pt, (lo, dig));
        }

        // Compute spectral curvature & exact lower bound for every cell in `expected` in parallel!
        let exp_list: Vec<Cell> = expected.into_iter().collect();
        let next_c = AtomicUsize::new(0);
        let cell_lowers: Vec<Mutex<Option<Result<(Cell, BigRational), String>>>> =
            (0..exp_list.len()).map(|_| Mutex::new(None)).collect();

        std::thread::scope(|s| {
            for _ in 0..workers {
                s.spawn(|| loop {
                    let idx = next_c.fetch_add(1, Ordering::Relaxed);
                    if idx >= exp_list.len() {
                        break;
                    }
                    let c = exp_list[idx];
                    let row = data_map[&c];
                    let res = (|| -> Result<(Cell, BigRational), String> {
                        let (u, v, h) = cell_xy(c);
                        let (d0, d1) = enclosure_spectral(&u, &v, &h).map_err(String::from)?;
                        if [d0, d1] != row.derivatives {
                            return Err(format!("{name} derivatives mismatch on {c:?}"));
                        }
                        let mut vmin: Option<BigRational> = None;
                        for pt in cell_vertices(c) {
                            let mut val = known
                                .get(&pt)
                                .ok_or("missing vertex in known map")?
                                .0
                                .clone();
                            if pt == origin_pt && *origin_floor > val {
                                val = origin_floor.clone();
                            }
                            vmin = Some(match vmin {
                                None => val,
                                Some(prev) => prev.min(val),
                            });
                        }
                        let d_sq = BigInt::from(c.2) * BigInt::from(c.2);
                        let lo = vmin.unwrap()
                            - BigRational::new(BigInt::from(d0 + d1), &eight_q * d_sq);
                        if lo != row.lower {
                            return Err(format!("{name} lower mismatch on {c:?}"));
                        }
                        Ok((c, lo))
                    })();
                    *cell_lowers[idx].lock().expect("lock") = Some(res);
                });
            }
        });

        let mut lowers_map: HashMap<Cell, BigRational> = HashMap::with_capacity(exp_list.len());
        let mut level_min: Option<BigRational> = None;
        for slot in cell_lowers {
            let (c, lo) = slot.into_inner().expect("unlock").ok_or("missing cell")??;
            level_min = Some(match level_min {
                None => lo.clone(),
                Some(prev) => prev.min(lo.clone()),
            });
            lowers_map.insert(c, lo);
        }

        // Inherited accepted lower check
        let mut old_vals: Vec<BigRational> = prev_doc
            .certified_squares
            .iter()
            .map(|r| r.lower.clone())
            .collect();
        if let Some(ref cum) = cumulative {
            old_vals.push(cum.clone());
        }
        let inherited = old_vals.into_iter().min();
        if inherited != doc.prior_accepted_lower {
            return Err(format!("{name} prior_accepted_lower mismatch"));
        }

        for r in &doc.certified_squares {
            let lo = &lowers_map[&r.cell];
            if *lo < doc.target || *lo <= strict {
                return Err(format!(
                    "{name} accepted cell {:?} failed threshold check",
                    r.cell
                ));
            }
            if *lo < least_accepted {
                least_accepted = lo.clone();
            }
            total_strict_cells += 1;
        }
        for r in &doc.unresolved {
            if lowers_map[&r.cell] >= doc.target {
                return Err(format!("{name} unresolved cell {:?} >= target", r.cell));
            }
        }
        let total_lo = match (&inherited, &level_min) {
            (Some(a), Some(b)) => a.min(b).clone(),
            (Some(a), None) => a.clone(),
            (None, Some(b)) => b.clone(),
            (None, None) => return Err(format!("{name} empty lower")),
        };
        if total_lo != doc.outer_certified_lower {
            return Err(format!("{name} outer_certified_lower mismatch"));
        }

        cumulative = inherited;
        prev_doc = doc;
        prev_name = name;
        prev_sha = cur_sha;
    }

    // Terminal outer-65536.json checks: all 88 residual open cells strictly inside [-1/5000, +1/5000]^2!
    let mut terminal_cells: Vec<Cell> = prev_doc.unresolved.iter().map(|r| r.cell).collect();
    if mutations.shift_terminal_cell_outside_near {
        if let Some(first) = terminal_cells.first_mut() {
            first.0 = 20; // 20 / 65536 > 1 / 5000!
        }
    }
    let largest_coord = verify_terminal_open_cells(&terminal_cells)?;
    if least_accepted <= strict {
        return Err("Stage F8 least_accepted <= STRICT".to_string());
    }

    Ok((
        total_strict_cells,
        terminal_cells.len(),
        known.len(),
        least_accepted,
        largest_coord,
    ))
}

/// Verify all terminal open cells lie strictly inside `[-1/5000, +1/5000]^2`.
pub(crate) fn verify_terminal_open_cells(terminal_cells: &[Cell]) -> Result<BigRational, String> {
    let mut largest_coord = BigRational::zero();
    for &c in terminal_cells {
        if !cell_inside_near(c) {
            return Err(format!(
                "Stage F8 terminal open cell {c:?} lies outside [-1/5000, +1/5000]^2"
            ));
        }
        let max_num =
            c.0.abs()
                .max(c.1.abs())
                .max((c.0 + 1).abs())
                .max((c.1 + 1).abs());
        let coord = BigRational::new(BigInt::from(max_num), BigInt::from(c.2));
        if coord > largest_coord {
            largest_coord = coord;
        }
    }
    if largest_coord >= near_halfwidth_rat() {
        return Err("Stage F8 largest terminal coordinate >= 1/5000".to_string());
    }
    Ok(largest_coord)
}

// ---------------------------------------------------------------------------
// Top-Level Kit 3 (`family-minimum.zip`) Streaming Verifier
// ---------------------------------------------------------------------------

pub(crate) fn verify_family_minimum_from_zip(
    archive: &impl ArchiveSource,
    mutations: &MinimumMutations,
) -> Result<MinimumVerificationData, String> {
    // Stage F1: Fixed alpha = 1 global proof + tight-gram sharp bracket
    let core = verify_fixed_alpha_core(archive, &BoundaryMutations::default())?;
    let basis = alpha1_basis()?;
    let clk_vec = clock_transform(&basis)?;
    let clk_rays: [[ScaleZ; 6]; 18] = clk_vec
        .try_into()
        .map_err(|_| "Stage F1 clock len mismatch".to_string())?;
    let tight_raw = archive.read_member("2026-11-30/MUB6-alpha1-global/gram/tight-gram.json.gz")?;
    let tight_res = verify_gram_gz_bytes::<
        fn(&mut HashMap<(MonoKey, MonoKey), ScaleZ>) -> Result<(), String>,
    >(&tight_raw, &clk_rays, None, 0)?;
    let tight_lower = parse_decimal_rational(&tight_res.pure_state_lower_decimal)?;
    let cutoff =
        parse_decimal_rational("17.0791133989")? / BigRational::from_integer(BigInt::from(100));
    let nar_lo = core.narrow.agreement.lo_rational();
    let nar_hi = core.narrow.agreement.hi_rational();
    let bracket_tol = BigRational::new(BigInt::from(81), BigInt::from(10u64).pow(17));
    if !(cutoff < tight_lower && tight_lower <= nar_lo && nar_lo <= nar_hi)
        || (&nar_hi - &tight_lower) >= bracket_tol
    {
        return Err("Stage F1 sharp bracket inequality failed".to_string());
    }

    // Stage F2: Whole-sector marked-root chart theorem
    verify_stage_f2_chart()?;

    // Stage F3: Infinitesimal 12x12 joint local minimum
    verify_stage_f3_local_family(&core.narrow)?;

    // Stage F4: Inner closed disk |alpha|^2 <= 49/64 (190 vertex Gram cards + 117 proved disk cells)
    let (
        disk_vertex_count,
        disk_proved_cells,
        disk_unresolved_cells,
        disk_radius_squared,
        disk_lower,
    ) = verify_stage_f4_disk(archive, &nar_hi, mutations.tamper_disk_node_lower)?;

    // Stage F5: Centered local caps on [-1/5000, +1/5000]^2 (zero-float uniform integer weights)
    verify_stage_f5_centered_caps(&core.narrow)?;

    // Stages F6 & F7: Near-square signed exterior (16 cards) & endpoint 12-ray cap join (90 controls)
    let (near_exterior_lower, endpoint_rays_joined, basis_column_controls) =
        verify_stage_f6_and_f7(archive, &core.narrow, mutations.tamper_localizer_cap_center)?;

    // Stage F8: 10-level outer marked-chart refinement chain (3,129 factor cards, 2,518 strict, 88 open)
    let (
        outer_strict_cells,
        terminal_local_cells,
        verified_chart_vertices,
        least_outer_lower,
        largest_residual_coord,
    ) = verify_stage_f8_refinement_chain(archive, &tight_lower, mutations)?;

    Ok(MinimumVerificationData {
        minimum_agreement_lower: nar_lo,
        minimum_agreement_upper: nar_hi,
        tight_bracket_lower: tight_lower,
        disk_radius_squared,
        disk_vertex_count,
        disk_proved_cells,
        disk_unresolved_cells,
        disk_lower,
        outer_strict_cells,
        terminal_local_cells,
        largest_residual_coord,
        verified_chart_vertices,
        near_exterior_cards: 16,
        near_halfwidth: near_halfwidth_rat(),
        least_outer_lower,
        near_exterior_lower,
        endpoint_rays_joined,
        basis_column_controls,
    })
}
