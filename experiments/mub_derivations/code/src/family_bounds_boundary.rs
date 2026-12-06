//! Kit 1 (`kits/boundary.zip`) complete zero-float verifier for the fixed `alpha = 1`
//! global minimum `E_-` over all complex pure states in dimension 6, plus reusable
//! fixed-`alpha = 1` and `localizer.json` helpers shared with Kit 3 (`family-minimum.zip`).
//!
//! Steps B1-B5:
//! - B1: Stationary minimum `E_-` Krawczyk contraction (`narrow` 10^-41 & `wide` 10^-4,
//!   10x10 exact LDL pivots) + `boundary_symmetry` involution `W`.
//! - B2: Quaternionic line (`verify_inner` 3x3 Bloch quadratic form, 72-step `mineig_lower`)
//!   + local cap neighborhood (`verify_near` 12x12 tangent Hessian at `3963/100000`).
//! - B3: 12-ray symmetry orbit (`S, T, J`), 66 pairwise separations `< 99/100`, tangent cap
//!   bound `< 415/10000`, and degree-8 9-block exterior Gram (`[147x3, 112x3, 42x3]`).
//! - B4: Fast 4-cell degree-6 exterior cover (`localizer.json`, `cell-0..3.json.gz`,
//!   `[42x3, 20, 18x2]`, 12 transforms + 66 pairwise overlaps `< 1/2`).
//! - B5: Independent all-integer audit (exact 16-dim `Q(sqrt2, sqrt3, sqrt5, i)` 171 MUB
//!   inner products, holomorphic-squared-modulus modifier audit, 9-block `positive_by_square`
//!   integer Cholesky SDD residual audit, and algebraic `orbit` 54-image check).
//!
//! Zero floating-point operations anywhere in this module.
//!
//! AuthorityEffect: None.

#![allow(dead_code)]

use std::collections::{BTreeSet, HashMap};

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

use crate::archive_io::{
    div_floor_bigint, gunzip_bytes, parse_decimal_rational, parse_json, sha256_hex,
    ZipBytesArchive, ZipEntry, ZipFileArchive,
};
use crate::family_bounds::chart::{alpha1_basis, clock_transform, exact_gaussian_h};
use crate::family_bounds::fixed_int::{
    dot_z, format_rational, inv_rational_matrix, norm2_z, omega_roots, pd_pivots,
    round_half_to_even, scale_bigint, ScaleR, ScaleZ, I256, U256,
};
use crate::family_bounds::gram::{
    mono_from_indices, mono_index_sum, mons_keys, mons_tuples, parse_gram_json_direct,
    verify_gram_gz_bytes, MonoKey, MONO_UNIT,
};

pub(crate) const BOUNDARY_ZIP_SHA256: &str =
    "f8167939e79e96da96de623852c1d130c2968e2db0ca80b265741f36217790c1";

/// Read-only archive member source implemented by both in-memory and streaming ZIP readers.
pub(crate) trait ArchiveSource: Sync {
    fn entries(&self) -> &[ZipEntry];
    fn read_member(&self, name: &str) -> Result<Vec<u8>, String>;
}

impl<'a> ArchiveSource for ZipBytesArchive<'a> {
    fn entries(&self) -> &[ZipEntry] {
        self.entries()
    }

    fn read_member(&self, name: &str) -> Result<Vec<u8>, String> {
        ZipBytesArchive::read_member(self, name)
    }
}

impl ArchiveSource for ZipFileArchive {
    fn entries(&self) -> &[ZipEntry] {
        self.entries()
    }

    fn read_member(&self, name: &str) -> Result<Vec<u8>, String> {
        ZipFileArchive::read_member(self, name)
    }
}

/// Optional mutation hooks used strictly for negative control verification.
#[derive(Clone, Debug, Default)]
pub(crate) struct BoundaryMutations {
    /// Subtract this scaled integer from `(0, 0)` of block 0 of `cell-0.json.gz`.
    pub cell0_diag_subtract: i128,
    /// Override the cap tangent proof radius (`415/10000` by default).
    pub override_cap_radius: Option<BigRational>,
    /// Drop the last ray from the 12-ray symmetry orbit before pairwise checks.
    pub drop_one_orbit_ray: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct LocalStationaryBox {
    pub center: [ScaleR; 10],
    pub rad: I256,
    pub agreement: ScaleR,
    pub pivots: Vec<ScaleR>,
}

#[derive(Clone, Debug)]
pub(crate) struct InnerLineResult {
    pub matrix_m: [[ScaleR; 3]; 3],
    pub matrix_d: [[ScaleR; 3]; 3],
    pub north_lam: ScaleR,
    pub support_lower: I256,
    pub ball_matrix_lower: I256,
}

#[derive(Clone, Debug)]
pub(crate) struct FixedAlphaCoreResult {
    pub narrow: LocalStationaryBox,
    pub wide: LocalStationaryBox,
    pub exterior_degree8_lower: BigRational,
    pub equality_rays: usize,
    pub pairwise_separations_checked: usize,
    pub cap_tangent_upper: BigRational,
    pub max_distinct_overlap_sq_upper: BigRational,
}

#[derive(Clone, Debug)]
pub(crate) struct BoundaryVerificationData {
    pub core: FixedAlphaCoreResult,
    pub exterior_4cell_lower: BigRational,
    pub independent_cholesky_lower: BigRational,
    pub independent_mub_checks: usize,
    pub orbit_verified_images: usize,
}

// ---------------------------------------------------------------------------
// Internal SHA256.json check
// ---------------------------------------------------------------------------

pub(crate) fn verify_internal_sha256_manifest<A: ArchiveSource>(
    archive: &A,
) -> Result<usize, String> {
    let raw = archive.read_member("SHA256.json")?;
    let json = parse_json(&raw)?;
    let map = json.as_object()?;
    for (member, expected_val) in map {
        let expected = expected_val.as_str()?;
        let data = archive.read_member(member)?;
        let actual = sha256_hex(&data);
        if actual != expected {
            return Err(format!(
                "SHA256.json mismatch for {member}: expected {expected}, got {actual}"
            ));
        }
    }
    Ok(map.len())
}

// ---------------------------------------------------------------------------
// Step B1: Stationary Minimum E_- (`local_boundary` + `boundary_symmetry`)
// ---------------------------------------------------------------------------

fn evaluate_chart_10(
    rays: &[(ScaleZ, [ScaleZ; 10])],
    x: &[ScaleR; 10],
    full: bool,
) -> Result<(ScaleR, [ScaleR; 10], Option<Vec<Vec<ScaleR>>>), String> {
    let mut norm = ScaleR::ONE;
    let mut ratios = [ScaleR::ZERO; 10];
    let two = ScaleR::from_int(2);
    for i in 0..10 {
        norm = norm + x[i] * x[i];
        ratios[i] = two * x[i];
    }
    let mut h_val = ScaleR::ZERO;
    let mut g = [ScaleR::ZERO; 10];
    let mut hess = if full {
        Some(vec![vec![ScaleR::ZERO; 10]; 10])
    } else {
        None
    };

    for (const_amp, der) in rays {
        let mut amp = *const_amp;
        for i in 0..10 {
            amp = amp + der[i].mul_real(x[i]);
        }
        let p = amp.abs2();
        let mut dp = [ScaleR::ZERO; 10];
        for i in 0..10 {
            dp[i] = two * amp.real_inner(der[i]);
        }
        h_val = h_val + p * p;
        for i in 0..10 {
            g[i] = g[i] + two * p * dp[i];
            if let Some(ref mut hm) = hess {
                for j in 0..=i {
                    let term = two * (dp[i] * dp[j] + two * p * der[i].real_inner(der[j]));
                    hm[i][j] = hm[i][j] + term;
                }
            }
        }
    }

    let three = ScaleR::from_int(3);
    h_val = h_val.checked_div(three)?;
    for gi in &mut g {
        *gi = gi.checked_div(three)?;
    }
    let n2 = norm * norm;
    let n3 = n2 * norm;
    let n4 = n3 * norm;

    let mut grad = [ScaleR::ZERO; 10];
    for i in 0..10 {
        grad[i] = g[i].checked_div(n2)? - (two * h_val * ratios[i]).checked_div(n3)?;
    }

    let out_hess = if let Some(hm) = hess {
        let six = ScaleR::from_int(6);
        let mut out = vec![vec![ScaleR::ZERO; 10]; 10];
        for i in 0..10 {
            for j in 0..=i {
                let diag_term = if i == j { two } else { ScaleR::ZERO };
                let t1 = hm[i][j].checked_div(three)?.checked_div(n2)?;
                let t2 = (two * (g[i] * ratios[j] + g[j] * ratios[i] + h_val * diag_term))
                    .checked_div(n3)?;
                let t3 = (six * h_val * ratios[i] * ratios[j]).checked_div(n4)?;
                let v = t1 - t2 + t3;
                out[i][j] = v;
                out[j][i] = v;
            }
        }
        Some(out)
    } else {
        None
    };

    Ok((h_val.checked_div(n2)?, grad, out_hess))
}

/// Run `local_boundary.py::main(exponent)` from `boundary-one-state.json`.
pub(crate) fn run_local_boundary<A: ArchiveSource>(
    archive: &A,
    exponent: u32,
) -> Result<LocalStationaryBox, String> {
    let raw = archive
        .read_member("2026-11-29/MUB6-family-wall-pilot/whole-family/boundary-one-state.json")?;
    let card = parse_json(&raw)?;
    let witness = card.get("witness_integer")?.as_array()?;
    if witness.len() != 6 {
        return Err("boundary-one-state witness_integer length != 6".to_string());
    }
    let mut wit = [(0i128, 0i128); 6];
    for (idx, item) in witness.iter().enumerate() {
        let pair = item.as_array()?;
        if pair.len() != 2 {
            return Err("witness_integer pair length != 2".to_string());
        }
        wit[idx] = (pair[0].as_i128()?, pair[1].as_i128()?);
    }
    let pivot = 2usize;
    if wit[pivot].1 != 0 || wit[pivot].0 <= 0 {
        return Err("boundary-one-state pivot component is not strictly real positive".to_string());
    }
    let norm = ScaleR::from_int(wit[pivot].0);
    let axes = [0usize, 1, 3, 4, 5];
    let mut seed = [ScaleR::ZERO; 10];
    for (ai, &j) in axes.iter().enumerate() {
        seed[2 * ai] = ScaleR::from_int(wit[j].0).checked_div(norm)?.exact_mid();
        seed[2 * ai + 1] = ScaleR::from_int(wit[j].1).checked_div(norm)?.exact_mid();
    }

    let basis = alpha1_basis()?;
    let mut rays: Vec<(ScaleZ, [ScaleZ; 10])> = Vec::with_capacity(18);
    for v in &basis {
        let mut d = [ScaleZ::ZERO; 10];
        for (ai, &j) in axes.iter().enumerate() {
            let vc = v[j].conj();
            d[2 * ai] = vc;
            d[2 * ai + 1] = vc * ScaleZ::IMAG;
        }
        rays.push((v[pivot].conj(), d));
    }

    let (_, _, hs_opt) = evaluate_chart_10(&rays, &seed, true)?;
    let hs = hs_opt.ok_or("missing seed Hessian")?;
    let b_inv = inv_rational_matrix(&hs)?;

    let mut x = seed;
    for _ in 0..5 {
        let (_, gx, _) = evaluate_chart_10(&rays, &x, false)?;
        let mut next = [ScaleR::ZERO; 10];
        for i in 0..10 {
            let mut step = ScaleR::ZERO;
            for j in 0..10 {
                step = step + b_inv[i][j] * gx[j];
            }
            next[i] = (x[i] - step).exact_mid();
        }
        x = next;
    }

    let s_big = scale_bigint();
    let rad_big = &s_big / BigInt::from(10u32).pow(exponent);
    let rad = I256::from_bigint(&rad_big)?;
    let mut box_x = [ScaleR::ZERO; 10];
    for i in 0..10 {
        box_x[i] = ScaleR::from_raw(x[i].lo.sub_val(rad), x[i].hi.add_val(rad));
    }

    let (_, g, _) = evaluate_chart_10(&rays, &x, false)?;
    let (val, _, h_opt) = evaluate_chart_10(&rays, &box_x, true)?;
    let h_box = h_opt.ok_or("missing box Hessian")?;

    let mut maxstep = U256::ZERO;
    for i in 0..10 {
        let mut acc = ScaleR::ZERO;
        for j in 0..10 {
            acc = acc + b_inv[i][j] * g[j];
        }
        maxstep = maxstep.max(acc.max_abs());
    }

    let mut lipschitz = U256::ZERO;
    for i in 0..10 {
        let mut row_sum = U256::ZERO;
        for j in 0..10 {
            let mut prod = ScaleR::ZERO;
            for k in 0..10 {
                prod = prod + b_inv[i][k] * h_box[k][j];
            }
            let diff = (if i == j { ScaleR::ONE } else { ScaleR::ZERO }) - prod;
            row_sum = row_sum.add_unchecked(diff.max_abs());
        }
        lipschitz = lipschitz.max(row_sum);
    }

    let lip_big = lipschitz.to_bigint();
    let maxstep_big = maxstep.to_bigint();
    if lip_big >= s_big {
        return Err(format!(
            "Krawczyk Lipschitz bound >= 1 at exponent {exponent}"
        ));
    }
    if &maxstep_big * &s_big + &lip_big * &rad_big >= &s_big * &rad_big {
        return Err(format!(
            "Krawczyk contraction failed at exponent {exponent}"
        ));
    }

    let pivots = pd_pivots(&h_box)?;
    Ok(LocalStationaryBox {
        center: x,
        rad,
        agreement: val,
        pivots,
    })
}

/// Verify `boundary_symmetry.py` (`W` involution + displacement < wide radius).
fn verify_boundary_symmetry(
    narrow: &LocalStationaryBox,
    wide: &LocalStationaryBox,
) -> Result<(), String> {
    if narrow.center != wide.center {
        return Err("narrow and wide stationary centers differ".to_string());
    }
    let perm = [5usize, 4, 3, 0, 2, 1];
    let gmul = |a: (i64, i64), b: (i64, i64)| -> (i64, i64) {
        (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
    };
    let mut w_mat = [[(0i64, 0i64); 6]; 6];
    for i in 0..6 {
        for (k, &j) in perm.iter().enumerate() {
            let sgn = if k < 3 { 1 } else { -1 };
            w_mat[i][k] = gmul(exact_gaussian_h(i, j), (sgn, 0));
        }
    }
    // tr(W) == 0
    let mut tr = (0i64, 0i64);
    for i in 0..6 {
        tr.0 += w_mat[i][i].0;
        tr.1 += w_mat[i][i].1;
    }
    if tr != (0, 0) {
        return Err(format!("W trace nonzero: {tr:?}"));
    }
    // W == W* and W^2 == 6 I_6
    for i in 0..6 {
        for j in 0..6 {
            if w_mat[i][j] != (w_mat[j][i].0, -w_mat[j][i].1) {
                return Err(format!("W not Hermitian at ({i}, {j})"));
            }
            let mut sum = (0i64, 0i64);
            for k in 0..6 {
                let p = gmul(w_mat[i][k], w_mat[k][j]);
                sum.0 += p.0;
                sum.1 += p.1;
            }
            let expected = if i == j { (6, 0) } else { (0, 0) };
            if sum != expected {
                return Err(format!("W^2 != 6I at ({i}, {j}): {sum:?}"));
            }
        }
    }
    // W T = T^-1 W
    let nxt = |j: usize| -> usize { 3 * (j / 3) + (j + 1) % 3 };
    for i in 0..6 {
        for j in 0..6 {
            if w_mat[i][nxt(j)] != w_mat[nxt(i)][j] {
                return Err("W T != T^-1 W".to_string());
            }
        }
    }

    let mut q = [ScaleZ::ZERO; 6];
    let axes = [0usize, 1, 3, 4, 5];
    for (ai, &idx) in axes.iter().enumerate() {
        let re = ScaleR::from_raw(
            narrow.center[2 * ai].lo.sub_val(narrow.rad),
            narrow.center[2 * ai].hi.add_val(narrow.rad),
        );
        let im = ScaleR::from_raw(
            narrow.center[2 * ai + 1].lo.sub_val(narrow.rad),
            narrow.center[2 * ai + 1].hi.add_val(narrow.rad),
        );
        q[idx] = ScaleZ::new(re, im);
    }
    q[2] = ScaleZ::ONE;

    let rt6 = ScaleR::from_int(6).sqrt()?;
    let mut image = [ScaleZ::ZERO; 6];
    for i in 0..6 {
        let mut acc = ScaleZ::ZERO;
        for j in 0..6 {
            acc = acc + ScaleZ::from_int(w_mat[i][j].0 as i128, w_mat[i][j].1 as i128) * q[j];
        }
        image[i] = acc.checked_div_real(rt6)?;
    }
    let pivot = image[2];
    if !pivot.r.lo.is_positive() {
        return Err("boundary_symmetry image pivot not strictly positive".to_string());
    }
    let pivot_abs2 = pivot.abs2();
    let mut displacement = U256::ZERO;
    for (ai, &idx) in axes.iter().enumerate() {
        let norm_z = (image[idx] * pivot.conj()).checked_div_real(pivot_abs2)?;
        for (sub_i, comp) in [norm_z.r, norm_z.i].iter().enumerate() {
            let c_val = narrow.center[2 * ai + sub_i].lo;
            let d1 = comp.lo.sub_val(c_val).abs_u256();
            let d2 = comp.hi.sub_val(c_val).abs_u256();
            displacement = displacement.max(d1).max(d2);
        }
    }
    if displacement >= wide.rad.mag {
        return Err("boundary_symmetry image displacement >= wide radius".to_string());
    }
    let upper_cap = parse_decimal_rational("0.170791133989145608528709712212984724478")?;
    if narrow.agreement.hi_rational() >= upper_cap {
        return Err("narrow agreement upper bound exceeds certified boundary cap".to_string());
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Step B2: Quaternionic Line (`verify_inner`) & Neighborhood (`verify_near`)
// ---------------------------------------------------------------------------

fn det3(m: &[[ScaleR; 3]; 3]) -> ScaleR {
    let mut acc = ScaleR::ZERO;
    for j in 0..3 {
        let term = m[0][j]
            * (m[1][(j + 1) % 3] * m[2][(j + 2) % 3] - m[1][(j + 2) % 3] * m[2][(j + 1) % 3]);
        acc = acc + term;
    }
    acc
}

fn solve3(m: &[[ScaleR; 3]; 3], rhs: &[ScaleR; 3]) -> Result<[ScaleR; 3], String> {
    let denom = det3(m);
    if !denom.lo.is_positive() {
        return Err("verify_inner 3x3 determinant not strictly positive".to_string());
    }
    let mut out = [ScaleR::ZERO; 3];
    for k in 0..3 {
        let mut sub = *m;
        for i in 0..3 {
            sub[i][k] = rhs[i];
        }
        out[k] = det3(&sub).checked_div(denom)?;
    }
    Ok(out)
}

fn mineig_lower_3x3(matrix: &[[ScaleR; 3]; 3]) -> Result<I256, String> {
    let positive = |shift_raw: I256| -> bool {
        let shift = ScaleR::from_raw(shift_raw, shift_raw);
        let mut a = *matrix;
        for i in 0..3 {
            a[i][i] = a[i][i] - shift;
        }
        a[0][0].lo.is_positive()
            && (a[0][0] * a[1][1] - a[0][1] * a[1][0]).lo.is_positive()
            && det3(&a).lo.is_positive()
    };
    let mut lo = I256::ZERO;
    let mut hi = ScaleR::ONE.lo;
    if !positive(lo) {
        return Err("verify_inner 3x3 matrix not positive definite at shift 0".to_string());
    }
    for _ in 0..72 {
        let mid = lo.add_val(hi).floor_div_2();
        if positive(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    Ok(lo)
}

fn verify_inner(narrow: &LocalStationaryBox) -> Result<InnerLineResult, String> {
    let axes = [0usize, 1, 3, 4, 5];
    let mut w = [ScaleZ::ZERO; 6];
    for (ai, &idx) in axes.iter().enumerate() {
        let re = ScaleR::from_raw(
            narrow.center[2 * ai].lo.sub_val(narrow.rad),
            narrow.center[2 * ai].hi.add_val(narrow.rad),
        );
        let im = ScaleR::from_raw(
            narrow.center[2 * ai + 1].lo.sub_val(narrow.rad),
            narrow.center[2 * ai + 1].hi.add_val(narrow.rad),
        );
        w[idx] = ScaleZ::new(re, im);
    }
    w[2] = ScaleZ::ONE;
    let jw = [
        -w[3].conj(),
        -w[4].conj(),
        -w[5].conj(),
        w[0].conj(),
        w[1].conj(),
        w[2].conj(),
    ];

    let basis = alpha1_basis()?;
    let norm = dot_z(&w, &w).r;
    let two = ScaleR::from_int(2);
    let three = ScaleR::from_int(3);
    let mut mat_m = [[ScaleR::ZERO; 3]; 3];
    let mut ell = [ScaleR::ZERO; 3];
    let mut c_val = ScaleR::ZERO;
    for ray in &basis {
        let x = dot_z(ray, &w);
        let y = dot_z(ray, &jw);
        let pp = x.abs2().checked_div(norm)?;
        let qq = y.abs2().checked_div(norm)?;
        let mix = x.conj() * y;
        let b = [
            mix.r.checked_div(norm)?,
            (-mix.i).checked_div(norm)?,
            (pp - qq).checked_div(two)?,
        ];
        let offset = (pp + qq).checked_div(two)?;
        for i in 0..3 {
            ell[i] = ell[i] + (offset * b[i]).checked_div(three)?;
            for j in 0..3 {
                mat_m[i][j] = mat_m[i][j] + (b[i] * b[j]).checked_div(three)?;
            }
        }
        c_val = c_val + (offset * offset).checked_div(three)?;
    }

    let north = c_val + two * ell[2] + mat_m[2][2];
    for i in 0..2 {
        let tan = mat_m[i][2] + ell[i];
        if !tan.contains_zero() {
            return Err(format!(
                "verify_inner tangent stationarity failed at axis {i}"
            ));
        }
    }
    let lam = mat_m[2][2] + ell[2];
    let mut mat_d = mat_m;
    for i in 0..3 {
        mat_d[i][i] = mat_d[i][i] - lam;
    }
    let support_lower = mineig_lower_3x3(&mat_d)?;
    let ball_matrix_lower = mineig_lower_3x3(&mat_m)?;
    let neg_ell = [-ell[0], -ell[1], -ell[2]];
    let v = solve3(&mat_m, &neg_ell)?;
    let norm2 = v[0] * v[0] + v[1] * v[1] + v[2] * v[2];
    if norm2.hi >= ScaleR::ONE.lo {
        return Err("verify_inner ball minimizer not strictly inside unit ball".to_string());
    }
    let ball = c_val + ell[0] * v[0] + ell[1] * v[1] + ell[2] * v[2];
    let sphere_lo = narrow.agreement.lo.max(north.lo);
    let sphere_hi = narrow.agreement.hi.min(north.hi);
    if sphere_lo > sphere_hi {
        return Err("verify_inner sphere intersection empty".to_string());
    }
    let sphere = ScaleR::from_raw(sphere_lo, sphere_hi);
    if !(sphere - ball).lo.is_positive() {
        return Err("verify_inner sphere minimum not strictly above ball minimum".to_string());
    }
    Ok(InnerLineResult {
        matrix_m: mat_m,
        matrix_d: mat_d,
        north_lam: lam,
        support_lower,
        ball_matrix_lower,
    })
}

fn verify_near(
    narrow: &LocalStationaryBox,
    inner: &InnerLineResult,
    cap_override: Option<&BigRational>,
) -> Result<BigRational, String> {
    let axes = [0usize, 1, 3, 4, 5];
    let mut raw = [ScaleZ::ZERO; 6];
    for (ai, &idx) in axes.iter().enumerate() {
        let re = ScaleR::from_raw(
            narrow.center[2 * ai].lo.sub_val(narrow.rad),
            narrow.center[2 * ai].hi.add_val(narrow.rad),
        );
        let im = ScaleR::from_raw(
            narrow.center[2 * ai + 1].lo.sub_val(narrow.rad),
            narrow.center[2 * ai + 1].hi.add_val(narrow.rad),
        );
        raw[idx] = ScaleZ::new(re, im);
    }
    raw[2] = ScaleZ::ONE;
    let norm = dot_z(&raw, &raw).r.sqrt()?;
    let mut w = [ScaleZ::ZERO; 6];
    for i in 0..6 {
        w[i] = raw[i].checked_div_real(norm)?;
    }

    let basis = alpha1_basis()?;
    let two = ScaleR::from_int(2);
    let three = ScaleR::from_int(3);
    let four = ScaleR::from_int(4);
    let mut hess = vec![vec![ScaleR::ZERO; 12]; 12];
    for b in &basis {
        let a = dot_z(b, &w);
        let a2 = a.abs2();
        let mut d = [ScaleZ::ZERO; 12];
        for idx in 0..6 {
            let bc = b[idx].conj();
            d[2 * idx] = bc;
            d[2 * idx + 1] = bc * ScaleZ::IMAG;
        }
        for i in 0..12 {
            for j in 0..=i {
                let term = (two * a2 * d[i].real_inner(d[j])
                    + four * a.real_inner(d[i]) * a.real_inner(d[j]))
                .checked_div(three)?;
                hess[i][j] = hess[i][j] + term;
            }
        }
    }
    let mut u = [ScaleZ::ZERO; 12];
    for idx in 0..6 {
        let wc = w[idx].conj();
        u[2 * idx] = wc;
        u[2 * idx + 1] = wc * ScaleZ::IMAG;
    }
    let e = narrow.agreement;
    for i in 0..12 {
        for j in 0..=i {
            let mut val = hess[i][j] + u[i].real_inner(u[j]);
            if i == j {
                val = val - two * e;
            }
            hess[i][j] = val;
            hess[j][i] = val;
        }
    }

    let curvature = BigRational::new(BigInt::from(3963), BigInt::from(100_000));
    let curv_r = ScaleR::from_rational(&curvature)?;
    let mut shifted = hess;
    for i in 0..12 {
        shifted[i][i] = shifted[i][i] - curv_r;
    }
    let pivs = pd_pivots(&shifted)?;
    if pivs.len() != 12 {
        return Err("verify_near did not produce 12 positive pivots".to_string());
    }

    let e_cap = BigRational::new(BigInt::from(171), BigInt::from(1000));
    if e.hi_rational() >= e_cap {
        return Err("verify_near stationary upper bound >= 171/1000".to_string());
    }
    let ccap = BigRational::new(BigInt::from(95), BigInt::from(100));
    let corr = BigRational::new(BigInt::from(202), BigInt::from(1000));
    let sixth = BigRational::new(BigInt::from(1), BigInt::from(6));
    let five_eighteenth = BigRational::new(BigInt::from(5), BigInt::from(18));
    let corr_m = &corr - &sixth;
    if &corr_m * &corr_m <= (&e_cap - &sixth) * &five_eighteenth {
        return Err("verify_near corr inequality failed".to_string());
    }
    if &ccap * &ccap <= BigRational::from_integer(BigInt::from(16)) * &corr * &five_eighteenth {
        return Err("verify_near ccap inequality failed".to_string());
    }
    let cap = cap_override
        .cloned()
        .unwrap_or_else(|| BigRational::new(BigInt::from(415), BigInt::from(10_000)));
    let near_slack = &curvature - &ccap * &cap - (&e_cap - &sixth) * &cap * &cap;
    let target = BigRational::new(BigInt::from(1), BigInt::from(6000));
    let one_p_cap2 = BigRational::one() + &cap * &cap;
    if near_slack <= &target * &one_p_cap2 * &one_p_cap2 {
        return Err("verify_near local state slack failed".to_string());
    }

    // Bloch sphere bounds on D
    let mat_d = &inner.matrix_d;
    let sphere_all = BigRational::new(BigInt::from(13), BigInt::from(1000));
    let support_rat = BigRational::new(inner.support_lower.to_bigint(), scale_bigint());
    if support_rat <= sphere_all {
        return Err("verify_near sphere support <= 13/1000".to_string());
    }
    let minor_cap = BigRational::new(BigInt::from(44), BigInt::from(1000));
    let uu = ScaleR::from_rational(&minor_cap)?;
    if mat_d[0][0].lo <= uu.hi
        || !((mat_d[0][0] - uu) * (mat_d[1][1] - uu) - mat_d[0][1] * mat_d[1][0])
            .lo
            .is_positive()
    {
        return Err("verify_near 2x2 minor_cap bound failed".to_string());
    }
    let cross = BigRational::new(BigInt::from(13), BigInt::from(1000));
    let cross_lhs = (four * (mat_d[0][2] * mat_d[0][2] + mat_d[1][2] * mat_d[1][2])).hi_rational();
    if cross_lhs >= &cross * &cross {
        return Err("verify_near cross coupling bound failed".to_string());
    }
    if !mat_d[2][2].lo.is_positive() {
        return Err("verify_near D[2][2] not strictly positive".to_string());
    }

    // 5 projected transverse gradient norms
    let jw = [
        -w[3].conj(),
        -w[4].conj(),
        -w[5].conj(),
        w[0].conj(),
        w[1].conj(),
        w[2].conj(),
    ];
    let mut gs = [[ScaleZ::ZERO; 6]; 5];
    for b in &basis {
        let c = dot_z(b, &w);
        let d = dot_z(b, &jw);
        let weights = [
            ScaleZ::from_re(two * c.abs2()) * d,
            c * c * d.conj(),
            ScaleZ::from_re(two * d.abs2()) * c,
            d * d * c.conj(),
            ScaleZ::from_re(d.abs2()) * d,
        ];
        for (v_idx, weight) in weights.iter().enumerate() {
            let r = weight.checked_div_real(three)?;
            for i in 0..6 {
                gs[v_idx][i] = gs[v_idx][i] + b[i] * r;
            }
        }
    }
    let mut norms = [ScaleR::ZERO; 5];
    for (idx, v) in gs.iter().enumerate() {
        let cw = dot_z(&w, v);
        let cv = dot_z(&jw, v);
        let mut orth_sq = ScaleR::ZERO;
        for i in 0..6 {
            let z = v[i] - w[i] * cw - jw[i] * cv;
            orth_sq = orth_sq + z.abs2();
        }
        norms[idx] = orth_sq.sqrt()?;
    }
    let a_bound = BigRational::new(BigInt::from(11_022), BigInt::from(100_000));
    let b_bound = BigRational::new(BigInt::from(13_805), BigInt::from(100_000));
    if norms[0].hi_rational() + norms[1].hi_rational() >= a_bound {
        return Err("verify_near transverse norm A1 bound failed".to_string());
    }
    if norms[2].hi_rational() + norms[3].hi_rational() >= b_bound {
        return Err("verify_near transverse norm B bound failed".to_string());
    }
    if norms[4].hi_rational() >= a_bound {
        return Err("verify_near transverse norm A2 bound failed".to_string());
    }

    let delta = BigRational::new(BigInt::from(7), BigInt::from(600));
    let tm = BigRational::new(BigInt::from(117), BigInt::from(10_000));
    let q0 = BigRational::new(BigInt::from(397), BigInt::from(10_000));
    let q1 = BigRational::new(BigInt::from(13), BigInt::from(100));
    let d2 = &delta * &delta;
    let tm2 = &tm * &tm;
    if &d2 / (BigRational::one() - &d2) >= tm2 {
        return Err("verify_near delta/tm inequality failed".to_string());
    }
    let q0_2 = &q0 * &q0;
    if (&q0_2 + &tm2) / (BigRational::one() - &q0_2) >= &cap * &cap {
        return Err("verify_near (q0, tm) cap inequality failed".to_string());
    }
    let loss = |q: &BigRational| -> BigRational {
        let t_over_q = &tm / q;
        BigRational::from_integer(BigInt::from(4)) * &tm * (&a_bound / q + &b_bound)
            + &e_cap * (BigRational::from_integer(BigInt::from(2)) + &tm2) * &t_over_q * &t_over_q
    };
    let four_q = BigRational::from_integer(BigInt::from(4));
    let barrier1 = &four_q * (&minor_cap * (BigRational::one() - &q1 * &q1) - &cross * &q1);
    let barrier2 = &four_q * &sphere_all;
    let mid_slack = barrier1 - loss(&q0);
    let far_slack = barrier2 - loss(&q1);
    let one_p_tm2 = BigRational::one() + &tm2;
    let rhs_slack = &target * &d2 * &one_p_tm2 * &one_p_tm2;
    for (q, slack) in [(&q0, &mid_slack), (&q1, &far_slack)] {
        if slack * q * q <= rhs_slack {
            return Err("verify_near mid/far slack inequality failed".to_string());
        }
    }
    Ok(cap)
}

// ---------------------------------------------------------------------------
// Step B3: Exact Symmetry Confirm (`verify_caps::confirm`) & Degree-8 Exterior
// ---------------------------------------------------------------------------

fn phase_add(a: (i32, i32), b: (i32, i32)) -> (i32, i32) {
    ((a.0 + b.0).rem_euclid(24), a.1 + b.1)
}

fn phase_neg(a: (i32, i32)) -> (i32, i32) {
    ((-a.0).rem_euclid(24), -a.1)
}

/// Phase table over `zeta_24^k * ((-1+2i)/sqrt(5))^t` for frames `H` and `K`.
/// Matches `search/exterior/verify_caps.py::table`.
fn caps_phase_tables() -> ([[(i32, i32); 6]; 6], [[(i32, i32); 6]; 6]) {
    let mut h_tab = [[(0i32, 0i32); 6]; 6];
    let mut k_tab = [[(0i32, 0i32); 6]; 6];
    for j in 0..6 {
        for i in 0..6 {
            let p = match exact_gaussian_h(i, j) {
                (1, 0) => 0,
                (0, 1) => 6,
                (-1, 0) => 12,
                (0, -1) => 18,
                other => panic!("unexpected Gaussian entry {other:?}"),
            };
            h_tab[j][i] = (p, 0);
        }
    }
    for j in 0..6 {
        let v = (j % 3) as i32;
        let phi = if v == 0 {
            (0, 1)
        } else {
            ((3 - 8 * v).rem_euclid(24), 0)
        };
        for i in 0..6 {
            let base = ((8 * (i % 3) as i32 * v).rem_euclid(24), 0);
            let add_p = if i >= 3 {
                phase_add(phi, (if j >= 3 { 12 } else { 0 }, 0))
            } else {
                (0, 0)
            };
            k_tab[j][i] = phase_add(base, add_p);
        }
    }
    (h_tab, k_tab)
}

/// Exact monomial symmetry verifier matching `search/exterior/verify_caps.py::confirm`.
pub(crate) fn verify_caps_confirm(
    p: &[usize; 6],
    d: &[(i32, i32); 6],
    anti: bool,
) -> Result<(), String> {
    let mut sorted = *p;
    sorted.sort_unstable();
    if sorted != [0, 1, 2, 3, 4, 5] {
        return Err("verify_caps_confirm: p is not a permutation of 0..6".to_string());
    }
    let (h_tab, k_tab) = caps_phase_tables();
    for frame in [&h_tab, &k_tab] {
        let mut seen = [false; 6];
        for col in frame {
            let mut image = [(0i32, 0i32); 6];
            for (i, &k) in p.iter().enumerate() {
                let c_i = if anti { phase_neg(col[i]) } else { col[i] };
                image[k] = phase_add(d[i], c_i);
            }
            let common = phase_neg(image[0]);
            let mut line = [(0i32, 0i32); 6];
            for i in 0..6 {
                line[i] = phase_add(image[i], common);
            }
            let mut match_idx: Option<usize> = None;
            let mut match_count = 0usize;
            for (j, target) in frame.iter().enumerate() {
                let t0 = phase_neg(target[0]);
                let mut ok = true;
                for i in 0..6 {
                    if phase_add(target[i], t0) != line[i] {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    match_idx = Some(j);
                    match_count += 1;
                }
            }
            if match_count != 1 {
                return Err(format!(
                    "verify_caps_confirm expected unique match, got {match_count}"
                ));
            }
            seen[match_idx.unwrap()] = true;
        }
        if !seen.iter().all(|&b| b) {
            return Err("verify_caps_confirm image is not a bijection".to_string());
        }
    }
    Ok(())
}

struct ExteriorShape {
    den: i128,
    centers: Vec<[(i128, i128); 6]>,
    cubics: Vec<Vec<(i128, i128)>>,
}

fn parse_exterior_shape(raw: &[u8]) -> Result<ExteriorShape, String> {
    let val = parse_json(raw)?;
    let den = val.get("den")?.as_i128()?;
    let eta = val.get("eta")?.as_exact_rational()?;
    let rad2 = val.get("radius_squared")?.as_exact_rational()?;
    if eta != BigRational::new(BigInt::from(1), BigInt::from(1_000_000)) {
        return Err("exterior-shape eta != 10^-6".to_string());
    }
    if rad2 != BigRational::new(BigInt::from(1), BigInt::from(1000)) {
        return Err("exterior-shape radius_squared != 1/1000".to_string());
    }
    let centers_arr = val.get("centers")?.as_array()?;
    let cubics_arr = val.get("cubics")?.as_array()?;
    if centers_arr.len() != 4 || cubics_arr.len() != 4 {
        return Err("exterior-shape must have 4 centers and 4 cubics".to_string());
    }
    let mut centers = Vec::with_capacity(4);
    for c in centers_arr {
        let arr = c.as_array()?;
        if arr.len() != 6 {
            return Err("exterior-shape center length != 6".to_string());
        }
        let mut row = [(0i128, 0i128); 6];
        for (i, pair) in arr.iter().enumerate() {
            let p = pair.as_array()?;
            row[i] = (p[0].as_i128()?, p[1].as_i128()?);
        }
        centers.push(row);
    }
    let mut cubics = Vec::with_capacity(4);
    for u in cubics_arr {
        let arr = u.as_array()?;
        if arr.len() != 56 {
            return Err("exterior-shape cubic length != 56".to_string());
        }
        let mut row = Vec::with_capacity(56);
        for pair in arr {
            let p = pair.as_array()?;
            row.push((p[0].as_i128()?, p[1].as_i128()?));
        }
        cubics.push(row);
    }
    Ok(ExteriorShape {
        den,
        centers,
        cubics,
    })
}

fn exterior_modifier(
    coeff: &mut HashMap<(MonoKey, MonoKey), ScaleZ>,
    shape: &ExteriorShape,
) -> Result<(), String> {
    let cube_t = mons_tuples(3);
    let cube_k: Vec<MonoKey> = cube_t
        .iter()
        .map(|t| mono_from_indices(t).expect("cube mono"))
        .collect();
    let cube_sum: Vec<usize> = cube_k.iter().map(|&k| mono_index_sum(k)).collect();

    let gm_b = |a: (&BigInt, &BigInt), b: (&BigInt, &BigInt)| -> (BigInt, BigInt) {
        (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
    };

    for (center, cubic) in shape.centers.iter().zip(shape.cubics.iter()) {
        let mut cn = BigInt::zero();
        let mut c_big = Vec::with_capacity(6);
        for &(a, b) in center {
            let ab = BigInt::from(a);
            let bb = BigInt::from(b);
            cn += &ab * &ab + &bb * &bb;
            c_big.push((ab, bb));
        }
        let u_big: Vec<(BigInt, BigInt)> = cubic
            .iter()
            .map(|&(a, b)| (BigInt::from(a), BigInt::from(b)))
            .collect();

        // Precompute (999*cn*(i==j) - 1000*Re(conj(C[i])*C[j]), -1000*Im(...))
        let mut form: [[(BigInt, BigInt); 6]; 6] =
            std::array::from_fn(|_| std::array::from_fn(|_| (BigInt::zero(), BigInt::zero())));
        let thousand = BigInt::from(1000u32);
        let n999 = BigInt::from(999u32);
        for i in 0..6 {
            let ci_conj = (c_big[i].0.clone(), -&c_big[i].1);
            for j in 0..6 {
                let (x, y) = gm_b((&ci_conj.0, &ci_conj.1), (&c_big[j].0, &c_big[j].1));
                let mut re = -&thousand * &x;
                if i == j {
                    re += &n999 * &cn;
                }
                let im = -&thousand * &y;
                form[i][j] = (re, im);
            }
        }

        let mut total: HashMap<(MonoKey, MonoKey), (BigInt, BigInt)> = HashMap::with_capacity(4096);
        for pi in 0..56 {
            let pk = cube_k[pi];
            let ps = cube_sum[pi];
            let up = &u_big[pi];
            for qi in 0..56 {
                let qk = cube_k[qi];
                let qs = cube_sum[qi];
                let uq_c = (&u_big[qi].0, -&u_big[qi].1);
                let (mr, mi) = gm_b((&up.0, &up.1), (uq_c.0, &uq_c.1));
                for i in 0..6 {
                    let start_j = (ps + i + 30 - qs) % 3;
                    let mut j = start_j;
                    while j < 6 {
                        let (ref fr, ref fi) = form[i][j];
                        let (gr, gi) = gm_b((&mr, &mi), (fr, fi));
                        let key = (pk + MONO_UNIT[i], qk + MONO_UNIT[j]);
                        let e = total
                            .entry(key)
                            .or_insert_with(|| (BigInt::zero(), BigInt::zero()));
                        e.0 -= BigInt::from(3u32) * gr;
                        e.1 -= BigInt::from(3u32) * gi;
                        j += 3;
                    }
                }
            }
        }
        let den_b = BigInt::from(shape.den);
        let divisor = BigInt::from(1_000_000_000u64) * &cn * &den_b * &den_b;
        for (m, (a, b)) in total {
            let z = ScaleZ::new(
                ScaleR::from_ratio_bigint(&a, &divisor)?,
                ScaleR::from_ratio_bigint(&b, &divisor)?,
            );
            let e = coeff.entry(m).or_insert(ScaleZ::ZERO);
            *e = *e + z;
        }
    }
    Ok(())
}

fn check_exterior_centers(
    narrow: &LocalStationaryBox,
    shape: &ExteriorShape,
    cap_radius: &BigRational,
    drop_one_orbit_ray: bool,
) -> Result<(usize, usize, BigRational, BigRational), String> {
    let axes = [0usize, 1, 3, 4, 5];
    let mut x = [ScaleZ::ZERO; 6];
    for (ai, &idx) in axes.iter().enumerate() {
        let re = ScaleR::from_raw(
            narrow.center[2 * ai].lo.sub_val(narrow.rad),
            narrow.center[2 * ai].hi.add_val(narrow.rad),
        );
        let im = ScaleR::from_raw(
            narrow.center[2 * ai + 1].lo.sub_val(narrow.rad),
            narrow.center[2 * ai + 1].hi.add_val(narrow.rad),
        );
        x[idx] = ScaleZ::new(re, im);
    }
    x[2] = ScaleZ::ONE;

    let perm = |t: &[ScaleZ; 6]| -> [ScaleZ; 6] { [t[0], t[2], t[1], t[5], t[4], t[3]] };
    let jj = |t: &[ScaleZ; 6]| -> [ScaleZ; 6] {
        [
            -t[4].conj(),
            -t[3].conj(),
            -t[5].conj(),
            t[1].conj(),
            t[0].conj(),
            t[2].conj(),
        ]
    };

    let rt3 = ScaleR::from_int(3).sqrt()?;
    let roots = omega_roots()?;
    let seeds = [x, perm(&x), jj(&x), jj(&perm(&x))];

    let mut worst = I256::ZERO;
    let mut orbit: Vec<[ScaleZ; 6]> = Vec::with_capacity(12);
    for (y, raw_c) in seeds.iter().zip(shape.centers.iter()) {
        let mut c = [ScaleZ::ZERO; 6];
        for i in 0..6 {
            c[i] = ScaleZ::new(
                ScaleR::from_ratio_i128(raw_c[i].0, shape.den)?,
                ScaleR::from_ratio_i128(raw_c[i].1, shape.den)?,
            );
        }
        let mut yhat = [ScaleZ::ZERO; 6];
        for b in 0..2 {
            for k in 0..3 {
                let mut acc = ScaleZ::ZERO;
                for j in 0..3 {
                    let idx = (3 - (j * k) % 3) % 3;
                    acc = acc + y[3 * b + j] * roots[idx];
                }
                yhat[3 * b + k] = acc.checked_div_real(rt3)?;
            }
        }
        for t in 0..3 {
            let mut img = [ScaleZ::ZERO; 6];
            for j in 0..6 {
                img[j] = yhat[j] * roots[(j * t) % 3];
            }
            orbit.push(img);
        }
        let dist2 = ScaleR::ONE
            - dot_z(&c, &yhat)
                .abs2()
                .checked_div(dot_z(&c, &c).r * dot_z(&yhat, &yhat).r)?;
        if dist2.hi > worst {
            worst = dist2.hi;
        }
    }

    let tol_1e14 = ScaleR::from_ratio_i128(1, 100_000_000_000_000)?;
    if worst >= tol_1e14.lo {
        return Err("exterior center chordal distance squared >= 10^-14".to_string());
    }

    let d = ScaleR::from_ratio_i128(1, 1000)?.sqrt()? + ScaleR::from_ratio_i128(1, 10_000_000)?;
    let tangent = d.checked_div((ScaleR::ONE - d * d).sqrt()?)?;
    let cap_r = ScaleR::from_rational(cap_radius)?;
    if tangent.hi >= cap_r.lo {
        return Err(format!(
            "exterior cap tangent upper {} >= local cap radius {}",
            format_rational(&tangent.hi_rational()),
            format_rational(cap_radius)
        ));
    }

    if drop_one_orbit_ray {
        orbit.pop();
    }
    if orbit.len() != 12 {
        return Err(format!(
            "expected 12 distinct orbit rays, got {}",
            orbit.len()
        ));
    }
    let mut pair_count = 0usize;
    let mut max_overlap = I256::ZERO;
    for i in 0..orbit.len() {
        let ni = dot_z(&orbit[i], &orbit[i]).r;
        for j in (i + 1)..orbit.len() {
            let nj = dot_z(&orbit[j], &orbit[j]).r;
            let ov = dot_z(&orbit[i], &orbit[j]).abs2().checked_div(ni * nj)?;
            if ov.hi > max_overlap {
                max_overlap = ov.hi;
            }
            pair_count += 1;
        }
    }
    let lim_99 = ScaleR::from_ratio_i128(99, 100)?;
    if pair_count != 66 || max_overlap >= lim_99.lo {
        return Err(format!(
            "orbit pairwise separation check failed (pairs={pair_count})"
        ));
    }
    Ok((
        orbit.len(),
        pair_count,
        tangent.hi_rational(),
        BigRational::new(max_overlap.to_bigint(), scale_bigint()),
    ))
}

/// Core fixed-`alpha = 1` global theorem replay (Steps B1, B2, B3), reused verbatim
/// by BOTH `boundary.zip` and `family-minimum.zip`!
pub(crate) fn verify_fixed_alpha_core<A: ArchiveSource>(
    archive: &A,
    mutations: &BoundaryMutations,
) -> Result<FixedAlphaCoreResult, String> {
    // Confirm the three exact monomial symmetry generators S, T, J.
    let unit = [(0i32, 0i32); 6];
    verify_caps_confirm(&[0, 2, 1, 5, 4, 3], &unit, false)?;
    verify_caps_confirm(&[1, 2, 0, 4, 5, 3], &unit, false)?;
    let jp = [4usize, 3, 5, 1, 0, 2];
    let jd = [(0, 0), (0, 0), (0, 0), (12, 0), (12, 0), (12, 0)];
    verify_caps_confirm(&jp, &jd, true)?;

    // Step B1
    let narrow = run_local_boundary(archive, 41)?;
    let wide = run_local_boundary(archive, 4)?;
    verify_boundary_symmetry(&narrow, &wide)?;

    // Step B2
    let inner = verify_inner(&narrow)?;
    let cap_radius = verify_near(&narrow, &inner, mutations.override_cap_radius.as_ref())?;

    // Step B3
    let shape_raw =
        archive.read_member("2026-11-30/MUB6-alpha1-global/gram/exterior-shape.json")?;
    let shape = parse_exterior_shape(&shape_raw)?;
    let (
        equality_rays,
        pairwise_separations_checked,
        cap_tangent_upper,
        max_distinct_overlap_sq_upper,
    ) = check_exterior_centers(&narrow, &shape, &cap_radius, mutations.drop_one_orbit_ray)?;

    let basis = alpha1_basis()?;
    let clock_vec = clock_transform(&basis)?;
    let clock_rays: [[ScaleZ; 6]; 18] = clock_vec
        .try_into()
        .map_err(|_| "clock_rays len mismatch".to_string())?;
    let card_raw =
        archive.read_member("2026-11-30/MUB6-alpha1-global/gram/exterior-card.json.gz")?;
    let ext = verify_gram_gz_bytes(
        &card_raw,
        &clock_rays,
        Some(|coeff: &mut HashMap<(MonoKey, MonoKey), ScaleZ>| exterior_modifier(coeff, &shape)),
        0,
    )?;
    if ext.block_dimensions != [147, 147, 147, 112, 112, 112, 42, 42, 42] {
        return Err(format!(
            "unexpected degree-8 block dimensions: {:?}",
            ext.block_dimensions
        ));
    }
    let ext_lower = ext.pure_state_lower_bound.lo_rational();
    if ext_lower <= narrow.agreement.hi_rational() {
        return Err("degree-8 exterior lower bound <= stationary agreement upper".to_string());
    }

    Ok(FixedAlphaCoreResult {
        narrow,
        wide,
        exterior_degree8_lower: ext_lower,
        equality_rays,
        pairwise_separations_checked,
        cap_tangent_upper,
        max_distinct_overlap_sq_upper,
    })
}

// ---------------------------------------------------------------------------
// Step B4: Fast 4-Cell Degree-6 Exterior Cover (`localizer.json` + `cell-0..3`)
// ---------------------------------------------------------------------------

pub(crate) struct LocalizerRow {
    pub frames: [usize; 3],
    pub anti: bool,
    pub p: [usize; 6],
    pub q: usize,
    pub clock_ray: [(i128, i128); 6],
}

pub(crate) enum LocalizerTermKind {
    Cap(usize),
    Comparison(usize, usize),
}

pub(crate) struct LocalizerTerm {
    pub weight: [(i128, i128); 36],
    pub kind: LocalizerTermKind,
}

pub(crate) struct LocalizerConfig {
    pub q_scale: i128,
    pub radius: (i128, i128),
    pub epsilon: (i128, i128),
    pub groups: [[usize; 3]; 4],
    pub rows: Vec<LocalizerRow>,
    pub cells: Vec<Vec<LocalizerTerm>>,
}

pub(crate) fn parse_and_check_localizer(raw: &[u8]) -> Result<LocalizerConfig, String> {
    let json = parse_json(raw)?;
    let q_scale = json.get("Q")?.as_i128()?;
    if q_scale <= 0 {
        return Err("localizer Q <= 0".to_string());
    }
    let rad_arr = json.get("radius")?.as_array()?;
    let eps_arr = json.get("epsilon")?.as_array()?;
    if rad_arr.len() != 2 || eps_arr.len() != 2 {
        return Err("localizer radius/epsilon length != 2".to_string());
    }
    let radius = (rad_arr[0].as_i128()?, rad_arr[1].as_i128()?);
    let epsilon = (eps_arr[0].as_i128()?, eps_arr[1].as_i128()?);

    let groups_arr = json.get("groups")?.as_array()?;
    if groups_arr.len() != 4 {
        return Err("localizer groups len != 4".to_string());
    }
    let mut groups = [[0usize; 3]; 4];
    let mut flat_groups = Vec::with_capacity(12);
    for (gi, g) in groups_arr.iter().enumerate() {
        let ga = g.as_array()?;
        if ga.len() != 3 {
            return Err("localizer group len != 3".to_string());
        }
        for k in 0..3 {
            let v = ga[k].as_usize()?;
            groups[gi][k] = v;
            flat_groups.push(v);
        }
    }
    flat_groups.sort_unstable();
    if flat_groups != (0..12).collect::<Vec<_>>() {
        return Err("localizer groups do not partition 0..12".to_string());
    }

    let rows_arr = json.get("rows")?.as_array()?;
    if rows_arr.len() != 12 {
        return Err("localizer rows len != 12".to_string());
    }
    let mut rows = Vec::with_capacity(12);
    for r in rows_arr {
        let tf = r.get("transform")?;
        let fr = tf.get("frames")?.as_array()?;
        if fr.len() != 3 {
            return Err("localizer transform frames len != 3".to_string());
        }
        let frames = [fr[0].as_usize()?, fr[1].as_usize()?, fr[2].as_usize()?];
        let anti = tf.get("anti")?.as_bool()?;
        let p_arr = tf.get("p")?.as_array()?;
        if p_arr.len() != 6 {
            return Err("localizer transform p len != 6".to_string());
        }
        let mut p = [0usize; 6];
        for i in 0..6 {
            p[i] = p_arr[i].as_usize()?;
        }
        let q = tf.get("q")?.as_usize()?;
        let cr_arr = r.get("clock_ray")?.as_array()?;
        if cr_arr.len() != 6 {
            return Err("localizer clock_ray len != 6".to_string());
        }
        let mut clock_ray = [(0i128, 0i128); 6];
        for i in 0..6 {
            let pair = cr_arr[i].as_array()?;
            clock_ray[i] = (pair[0].as_i128()?, pair[1].as_i128()?);
        }
        rows.push(LocalizerRow {
            frames,
            anti,
            p,
            q,
            clock_ray,
        });
    }

    let cells_arr = json.get("cells")?.as_array()?;
    if cells_arr.len() != 4 {
        return Err("localizer cells len != 4".to_string());
    }
    let mut cells = Vec::with_capacity(4);
    for (ci, cell_val) in cells_arr.iter().enumerate() {
        let terms_arr = cell_val.as_array()?;
        let mut terms = Vec::with_capacity(terms_arr.len());
        for t in terms_arr {
            let obj = t.as_object()?;
            let w_arr = t.get("weight")?.as_array()?;
            if w_arr.len() != 36 {
                return Err("localizer term weight len != 36".to_string());
            }
            let mut weight = [(0i128, 0i128); 36];
            for i in 0..36 {
                let pair = w_arr[i].as_array()?;
                weight[i] = (pair[0].as_i128()?, pair[1].as_i128()?);
            }
            let kind = if let Some(cap_v) = obj.get("cap") {
                let idx = cap_v.as_usize()?;
                if idx >= 12 {
                    return Err(format!("localizer cap index {idx} >= 12"));
                }
                LocalizerTermKind::Cap(idx)
            } else if let Some(cmp_v) = obj.get("comparison") {
                let ca = cmp_v.as_array()?;
                if ca.len() != 2 {
                    return Err("localizer comparison len != 2".to_string());
                }
                let lhs = ca[0].as_usize()?;
                let rhs = ca[1].as_usize()?;
                if lhs != ci || rhs >= 4 {
                    return Err(format!(
                        "localizer comparison ({lhs}, {rhs}) invalid for cell {ci}"
                    ));
                }
                LocalizerTermKind::Comparison(lhs, rhs)
            } else {
                return Err("localizer term has neither cap nor comparison".to_string());
            };
            terms.push(LocalizerTerm { weight, kind });
        }
        cells.push(terms);
    }

    Ok(LocalizerConfig {
        q_scale,
        radius,
        epsilon,
        groups,
        rows,
        cells,
    })
}

/// Compute exact denominator-cleared bidegree-(3, 3) coefficients of a localizer cell.
/// Matches `search/exterior/localizer.py::exact_coefficients`.
pub(crate) fn localizer_exact_coefficients(
    cfg: &LocalizerConfig,
    cell: usize,
) -> (HashMap<(MonoKey, MonoKey), (BigInt, BigInt)>, BigInt) {
    let num = BigInt::from(cfg.radius.0);
    let den = BigInt::from(cfg.radius.1);
    let den2 = &den * &den;
    let den2_m_num2 = &den2 - &num * &num;
    let eps = BigInt::from(cfg.epsilon.0);
    let epsden = BigInt::from(cfg.epsilon.1);
    let q_big = BigInt::from(cfg.q_scale);

    let gmul = |a: (&BigInt, &BigInt), b: (&BigInt, &BigInt)| -> (BigInt, BigInt) {
        (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
    };

    let mut out: HashMap<(MonoKey, MonoKey), (BigInt, BigInt)> = HashMap::with_capacity(2048);
    for term in &cfg.cells[cell] {
        let b_big: Vec<(BigInt, BigInt)> = term
            .weight
            .iter()
            .map(|&(x, y)| (BigInt::from(x), BigInt::from(y)))
            .collect();
        for j in 0..6 {
            for k in 0..6 {
                let form_opt: Option<(BigInt, BigInt)> = match term.kind {
                    LocalizerTermKind::Cap(cap_idx) => {
                        let u = &cfg.rows[cap_idx].clock_ray;
                        let mut n_sq = BigInt::zero();
                        for &(x, y) in u {
                            let xb = BigInt::from(x);
                            let yb = BigInt::from(y);
                            n_sq += &xb * &xb + &yb * &yb;
                        }
                        let uj_c = (BigInt::from(u[j].0), -BigInt::from(u[j].1));
                        let uk = (BigInt::from(u[k].0), BigInt::from(u[k].1));
                        let (zr, zi) = gmul((&uj_c.0, &uj_c.1), (&uk.0, &uk.1));
                        let mut re = -&den2 * &zr;
                        if j == k {
                            re += &den2_m_num2 * &n_sq;
                        }
                        let im = -&den2 * &zi;
                        Some((re, im))
                    }
                    LocalizerTermKind::Comparison(lhs, rhs) => {
                        if j % 3 != k % 3 {
                            None
                        } else {
                            let mut rr = BigInt::zero();
                            let mut ii = BigInt::zero();
                            for &(sgn, gidx) in &[(1i32, lhs), (-1i32, rhs)] {
                                for &h in &cfg.groups[gidx] {
                                    let u = &cfg.rows[h].clock_ray;
                                    let uj_c = (BigInt::from(u[j].0), -BigInt::from(u[j].1));
                                    let uk = (BigInt::from(u[k].0), BigInt::from(u[k].1));
                                    let (a, d) = gmul((&uj_c.0, &uj_c.1), (&uk.0, &uk.1));
                                    if sgn > 0 {
                                        rr += a;
                                        ii += d;
                                    } else {
                                        rr -= a;
                                        ii -= d;
                                    }
                                }
                            }
                            Some((&den2 * rr, &den2 * ii))
                        }
                    }
                };

                let Some((fr, fi)) = form_opt else {
                    continue;
                };
                if fr.is_zero() && fi.is_zero() {
                    continue;
                }

                for s in 0..6 {
                    for t in 0..6 {
                        let a_idx = s * 6 + t;
                        let (ref ar, ref ai) = b_big[a_idx];
                        if ar.is_zero() && ai.is_zero() {
                            continue;
                        }
                        let (far, fai) = gmul((&fr, &fi), (ar, ai));
                        for v in 0..6 {
                            for w in 0..6 {
                                if (s + w + j + 18 - t - v - k) % 3 != 0 {
                                    continue;
                                }
                                let bv_idx = v * 6 + w;
                                let (ref bvr, ref bvi) = b_big[bv_idx];
                                if bvr.is_zero() && bvi.is_zero() {
                                    continue;
                                }
                                let neg_bvi = -bvi;
                                let (hr, hi) = gmul((&far, &fai), (bvr, &neg_bvi));
                                let p_key = MONO_UNIT[s] + MONO_UNIT[w] + MONO_UNIT[j];
                                let q_key = MONO_UNIT[t] + MONO_UNIT[v] + MONO_UNIT[k];
                                let entry = out
                                    .entry((p_key, q_key))
                                    .or_insert_with(|| (BigInt::zero(), BigInt::zero()));
                                entry.0 -= &eps * hr;
                                entry.1 -= &eps * hi;
                            }
                        }
                    }
                }
            }
        }
    }
    let total_den = &den2 * q_big.pow(4) * &epsden;
    (out, total_den)
}

pub(crate) fn add_localizer_exact(
    coeff: &mut HashMap<(MonoKey, MonoKey), ScaleZ>,
    cfg: &LocalizerConfig,
    cell: usize,
    mult: i128,
) -> Result<(), String> {
    let (raw, den) = localizer_exact_coefficients(cfg, cell);
    let m_z = ScaleZ::from_int(mult, 0);
    for (pq, (x, y)) in raw {
        let z = ScaleZ::new(
            ScaleR::from_ratio_bigint(&x, &den)?,
            ScaleR::from_ratio_bigint(&y, &den)?,
        );
        let scaled = if mult == 1 { z } else { m_z * z };
        let e = coeff.entry(pq).or_insert(ScaleZ::ZERO);
        *e = *e + scaled;
    }
    Ok(())
}

fn verify_caps_localizer(narrow: &LocalStationaryBox, cfg: &LocalizerConfig) -> Result<(), String> {
    let (num, den) = cfg.radius;
    if num <= 0 || den <= 0 || num * 600 * 10_000_000 + 600 * den >= 7 * den * 10_000_000 {
        return Err("verify_caps radius/7/600 inequality failed".to_string());
    }
    if cfg.epsilon.0 <= 0 || cfg.epsilon.1 <= 0 {
        return Err("verify_caps epsilon not strictly positive".to_string());
    }

    let axes = [0usize, 1, 3, 4, 5];
    let mut raw_w = [ScaleZ::ZERO; 6];
    for (ai, &idx) in axes.iter().enumerate() {
        let re = ScaleR::from_raw(
            narrow.center[2 * ai].lo.sub_val(narrow.rad),
            narrow.center[2 * ai].hi.add_val(narrow.rad),
        );
        let im = ScaleR::from_raw(
            narrow.center[2 * ai + 1].lo.sub_val(narrow.rad),
            narrow.center[2 * ai + 1].hi.add_val(narrow.rad),
        );
        raw_w[idx] = ScaleZ::new(re, im);
    }
    raw_w[2] = ScaleZ::ONE;
    let w_norm = norm2_z(&raw_w).sqrt()?;
    let mut w = [ScaleZ::ZERO; 6];
    for i in 0..6 {
        w[i] = raw_w[i].checked_div_real(w_norm)?;
    }

    let roots = omega_roots()?;
    let rt3 = ScaleR::from_int(3).sqrt()?;
    let units = [
        ScaleZ::ONE,
        ScaleZ::IMAG,
        ScaleZ::from_int(-1, 0),
        ScaleZ::from_int(0, -1),
    ];
    let (h_tab, _) = caps_phase_tables();
    let fid_thresh =
        ScaleR::ONE - ScaleR::ONE.checked_div(ScaleR::from_int(100_000_000_000_000))?;
    let q_r = ScaleR::from_int(cfg.q_scale);

    let mut images: Vec<[ScaleZ; 6]> = Vec::with_capacity(12);
    let mut monomials: Vec<([usize; 6], [(i32, i32); 6], bool)> = Vec::with_capacity(12);
    for row in &cfg.rows {
        if row.frames != [0, 1, 2] {
            return Err("verify_caps row frames != [0, 1, 2]".to_string());
        }
        let mut d = [(0i32, 0i32); 6];
        for (i, &j) in row.p.iter().enumerate() {
            let h0i = if row.anti {
                h_tab[0][i]
            } else {
                phase_neg(h_tab[0][i])
            };
            d[i] = phase_add(h_tab[row.q][j], h0i);
        }
        verify_caps_confirm(&row.p, &d, row.anti)?;
        let mut u = [ScaleZ::ZERO; 6];
        for (i, &j) in row.p.iter().enumerate() {
            if d[i].1 != 0 || d[i].0 % 6 != 0 {
                return Err("verify_caps phase not a 4th root of unity".to_string());
            }
            let wi = if row.anti { w[i].conj() } else { w[i] };
            u[j] = units[(d[i].0 / 6) as usize] * wi;
        }
        let mut f = [ScaleZ::ZERO; 6];
        for off in [0usize, 3] {
            for k in 0..3 {
                let mut acc = ScaleZ::ZERO;
                for j in 0..3 {
                    let idx = (3 - (j * k) % 3) % 3;
                    acc = acc + roots[idx] * u[off + j];
                }
                f[off + k] = acc.checked_div_real(rt3)?;
            }
        }
        let mut g = [ScaleZ::ZERO; 6];
        for i in 0..6 {
            g[i] =
                ScaleZ::from_int(row.clock_ray[i].0, row.clock_ray[i].1).checked_div_real(q_r)?;
        }
        let fid = dot_z(&f, &g).abs2().checked_div(dot_z(&g, &g).r)?;
        if fid.lo <= fid_thresh.hi {
            return Err("verify_caps fidelity <= 1 - 10^-14".to_string());
        }
        images.push(f);
        monomials.push((row.p, d, row.anti));
    }

    let shift = [1usize, 2, 0, 4, 5, 3];
    verify_caps_confirm(&shift, &[(0, 0); 6], false)?;

    let proj_key =
        |p: [usize; 6], d: [(i32, i32); 6], anti: bool| -> ([usize; 6], [(i32, i32); 6], bool) {
            let n0 = phase_neg(d[0]);
            let mut dn = [(0i32, 0i32); 6];
            for i in 0..6 {
                dn[i] = phase_add(d[i], n0);
            }
            (p, dn, anti)
        };

    let keys: BTreeSet<_> = monomials
        .iter()
        .map(|&(p, d, a)| proj_key(p, d, a))
        .collect();
    if keys.len() != 12 {
        return Err(format!(
            "verify_caps expected 12 projective keys, got {}",
            keys.len()
        ));
    }
    for &(p, d, a) in &monomials {
        let mut sp = [0usize; 6];
        for i in 0..6 {
            sp[i] = shift[p[i]];
        }
        if !keys.contains(&proj_key(sp, d, a)) {
            return Err("verify_caps keys not closed under clock shift".to_string());
        }
    }

    let half = ScaleR::ONE.checked_div(ScaleR::from_int(2))?;
    let mut max_overlap = I256::ZERO;
    for i in 0..images.len() {
        for j in 0..i {
            let ov = dot_z(&images[i], &images[j]).abs2().hi;
            if ov > max_overlap {
                max_overlap = ov;
            }
        }
    }
    if max_overlap >= half.lo {
        return Err("verify_caps max pairwise overlap >= 1/2".to_string());
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Step B5: Independent All-Integer Audit (`Field16`, `audit_exterior`,
// `full_exterior::positive_by_square`, `orbit`)
// ---------------------------------------------------------------------------

const FACTOR_16: [i64; 16] = [1, 2, 3, 6, 5, 10, 15, 30, -1, -2, -3, -6, -5, -10, -15, -30];

/// Exact element of the 16-dim number field `Q(sqrt(2), sqrt(3), sqrt(5), i)`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Field16([BigRational; 16]);

impl Field16 {
    fn zero() -> Self {
        Self(std::array::from_fn(|_| BigRational::zero()))
    }

    fn singleton(mask: usize, val: BigRational) -> Self {
        let mut arr = std::array::from_fn(|_| BigRational::zero());
        arr[mask] = val;
        Self(arr)
    }

    fn one() -> Self {
        Self::singleton(0, BigRational::one())
    }

    fn is_zero(&self) -> bool {
        self.0.iter().all(|c| c.is_zero())
    }

    fn add(&self, other: &Self) -> Self {
        Self(std::array::from_fn(|i| &self.0[i] + &other.0[i]))
    }

    fn scale(&self, c: &BigRational) -> Self {
        Self(std::array::from_fn(|i| &self.0[i] * c))
    }

    fn conj(&self) -> Self {
        Self(std::array::from_fn(|i| {
            if (i & 8) != 0 {
                -&self.0[i]
            } else {
                self.0[i].clone()
            }
        }))
    }

    fn mul(&self, other: &Self) -> Self {
        let mut out = Self::zero();
        for i in 0..16 {
            if self.0[i].is_zero() {
                continue;
            }
            for j in 0..16 {
                if other.0[j].is_zero() {
                    continue;
                }
                let k = i ^ j;
                let f = BigRational::from_integer(BigInt::from(FACTOR_16[i & j]));
                out.0[k] = &out.0[k] + &self.0[i] * &other.0[j] * f;
            }
        }
        out
    }
}

fn field16_dot(x: &[Field16; 6], y: &[Field16; 6]) -> Field16 {
    let mut acc = Field16::zero();
    for i in 0..6 {
        acc = acc.add(&x[i].conj().mul(&y[i]));
    }
    acc
}

/// Construct all 18 clock rays in `Q(sqrt2, sqrt3, sqrt5, i)` and verify all 171 MUB inner products.
/// Matches `independent_gram.py::clock_rays`.
fn field16_clock_rays() -> Result<Vec<[Field16; 6]>, String> {
    let one = Field16::one();
    let imag = Field16::singleton(8, BigRational::one());
    let half = BigRational::new(BigInt::from(1), BigInt::from(2));
    let neg_one = BigRational::from_integer(BigInt::from(-1));
    let omega = one
        .scale(&neg_one)
        .add(&Field16::singleton(10, BigRational::one()))
        .scale(&half);
    let w = [one.clone(), omega.clone(), omega.conj()];
    let q2 = Field16::singleton(1, BigRational::new(BigInt::from(1), BigInt::from(2)));
    let q3 = Field16::singleton(2, BigRational::new(BigInt::from(1), BigInt::from(3)));
    let q18 = Field16::singleton(1, BigRational::new(BigInt::from(1), BigInt::from(6)));

    let row_a = [one.clone(), one.clone(), imag.scale(&neg_one)];
    let row_c = [one.clone(), one.clone(), one.scale(&neg_one)];
    let mut af = Vec::with_capacity(3);
    let mut cf = Vec::with_capacity(3);
    for k in 0..3 {
        let mut sa = Field16::zero();
        let mut sc = Field16::zero();
        for j in 0..3 {
            sa = sa.add(&row_a[j].mul(&w[(k * j) % 3]));
            sc = sc.add(&row_c[j].mul(&w[(k * j) % 3]));
        }
        af.push(sa);
        cf.push(sc);
    }

    let fifth = BigRational::new(BigInt::from(1), BigInt::from(5));
    let two_q = BigRational::from_integer(BigInt::from(2));
    let kap0 = one
        .scale(&neg_one)
        .add(&imag.scale(&two_q))
        .mul(&Field16::singleton(4, fifth));
    let one_p_i = one.add(&imag);
    let kap1 = one_p_i.mul(&q2).mul(&w[2]);
    let kap2 = one_p_i.mul(&q2).mul(&w[1]);
    let kap = [kap0, kap1, kap2];

    let mut rays: Vec<[Field16; 6]> = Vec::with_capacity(18);
    // First 6 rays
    for b in 0..2 {
        for j in 0..3 {
            let mut row = std::array::from_fn(|_| Field16::zero());
            for k in 0..3 {
                row[3 * b + k] = q3.mul(&w[(3 - (j * k) % 3) % 3]);
            }
            rays.push(row);
        }
    }
    // Second 6 rays
    for b in 0..2 {
        let symbols: [&[Field16]; 2];
        let cf_c: Vec<Field16> = cf.iter().map(|z| z.conj()).collect();
        let neg_af_c: Vec<Field16> = af.iter().map(|z| z.conj().scale(&neg_one)).collect();
        symbols = if b == 0 {
            [af.as_slice(), cf_c.as_slice()]
        } else {
            [cf.as_slice(), neg_af_c.as_slice()]
        };
        for j in 0..3 {
            let mut row = std::array::from_fn(|_| Field16::zero());
            for h in 0..2 {
                for k in 0..3 {
                    row[3 * h + k] = w[(3 - (j * k) % 3) % 3].mul(&q18).mul(&symbols[h][k]);
                }
            }
            rays.push(row);
        }
    }
    // Third 6 rays
    for b in 0..2 {
        let sgn = if b == 0 {
            BigRational::one()
        } else {
            neg_one.clone()
        };
        for j in 0..3 {
            let mut row = std::array::from_fn(|_| Field16::zero());
            row[j] = q2.clone();
            row[3 + j] = q2.mul(&kap[j]).scale(&sgn);
            rays.push(row);
        }
    }

    // Check all 171 exact MUB inner products.
    let sixth = BigRational::new(BigInt::from(1), BigInt::from(6));
    for u in 0..18 {
        for v in 0..=u {
            let amp = field16_dot(&rays[u], &rays[v]);
            let expected = if u == v {
                BigRational::one()
            } else if u / 6 == v / 6 {
                BigRational::zero()
            } else {
                sixth.clone()
            };
            let residual = amp.mul(&amp.conj()).add(&Field16::singleton(0, -expected));
            if !residual.is_zero() {
                return Err(format!("Field16 MUB inner product failed at ({u}, {v})"));
            }
        }
    }
    Ok(rays)
}

fn field16_bracket_real(z: &Field16, scale: &BigInt) -> Result<(BigRational, BigRational), String> {
    let mut lo = BigRational::zero();
    let mut hi = BigRational::zero();
    let scale2 = scale * scale;
    for k in 0..16 {
        let v = &z.0[k];
        if (k & 8) != 0 {
            if !v.is_zero() {
                return Err("field16_bracket_real encountered nonzero imaginary part".to_string());
            }
            continue;
        }
        if v.is_zero() {
            continue;
        }
        let n = BigInt::from(FACTOR_16[k]);
        let target = &n * &scale2;
        let root = target.sqrt();
        let a = BigRational::new(root.clone(), scale.clone());
        let b = if &root * &root == target {
            a.clone()
        } else {
            BigRational::new(root + BigInt::one(), scale.clone())
        };
        let p1 = v * &a;
        let p2 = v * &b;
        if p1 <= p2 {
            lo += p1;
            hi += p2;
        } else {
            lo += p2;
            hi += p1;
        }
    }
    Ok((lo, hi))
}

fn field16_round_ray_part(
    z: &Field16,
    imag: bool,
    d_scale: &BigInt,
    root_scale: &BigInt,
) -> Result<BigInt, String> {
    let mut lo = BigRational::zero();
    let mut hi = BigRational::zero();
    let rs2 = root_scale * root_scale;
    let base_k = if imag { 8 } else { 0 };
    for low in 0..8 {
        let v = &z.0[base_k + low];
        if v.is_zero() {
            continue;
        }
        let n = BigInt::from(FACTOR_16[low]);
        let target = &n * &rs2;
        let a = target.sqrt();
        let l = BigRational::new(a.clone(), root_scale.clone());
        let h = if &a * &a == target {
            l.clone()
        } else {
            BigRational::new(a + BigInt::one(), root_scale.clone())
        };
        let p1 = &l * v;
        let p2 = &h * v;
        if p1 <= p2 {
            lo += p1;
            hi += p2;
        } else {
            lo += p2;
            hi += p1;
        }
    }
    let avg = (&lo + &hi) * BigRational::from_integer(d_scale.clone())
        / BigRational::from_integer(BigInt::from(2));
    let chosen = round_half_to_even(&avg);
    let chosen_rat = BigRational::new(chosen.clone(), d_scale.clone());
    let bound = BigRational::new(BigInt::one(), d_scale.clone());
    if (&lo - &chosen_rat).abs() >= bound || (&hi - &chosen_rat).abs() >= bound {
        return Err("independent_gram round_ray accuracy check failed".to_string());
    }
    Ok(chosen)
}

/// Independent holomorphic-squared-modulus polynomial expansion matching `audit_exterior.py::polynomial`.
fn audit_exterior_polynomial(
    shape: &ExteriorShape,
) -> HashMap<(MonoKey, MonoKey), (BigRational, BigRational)> {
    let mono3 = mons_tuples(3);
    let mono3_k: Vec<MonoKey> = mono3
        .iter()
        .map(|t| mono_from_indices(t).expect("mono3"))
        .collect();
    let mono4 = mons_keys(4);
    let mono4_sum: Vec<usize> = mono4.iter().map(|&k| mono_index_sum(k)).collect();

    let gmul = |a: (&BigInt, &BigInt), b: (&BigInt, &BigInt)| -> (BigInt, BigInt) {
        (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
    };
    let mut data: HashMap<(MonoKey, MonoKey), (BigRational, BigRational)> =
        HashMap::with_capacity(4096);
    let den_s = BigInt::from(shape.den);
    let den_s2 = &den_s * &den_s;
    let billion = BigInt::from(1_000_000_000u64);
    let thousand = BigInt::from(1000u32);
    let n999 = BigInt::from(999u32);

    for (center, cubic) in shape.centers.iter().zip(shape.cubics.iter()) {
        let mut ci = BigInt::zero();
        let c_big: Vec<(BigInt, BigInt)> = center
            .iter()
            .map(|&(a, b)| {
                let ab = BigInt::from(a);
                let bb = BigInt::from(b);
                ci += &ab * &ab + &bb * &bb;
                (ab, bb)
            })
            .collect();
        let u_big: Vec<(BigInt, BigInt)> = cubic
            .iter()
            .map(|&(a, b)| (BigInt::from(a), BigInt::from(b)))
            .collect();

        let mut q1: HashMap<MonoKey, (BigInt, BigInt)> = HashMap::with_capacity(128);
        let mut norm: HashMap<(MonoKey, MonoKey), (BigInt, BigInt)> = HashMap::with_capacity(4096);

        for i in 0..6 {
            let ui = MONO_UNIT[i];
            let ci_conj = (c_big[i].0.clone(), -&c_big[i].1);
            // Notice: in `audit_exterior.py`, `terms = {tuple(sorted(p+(i,))): u for p, u in zip(mono, U)}`
            // Since `p + (i,)` is distinct for distinct `p` in `mono3`, all 56 keys are unique!
            let mut terms: Vec<(MonoKey, &(BigInt, BigInt))> = Vec::with_capacity(56);
            for idx in 0..56 {
                terms.push((mono3_k[idx] + ui, &u_big[idx]));
            }
            for &(pk, u_val) in &terms {
                let prod_c = gmul((&ci_conj.0, &ci_conj.1), (&u_val.0, &u_val.1));
                let qe = q1
                    .entry(pk)
                    .or_insert_with(|| (BigInt::zero(), BigInt::zero()));
                qe.0 += prod_c.0;
                qe.1 += prod_c.1;

                for &(qk, v_val) in &terms {
                    let v_conj = (&v_val.0, -&v_val.1);
                    let prod_uv = gmul((&u_val.0, &u_val.1), (v_conj.0, &v_conj.1));
                    let ne = norm
                        .entry((pk, qk))
                        .or_insert_with(|| (BigInt::zero(), BigInt::zero()));
                    ne.0 += prod_uv.0;
                    ne.1 += prod_uv.1;
                }
            }
        }

        let poly_den = &ci * &den_s2 * &billion;
        let zero_pair = (BigInt::zero(), BigInt::zero());
        for pi in 0..mono4.len() {
            let p = mono4[pi];
            let ps = mono4_sum[pi];
            let q1_p = q1.get(&p).unwrap_or(&zero_pair);
            for qi in 0..mono4.len() {
                let q = mono4[qi];
                let qs = mono4_sum[qi];
                // Sum all three clock characters: 3 if (ps - qs) % 3 == 0, else 0!
                if (ps + 30 - qs) % 3 != 0 {
                    continue;
                }
                let (ref a, ref b) = *norm.get(&(p, q)).unwrap_or(&zero_pair);
                let q1_q = q1.get(&q).unwrap_or(&zero_pair);
                let neg_q1q_im = -&q1_q.1;
                let (c, d) = gmul((&q1_p.0, &q1_p.1), (&q1_q.0, &neg_q1q_im));
                let real = &thousand * c - &n999 * &ci * a;
                let imag = &thousand * d - &n999 * &ci * b;
                if real.is_zero() && imag.is_zero() {
                    continue;
                }
                let three = BigInt::from(3u32);
                let r_q = BigRational::new(real * &three, poly_den.clone());
                let i_q = BigRational::new(imag * three, poly_den.clone());
                let e = data
                    .entry((p, q))
                    .or_insert_with(|| (BigRational::zero(), BigRational::zero()));
                e.0 += r_q;
                e.1 += i_q;
            }
        }
    }
    data
}

/// Exact integer lower-triangular Cholesky factor + SDD Gershgorin positivity proof.
/// Matches `full_exterior.py::positive_by_square` bit-for-bit.
fn positive_by_square(mat: &[Vec<(BigInt, BigInt)>], g_scale: &BigInt) -> Result<BigInt, String> {
    let n = mat.len();
    let h_scale = BigInt::from(10u32).pow(48);
    let h2 = &h_scale * &h_scale;
    let scale = &h2 / g_scale;
    if &scale * g_scale != h2 {
        return Err("positive_by_square: H^2 not divisible by G".to_string());
    }
    let eps = &h2 / BigInt::from(10u32).pow(30);

    let mut l_mat = vec![vec![(BigInt::zero(), BigInt::zero()); n]; n];
    let mut e_mat = vec![vec![(BigInt::zero(), BigInt::zero()); n]; n];

    for j in 0..n {
        let (ref rr, ref im) = mat[j][j];
        if !im.is_zero() {
            return Err(format!("positive_by_square non-real diagonal at {j}"));
        }
        let mut sum_sq = BigInt::zero();
        for k in 0..j {
            let (ref lr, ref li) = l_mat[j][k];
            sum_sq += lr * lr + li * li;
        }
        let diag = rr * &scale - sum_sq;
        if diag <= eps {
            return Err(format!("positive_by_square diag <= eps at {j}/{n}"));
        }
        let a = (&diag - &eps).sqrt();
        if !a.is_positive() {
            return Err(format!("positive_by_square a <= 0 at {j}/{n}"));
        }
        l_mat[j][j] = (a.clone(), BigInt::zero());
        e_mat[j][j] = (&diag - &a * &a, BigInt::zero());

        for i in (j + 1)..n {
            let mut r = &mat[i][j].0 * &scale;
            let mut s = &mat[i][j].1 * &scale;
            for k in 0..j {
                let (ref u, ref v) = l_mat[i][k];
                let (ref g, ref h) = l_mat[j][k];
                r -= u * g + v * h;
                s -= v * g - u * h;
            }
            let x = div_floor_bigint(&r, &a);
            let y = div_floor_bigint(&s, &a);
            let zr = &r - &x * &a;
            let zi = &s - &y * &a;
            l_mat[i][j] = (x, y);
            e_mat[i][j] = (zr.clone(), zi.clone());
            e_mat[j][i] = (zr, -zi);
        }
    }

    let mut least: Option<BigInt> = None;
    for j in 0..n {
        let mut off_sum = BigInt::zero();
        for k in 0..n {
            if k != j {
                off_sum += e_mat[j][k].0.abs() + e_mat[j][k].1.abs();
            }
        }
        let margin = &e_mat[j][j].0 - off_sum;
        least = Some(match least {
            None => margin,
            Some(prev) => prev.min(margin),
        });
    }
    let min_margin = least.ok_or("positive_by_square empty matrix")?;
    if !min_margin.is_positive() {
        return Err(format!(
            "positive_by_square Gershgorin margin <= 0: {min_margin}"
        ));
    }
    Ok(min_margin)
}

/// Independent Step B5 audit (`full_exterior.py` + `audit_exterior.py` + `orbit.py`).
fn verify_independent_audit<A: ArchiveSource>(
    archive: &A,
    narrow: &LocalStationaryBox,
) -> Result<(BigRational, usize, usize), String> {
    let field_rays = field16_clock_rays()?; // verifies 171 exact MUB inner products

    let shape_raw =
        archive.read_member("2026-11-30/MUB6-alpha1-global/gram/exterior-shape.json")?;
    let shape = parse_exterior_shape(&shape_raw)?;
    let poly_data = audit_exterior_polynomial(&shape);

    // Cross-check independent polynomial against interval exterior_modifier (audit_exterior.py).
    let mut actual_mod: HashMap<(MonoKey, MonoKey), ScaleZ> = HashMap::new();
    exterior_modifier(&mut actual_mod, &shape)?;
    for (m, (r, i)) in &poly_data {
        match actual_mod.get(m) {
            None => {
                if !r.is_zero() || !i.is_zero() {
                    return Err("audit_exterior missing nonzero modifier entry".to_string());
                }
            }
            Some(z) => {
                if *r < z.r.lo_rational()
                    || *r > z.r.hi_rational()
                    || *i < z.i.lo_rational()
                    || *i > z.i.hi_rational()
                {
                    return Err("audit_exterior enclosure mismatch".to_string());
                }
            }
        }
    }

    // audit_exterior::caps geometry check in Field16
    let one = Field16::one();
    let half = BigRational::new(BigInt::from(1), BigInt::from(2));
    let neg_one = BigRational::from_integer(BigInt::from(-1));
    let omega = one
        .scale(&neg_one)
        .add(&Field16::singleton(10, BigRational::one()))
        .scale(&half);
    let w3 = [one.clone(), omega.clone(), omega.conj()];
    let q3 = Field16::singleton(2, BigRational::new(BigInt::from(1), BigInt::from(3)));
    let axes = [0usize, 1, 3, 4, 5];
    let mut v_f16 = std::array::from_fn(|_| Field16::zero());
    for (ai, &idx) in axes.iter().enumerate() {
        let re_q = narrow.center[2 * ai].lo_rational();
        let im_q = narrow.center[2 * ai + 1].lo_rational();
        v_f16[idx] = Field16::singleton(0, re_q).add(&Field16::singleton(8, im_q));
    }
    v_f16[2] = one.clone();
    let swap_f = |a: &[Field16; 6]| -> [Field16; 6] {
        [
            a[0].clone(),
            a[2].clone(),
            a[1].clone(),
            a[5].clone(),
            a[4].clone(),
            a[3].clone(),
        ]
    };
    let partner_f = |a: &[Field16; 6]| -> [Field16; 6] {
        [
            a[4].conj().scale(&neg_one),
            a[3].conj().scale(&neg_one),
            a[5].conj().scale(&neg_one),
            a[1].conj(),
            a[0].conj(),
            a[2].conj(),
        ]
    };
    let clock_f = |a: &[Field16; 6]| -> [Field16; 6] {
        [
            a[2].clone(),
            a[0].clone(),
            a[1].clone(),
            a[5].clone(),
            a[3].clone(),
            a[4].clone(),
        ]
    };

    let scale70 = BigInt::from(10u32).pow(70);
    let tol_1e16 = BigRational::new(BigInt::from(1), BigInt::from(10u64).pow(16));
    let seeds_f = [
        v_f16.clone(),
        swap_f(&v_f16),
        partner_f(&v_f16),
        partner_f(&swap_f(&v_f16)),
    ];
    for (q_vec, raw_c) in seeds_f.iter().zip(shape.centers.iter()) {
        let mut c_f = std::array::from_fn(|_| Field16::zero());
        for i in 0..6 {
            c_f[i] = Field16::singleton(
                0,
                BigRational::new(BigInt::from(raw_c[i].0), BigInt::from(shape.den)),
            )
            .add(&Field16::singleton(
                8,
                BigRational::new(BigInt::from(raw_c[i].1), BigInt::from(shape.den)),
            ));
        }
        let mut phys = std::array::from_fn(|_| Field16::zero());
        for h in 0..2 {
            for u in 0..3 {
                let mut acc = Field16::zero();
                for k in 0..3 {
                    acc = acc.add(&c_f[3 * h + k].mul(&w3[(u * k) % 3]));
                }
                phys[3 * h + u] = acc.mul(&q3);
            }
        }
        let inner = field16_dot(&phys, q_vec);
        let numer = inner.conj().mul(&inner);
        let denom = field16_dot(q_vec, q_vec).mul(&field16_dot(&c_f, &c_f));
        let (num_lo, _) = field16_bracket_real(&numer, &scale70)?;
        let (_, den_hi) = field16_bracket_real(&denom, &scale70)?;
        let err2 = BigRational::one() - num_lo / den_hi;
        if err2.is_negative() || err2 >= tol_1e16 {
            return Err("audit_exterior caps err2 out of [0, 10^-16)".to_string());
        }
    }

    // orbit.py: exact Field16 action of S, T, J on all 18 native rays (54 images) + 66 pairs
    let mut native_rays: Vec<[Field16; 6]> = Vec::with_capacity(18);
    for r in &field_rays {
        let mut row = std::array::from_fn(|_| Field16::zero());
        for h in 0..2 {
            for u in 0..3 {
                let mut acc = Field16::zero();
                for k in 0..3 {
                    acc = acc.add(&r[3 * h + k].mul(&w3[(u * k) % 3]));
                }
                row[3 * h + u] = acc.mul(&q3);
            }
        }
        native_rays.push(row);
    }
    let mut verified_images = 0usize;
    for action_id in 0..3 {
        let mut seen = [false; 18];
        for (b, r) in native_rays.iter().enumerate() {
            let y = match action_id {
                0 => swap_f(r),
                1 => clock_f(r),
                _ => partner_f(r),
            };
            let base = 6 * (b / 6);
            let mut found = None;
            let mut count = 0usize;
            for k in base..(base + 6) {
                let ov = field16_dot(&native_rays[k], &y);
                let res = ov.conj().mul(&ov).add(&one.scale(&neg_one));
                if res.is_zero() {
                    found = Some(k);
                    count += 1;
                }
            }
            if count != 1 {
                return Err(format!(
                    "orbit action {action_id} ray {b} matched {count} rays"
                ));
            }
            seen[found.unwrap()] = true;
            verified_images += 1;
        }
        if !seen.iter().all(|&x| x) {
            return Err(format!("orbit action {action_id} not a permutation"));
        }
    }
    let normsq = field16_dot(&v_f16, &v_f16);
    let (n2_lo, _) = field16_bracket_real(&normsq.mul(&normsq), &scale70)?;
    let mut orbit_f = Vec::with_capacity(12);
    for a in [&v_f16, &swap_f(&v_f16)] {
        for b in [a.clone(), partner_f(a)] {
            let c1 = clock_f(&b);
            let c2 = clock_f(&c1);
            orbit_f.push(b);
            orbit_f.push(c1);
            orbit_f.push(c2);
        }
    }
    let mut maxov = BigRational::zero();
    let mut pair_cnt = 0usize;
    for i in 0..orbit_f.len() {
        for j in 0..i {
            let ov = field16_dot(&orbit_f[i], &orbit_f[j]);
            let (_, ov_hi) = field16_bracket_real(&ov.conj().mul(&ov), &scale70)?;
            let ratio = ov_hi / &n2_lo;
            if ratio > maxov {
                maxov = ratio;
            }
            pair_cnt += 1;
        }
    }
    let nine_tenths = BigRational::new(BigInt::from(9), BigInt::from(10));
    let nar_rad = BigRational::new(narrow.rad.to_bigint(), scale_bigint());
    if pair_cnt != 66
        || maxov >= &nine_tenths * &nine_tenths
        || &nine_tenths + BigRational::from_integer(BigInt::from(14)) * &nar_rad
            >= BigRational::new(BigInt::from(91), BigInt::from(100))
    {
        return Err("orbit.py pairwise separation bound failed".to_string());
    }

    // full_exterior.py: rounded rays at D = 10^25, G = 10^25, 9-block positive_by_square!
    let d_scale = BigInt::from(10u32).pow(25);
    let g_scale = BigInt::from(10u32).pow(25);
    let root_scale = BigInt::from(10u32).pow(60);
    let den_poly = BigInt::from(3u32) * d_scale.pow(4);

    let card_raw =
        archive.read_member("2026-11-30/MUB6-alpha1-global/gram/exterior-card.json.gz")?;
    let card_json = gunzip_bytes(&card_raw)?;
    let card = parse_gram_json_direct(&card_json)?;
    if card.degree_per_side != 4 || card.extra_polynomial.is_none() {
        return Err("full_exterior card is not degree-4 exterior".to_string());
    }
    let target = parse_decimal_rational(&card.construction_bound)?;

    // Build exact_coefficients(target) * ||v||^2 on denominator den_poly
    let gmul_b = |a: (&BigInt, &BigInt), b: (&BigInt, &BigInt)| -> (BigInt, BigInt) {
        (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
    };
    let mut deg3_coeff: HashMap<(MonoKey, MonoKey), (BigInt, BigInt)> =
        HashMap::with_capacity(2048);
    for ray in &field_rays {
        let mut r_int = Vec::with_capacity(6);
        for z in ray {
            let re = field16_round_ray_part(z, false, &d_scale, &root_scale)?;
            let im = field16_round_ray_part(z, true, &d_scale, &root_scale)?;
            r_int.push((re, im));
        }
        let mut p_terms: Vec<(MonoKey, MonoKey, (BigInt, BigInt))> = Vec::new();
        for i in 0..6 {
            if r_int[i].0.is_zero() && r_int[i].1.is_zero() {
                continue;
            }
            let ac = (&r_int[i].0, -&r_int[i].1);
            for j in 0..6 {
                if r_int[j].0.is_zero() && r_int[j].1.is_zero() {
                    continue;
                }
                let prod = gmul_b((ac.0, &ac.1), (&r_int[j].0, &r_int[j].1));
                p_terms.push((MONO_UNIT[i], MONO_UNIT[j], prod));
            }
        }
        for (a, b, u) in &p_terms {
            for (c, d, v) in &p_terms {
                let z = gmul_b((&u.0, &u.1), (&v.0, &v.1));
                for &eu in &MONO_UNIT {
                    let entry = deg3_coeff
                        .entry((a + c + eu, b + d + eu))
                        .or_insert_with(|| (BigInt::zero(), BigInt::zero()));
                    entry.0 += &z.0;
                    entry.1 += &z.1;
                }
            }
        }
    }
    let t_scaled = &target * BigRational::from_integer(den_poly.clone());
    if !t_scaled.denom().is_one() {
        return Err("full_exterior target * den not integral".to_string());
    }
    let t_num = t_scaled.numer();
    for a in 0..6 {
        for b in 0..6 {
            for c in 0..6 {
                let m = MONO_UNIT[a] + MONO_UNIT[b] + MONO_UNIT[c];
                let e = deg3_coeff
                    .entry((m, m))
                    .or_insert_with(|| (BigInt::zero(), BigInt::zero()));
                e.0 -= t_num;
            }
        }
    }

    let mut basic: HashMap<(MonoKey, MonoKey), (BigInt, BigInt)> = HashMap::with_capacity(8192);
    for ((x, y), (vr, vi)) in deg3_coeff {
        for &k in &MONO_UNIT {
            let e = basic
                .entry((x + k, y + k))
                .or_insert_with(|| (BigInt::zero(), BigInt::zero()));
            e.0 += &vr;
            e.1 += &vi;
        }
    }

    let mut desired: HashMap<(MonoKey, MonoKey), (BigRational, BigRational)> =
        HashMap::with_capacity(8192);
    for (key, (r, i)) in basic {
        desired.insert(
            key,
            (
                BigRational::new(r, den_poly.clone()),
                BigRational::new(i, den_poly.clone()),
            ),
        );
    }
    for (key, (r, i)) in poly_data {
        let e = desired
            .entry(key)
            .or_insert_with(|| (BigRational::zero(), BigRational::zero()));
        e.0 += r;
        e.1 += i;
    }

    let scale_card = BigInt::from(card.scale);
    let scale_mul = &g_scale / &scale_card;
    if &scale_mul * &scale_card != g_scale {
        return Err("full_exterior G not divisible by card.scale".to_string());
    }

    let mut groups: HashMap<(MonoKey, MonoKey), Vec<(usize, usize, usize)>> =
        HashMap::with_capacity(8192);
    let mut blocks: Vec<Vec<Vec<(BigInt, BigInt)>>> = Vec::with_capacity(card.blocks.len());
    for (bi, block) in card.blocks.iter().enumerate() {
        let n = block.monomials.len();
        let mut mat = vec![vec![(BigInt::zero(), BigInt::zero()); n]; n];
        let mut idx = 0usize;
        for j in 0..n {
            for k in j..n {
                let (re_i, im_i) = block.upper[idx];
                idx += 1;
                if j == k && im_i != 0 {
                    return Err("full_exterior non-real diagonal in card".to_string());
                }
                let zr = BigInt::from(re_i) * &scale_mul;
                let zi = BigInt::from(im_i) * &scale_mul;
                mat[j][k] = (zr.clone(), zi.clone());
                mat[k][j] = (zr, -zi);
            }
        }
        for (j, &(u, v)) in block.monomials.iter().enumerate() {
            for (k, &(w_m, x_m)) in block.monomials.iter().enumerate() {
                groups
                    .entry((v + w_m, u + x_m))
                    .or_default()
                    .push((bi, j, k));
            }
        }
        blocks.push(mat);
    }

    let g_rat = BigRational::from_integer(g_scale.clone());
    let mut total_err = BigRational::zero();
    for (m, places) in &groups {
        let (r, i) = desired
            .remove(m)
            .unwrap_or_else(|| (BigRational::zero(), BigRational::zero()));
        let mut sr = BigInt::zero();
        let mut si = BigInt::zero();
        for &(b, j, k) in places {
            sr += &blocks[b][j][k].0;
            si += &blocks[b][j][k].1;
        }
        let cnt = BigInt::from(places.len() as u64);
        let cnt_r = BigRational::from_integer(cnt.clone());
        let dx =
            round_half_to_even(&((&r * &g_rat - BigRational::from_integer(sr.clone())) / &cnt_r));
        let dy =
            round_half_to_even(&((&i * &g_rat - BigRational::from_integer(si.clone())) / &cnt_r));
        for &(b, j, k) in places {
            blocks[b][j][k].0 += &dx;
            blocks[b][j][k].1 += &dy;
        }
        let rr = &r - BigRational::new(sr + &dx * &cnt, g_scale.clone());
        let ri = &i - BigRational::new(si + &dy * &cnt, g_scale.clone());
        total_err += rr.abs() + ri.abs();
    }
    for (_, (r, i)) in desired {
        total_err += r.abs() + i.abs();
    }

    // Verify exact Hermiticity of all 9 repaired integer blocks.
    for mat in &blocks {
        let n = mat.len();
        for i in 0..n {
            for j in 0..=i {
                if mat[j][i].0 != mat[i][j].0 || mat[j][i].1 != -&mat[i][j].1 {
                    return Err("full_exterior repaired matrix lost Hermiticity".to_string());
                }
            }
        }
    }

    // Run positive_by_square across available cores via std::thread::scope!
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .min(blocks.len().max(1));
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let results: Vec<std::sync::Mutex<Option<Result<BigInt, String>>>> = (0..blocks.len())
        .map(|_| std::sync::Mutex::new(None))
        .collect();
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let bi = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if bi >= blocks.len() {
                    break;
                }
                let res = positive_by_square(&blocks[bi], &g_scale);
                *results[bi].lock().expect("lock") = Some(res);
            });
        }
    });
    for (bi, slot) in results.into_iter().enumerate() {
        let res = slot
            .into_inner()
            .expect("unlock")
            .ok_or_else(|| format!("missing positive_by_square result for block {bi}"))?;
        let _ = res?;
    }

    let e_ray = BigRational::new(BigInt::from(5u32), d_scale);
    let one_p_e = BigRational::one() + &e_ray;
    let basis_err =
        BigRational::from_integer(BigInt::from(24u32)) * &e_ray * &one_p_e * &one_p_e * &one_p_e;
    let lower = target - total_err - basis_err;
    let scale22 = BigInt::from(10u32).pow(22);
    let floor22 = div_floor_bigint(&(lower.numer() * &scale22), lower.denom());
    let strict_lower = BigRational::new(floor22, scale22);
    if strict_lower <= narrow.agreement.hi_rational() {
        return Err("full_exterior strict lower bound <= stationary agreement upper".to_string());
    }

    Ok((strict_lower, 171, verified_images))
}

// ---------------------------------------------------------------------------
// Top-Level Kit 1 (`boundary.zip`) Verifier
// ---------------------------------------------------------------------------

pub(crate) fn verify_boundary_from_source<A: ArchiveSource>(
    archive: &A,
    check_manifest: bool,
    mutations: &BoundaryMutations,
) -> Result<BoundaryVerificationData, String> {
    if check_manifest {
        let count = verify_internal_sha256_manifest(archive)?;
        if count != 37 {
            return Err(format!(
                "boundary.zip SHA256.json expected 37 entries, got {count}"
            ));
        }
    }

    // Steps B1, B2, B3
    let core = verify_fixed_alpha_core(archive, mutations)?;

    // Step B4: Fast 4-cell degree-6 exterior cover
    let loc_raw =
        archive.read_member("2026-11-30/MUB6-alpha1-global/search/exterior/localizer.json")?;
    let cfg = parse_and_check_localizer(&loc_raw)?;
    verify_caps_localizer(&core.narrow, &cfg)?;

    let basis = alpha1_basis()?;
    let clock_vec = clock_transform(&basis)?;
    let clock_rays: [[ScaleZ; 6]; 18] = clock_vec
        .try_into()
        .map_err(|_| "clock_rays len mismatch".to_string())?;

    let mut min_cell_lower: Option<BigRational> = None;
    for cell_idx in 0..4 {
        let cell_path =
            format!("2026-11-30/MUB6-alpha1-global/search/exterior/cell-{cell_idx}.json.gz");
        let raw_cell = archive.read_member(&cell_path)?;
        let diag_sub = if cell_idx == 0 {
            mutations.cell0_diag_subtract
        } else {
            0
        };
        let res = verify_gram_gz_bytes(
            &raw_cell,
            &clock_rays,
            Some(|coeff: &mut HashMap<(MonoKey, MonoKey), ScaleZ>| {
                add_localizer_exact(coeff, &cfg, cell_idx, 1)
            }),
            diag_sub,
        )?;
        if res.degree_per_side != 3 || res.block_dimensions != [42, 42, 42, 20, 18, 18] {
            return Err(format!("cell-{cell_idx} unexpected shape"));
        }
        let lo = res.pure_state_lower_bound.lo_rational();
        min_cell_lower = Some(match min_cell_lower {
            None => lo,
            Some(prev) => prev.min(lo),
        });
    }
    let exterior_4cell_lower = min_cell_lower.ok_or("no exterior cells verified")?;
    if exterior_4cell_lower <= core.narrow.agreement.hi_rational() {
        return Err("4-cell exterior lower <= stationary agreement upper".to_string());
    }

    // Step B5: Independent all-integer audit
    let (independent_cholesky_lower, independent_mub_checks, orbit_verified_images) =
        verify_independent_audit(archive, &core.narrow)?;

    Ok(BoundaryVerificationData {
        core,
        exterior_4cell_lower,
        independent_cholesky_lower,
        independent_mub_checks,
        orbit_verified_images,
    })
}
