//! Sovereign zero-float replay of Noah Erlwein's `kits/fixed-pair-v1.4.zip` (Feature F08).
//!
//! Independently verifies:
//! 1. Archive SHA-256, `manifest.json` SHA-256 and all 9 manifest member SHA-256s,
//!    `verification-rev1.json` SHA-256, and direct parsing of the 20-integer `CENTER`
//!    from `verify_mub6_unbiased_pair.py`.
//! 2. Primary existence proof (`verify_mub6_unbiased_pair.py`): exact `20x20` fraction-free
//!    Bareiss `BigInt` Krawczyk contraction on the `10^-9` box.
//! 3. Independent existence proof (`check_pair.py`): `144` within-basis, `216` cross-basis,
//!    and `18` sign-flip column-exchange identities over `Q(sqrt(3))`, plus exact `10^50`-scale
//!    Hessian & Bareiss preconditioner matching all four 21-decimal upper bounds bit-for-bit.
//! 4. Primary fixed-scale `10^24` Hamilton interval nonextension proof (`certify_pair_no_third.py`),
//!    reproducing all 6 archived endpoints bit-for-bit.
//! 5. Independent exact `BigRational` `C + Cj` dyadic `d = 2^100` audit (`independent_audit.py`),
//!    reproducing all 6 archived reduced rational endpoints bit-for-bit.
//!
//! AuthorityEffect: None.

use std::path::Path;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::Serialize;

use crate::archive_io::{
    parse_decimal_rational, parse_json, sha256_hex, JsonValue, ZipBytesArchive,
};

use super::{
    axrows_box24, bareiss_invert_bigint_matrix, box24_det, format_decimal_upper, format_ratio,
    krawczyk_contract_center, lcm_bigint, pow10_bigint, q24_conj, q24_mul, q24_sum,
    quartet_constraints_zsqrt3, Box24, AUTHORITY_EFFECT_NONE, CENTER_SCALE_I64,
};

pub const FIXED_PAIR_ZIP_SHA256: &str =
    "db84ead4d53be6867e2b725dc0299603284c4c599d522ce5f932d4839d50d7c5";
pub const FIXED_PAIR_MANIFEST_SHA256: &str =
    "e15419091a7ccd2e8c84c3a7bd8e0e69450edc58cc8abff8f96be18d07aca062";
pub const FIXED_PAIR_VERIFICATION_REV1_SHA256: &str =
    "8867f34420555b6eb929c6ac09516f0114fc1df91d0e504bfbabbb428d9daa93";
pub const FIXED_PAIR_CHECKER_SHA256: &str =
    "3e2454b047801915e426d722d71dbbd2da90a03e1326543a1faa996566cb0f09";

pub const FIXED_PAIR_CENTER: [i64; 20] = [
    0,
    0,
    73_205_080_756_888,
    -68_125_003_863_321,
    68_955_126_507_147,
    -15_658_560_865_651,
    -51_047_542_151_126,
    48_930_036_177_475,
    -26_849_832_194_731,
    65_414_727_020_104,
    -39_811_260_850_906,
    58_438_544_724_018,
    -20_916_851_757_215,
    67_546_171_709_185,
    16_850_883_262_223,
    68_673_486_392_369,
    43_225_899_283_669,
    55_960_000_278_039,
    -30_703_633_865_740,
    -63_696_835_615_583,
];

/// Mutation toggles for fail-closed negative controls (all `false` on genuine replay).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FixedPairOptions {
    /// Perturb `CENTER[2]` by `+10^6` (`+10^-8`), breaking Krawczyk contraction/enclosure.
    pub perturb_center_coord2: bool,
    /// Replace axis `a_2 = j` with `a_2 = i` in `check_pair`, breaking cross-basis MUB Gram.
    pub repeat_axis_quartet: bool,
    /// Inflate nonextension box radius from `10^-9` to `10^-3`, collapsing minor separation.
    pub inflate_box_radius: bool,
    /// Select rank-deficient minor rows `(0, 1, 2, 4)` for `sign = +1`, enclosing `0`.
    pub use_singular_minor_rows: bool,
    /// Duplicate row 1 onto row 2 of the `5x6` axis matrix, making all `5x5` cofactors zero.
    pub duplicate_axis_row: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FixedPairReport {
    pub authority_effect: &'static str,
    pub archive_sha256: String,
    pub manifest_sha256: String,
    pub verified_members: usize,
    pub center_numerators: [i64; 20],
    pub primary_existence_inverse_norm: String,
    pub primary_existence_contraction: String,
    pub primary_existence_displacement: String,
    pub primary_existence_image_radius: String,
    pub independent_within_basis: usize,
    pub independent_cross_basis: usize,
    pub independent_sign_flip_exchanges: usize,
    pub independent_inverse_norm_upper_21dp: String,
    pub independent_contraction_upper_21dp: String,
    pub independent_displacement_upper_21dp: String,
    pub independent_image_radius_upper_21dp: String,
    pub primary_cofactor_norm_sq: [String; 2],
    pub primary_positive_minor: [String; 2],
    pub primary_negative_minor: [String; 2],
    pub primary_endpoints_match_archived: bool,
    pub independent_audit_matches_archived: bool,
    pub strict_paper_enclosures_hold: bool,
    pub accepted: bool,
}

/// Verify `kits/fixed-pair-v1.4.zip` from disk with genuine default options.
pub fn verify_fixed_pair_archive(zip_path: &Path) -> Result<FixedPairReport, String> {
    let bytes = std::fs::read(zip_path)
        .map_err(|err| format!("failed to read {}: {err}", zip_path.display()))?;
    verify_fixed_pair_bytes(&bytes, FixedPairOptions::default())
}

/// Verify `kits/fixed-pair-v1.4.zip` bytes with optional negative-control mutations.
pub fn verify_fixed_pair_bytes(
    zip_bytes: &[u8],
    opts: FixedPairOptions,
) -> Result<FixedPairReport, String> {
    let archive_sha256 = sha256_hex(zip_bytes);
    if archive_sha256 != FIXED_PAIR_ZIP_SHA256 {
        return Err(format!(
            "fixed-pair-v1.4.zip SHA-256 mismatch: got {archive_sha256}, expected {FIXED_PAIR_ZIP_SHA256}"
        ));
    }

    let archive = ZipBytesArchive::from_bytes(zip_bytes)?;
    let manifest_bytes = archive.read_member("manifest.json")?;
    let manifest_sha256 = sha256_hex(&manifest_bytes);
    if manifest_sha256 != FIXED_PAIR_MANIFEST_SHA256 {
        return Err(format!(
            "manifest.json SHA-256 mismatch: got {manifest_sha256}, expected {FIXED_PAIR_MANIFEST_SHA256}"
        ));
    }
    let manifest = parse_json(&manifest_bytes)?;
    let sha_map = manifest.get("sha256")?.as_object()?;
    let mut verified_members = 0usize;
    for (member_name, expected_val) in sha_map {
        let expected_hex = expected_val.as_str()?;
        let member_bytes = archive.read_member(member_name)?;
        let actual_hex = sha256_hex(&member_bytes);
        if actual_hex != expected_hex {
            return Err(format!(
                "manifest SHA-256 mismatch for {member_name}: got {actual_hex}, expected {expected_hex}"
            ));
        }
        verified_members += 1;
    }
    if verified_members != 9 {
        return Err(format!(
            "expected 9 verified manifest members, got {verified_members}"
        ));
    }

    let rev1_bytes = archive.read_member("verification-rev1.json")?;
    let rev1_sha = sha256_hex(&rev1_bytes);
    if rev1_sha != FIXED_PAIR_VERIFICATION_REV1_SHA256 {
        return Err(format!(
            "verification-rev1.json SHA-256 mismatch: got {rev1_sha}"
        ));
    }
    let rev1 = parse_json(&rev1_bytes)?;

    let checker_bytes = archive.read_member("verify_mub6_unbiased_pair.py")?;
    let checker_sha = sha256_hex(&checker_bytes);
    if checker_sha != FIXED_PAIR_CHECKER_SHA256 {
        return Err(format!(
            "verify_mub6_unbiased_pair.py SHA-256 mismatch: got {checker_sha}"
        ));
    }
    let checker_text = std::str::from_utf8(&checker_bytes)
        .map_err(|_| "verify_mub6_unbiased_pair.py is not valid UTF-8")?;
    let parsed_center = parse_python_center_list(checker_text)?;
    let manifest_center =
        parse_json_center_array(manifest.get("input")?.get("center_numerators")?)?;
    let rev1_center = parse_json_center_array(rev1.get("input")?.get("center_numerators")?)?;
    if parsed_center != FIXED_PAIR_CENTER
        || manifest_center != FIXED_PAIR_CENTER
        || rev1_center != FIXED_PAIR_CENTER
    {
        return Err("CENTER integer array mismatch across checker/manifest/rev1".to_string());
    }

    // Cross-check the base quaternionic quartet crate verification.
    let quartet_report = crate::quaternionic_quartet::verify_quaternionic_quartet()?;
    if quartet_report.within_basis_entries != 144 || quartet_report.between_basis_entries != 216 {
        return Err("base quaternionic quartet check mismatch".to_string());
    }

    let mut center = parsed_center;
    if opts.perturb_center_coord2 {
        center[2] += 1_000_000;
    }

    let radius = BigRational::new(BigInt::one(), pow10_bigint(9));
    let constraints = quartet_constraints_zsqrt3();
    let root_scale = pow10_bigint(24);
    let root_lo = (BigInt::from(3) * &root_scale * &root_scale).sqrt();

    // Stage 1: Primary existence (verify_mub6_unbiased_pair.py)
    let primary_exist = krawczyk_contract_center(
        &center,
        CENTER_SCALE_I64,
        &radius,
        &constraints,
        &root_scale,
        &root_lo,
    )?;
    let five = BigRational::from_integer(BigInt::from(5));
    let one_10k = BigRational::new(BigInt::one(), BigInt::from(10_000));
    let one_1e11 = BigRational::new(BigInt::one(), pow10_bigint(11));
    if primary_exist.inverse_norm >= five
        || primary_exist.contraction >= one_10k
        || primary_exist.displacement >= one_1e11
    {
        return Err("primary existence coarse bounds failed".to_string());
    }

    // Stage 2: Independent existence (check_pair.py)
    let indep_exist = run_independent_check_pair(&center, &radius, opts.repeat_axis_quartet)?;
    let archived_indep = rev1.get("published_independent_existence")?;
    let expected_inv_21 = archived_indep.get("inverse_norm_upper")?.as_str()?;
    let expected_con_21 = archived_indep.get("contraction_upper")?.as_str()?;
    let expected_disp_21 = archived_indep.get("center_displacement_upper")?.as_str()?;
    let expected_img_21 = archived_indep.get("box_image_radius_upper")?.as_str()?;
    if !opts.perturb_center_coord2
        && (indep_exist.inverse_norm_upper_21dp != expected_inv_21
            || indep_exist.contraction_upper_21dp != expected_con_21
            || indep_exist.displacement_upper_21dp != expected_disp_21
            || indep_exist.image_radius_upper_21dp != expected_img_21)
    {
        return Err(format!(
            "check_pair 21dp bounds mismatch: got ({}, {}, {}, {}), expected ({}, {}, {}, {})",
            indep_exist.inverse_norm_upper_21dp,
            indep_exist.contraction_upper_21dp,
            indep_exist.displacement_upper_21dp,
            indep_exist.image_radius_upper_21dp,
            expected_inv_21,
            expected_con_21,
            expected_disp_21,
            expected_img_21
        ));
    }

    // Stage 3: Primary fixed-scale 10^24 Hamilton interval nonextension (certify_pair_no_third.py)
    let primary_nonext = run_primary_nonextension(
        &center,
        opts.inflate_box_radius,
        opts.use_singular_minor_rows,
        opts.duplicate_axis_row,
    )?;

    let archived_primary = rev1.get("exact_endpoints")?.get("primary")?;
    let arch_p_norm2 = extract_string_pair(archived_primary, "first_axis_cofactor_norm_squared")?;
    let arch_p_pos = extract_string_pair(archived_primary, "positive_minor")?;
    let arch_p_neg = extract_string_pair(archived_primary, "negative_minor")?;

    let primary_endpoints_match_archived = primary_nonext.cofactor_norm_sq == arch_p_norm2
        && primary_nonext.positive_minor == arch_p_pos
        && primary_nonext.negative_minor == arch_p_neg;
    if !primary_endpoints_match_archived {
        return Err(format!(
            "primary 10^24 endpoints differ from verification-rev1.json: got ({:?}, {:?}, {:?})",
            primary_nonext.cofactor_norm_sq,
            primary_nonext.positive_minor,
            primary_nonext.negative_minor
        ));
    }

    // Stage 4: Independent C + Cj exact BigRational d = 2^100 audit (independent_audit.py)
    let indep_nonext = run_independent_ccj_audit(&center)?;
    let archived_indep_ep = rev1.get("exact_endpoints")?.get("independent")?;
    let arch_i_norm2 = extract_string_pair(archived_indep_ep, "first_axis_cofactor_norm_squared")?;
    let arch_i_pos = extract_string_pair(archived_indep_ep, "positive_minor")?;
    let arch_i_neg = extract_string_pair(archived_indep_ep, "negative_minor")?;

    let independent_audit_matches_archived = format_ratio(&indep_nonext.cofactor_norm_sq.lo)
        == arch_i_norm2[0]
        && format_ratio(&indep_nonext.cofactor_norm_sq.hi) == arch_i_norm2[1]
        && format_ratio(&indep_nonext.positive_minor.lo) == arch_i_pos[0]
        && format_ratio(&indep_nonext.positive_minor.hi) == arch_i_pos[1]
        && format_ratio(&indep_nonext.negative_minor.lo) == arch_i_neg[0]
        && format_ratio(&indep_nonext.negative_minor.hi) == arch_i_neg[1];
    if !independent_audit_matches_archived {
        return Err(
            "independent C+Cj dyadic 2^100 endpoints differ from verification-rev1.json"
                .to_string(),
        );
    }

    // Stage 5: Verify strict containment in strict_outer_bounds_in_paper for BOTH verifiers.
    let paper_bounds = rev1.get("strict_outer_bounds_in_paper")?;
    let check_outer = |key: &str, p_box: &Box24, i_iv: &RatInterval| -> Result<bool, String> {
        let pair = extract_string_pair(paper_bounds, key)?;
        let outer_lo = parse_decimal_rational(&pair[0])?;
        let outer_hi = parse_decimal_rational(&pair[1])?;
        let s24 = Box24::scale();
        let p_lo = BigRational::new(p_box.lo.clone(), s24.clone());
        let p_hi = BigRational::new(p_box.hi.clone(), s24);
        Ok(outer_lo < p_lo && p_hi < outer_hi && outer_lo < i_iv.lo && i_iv.hi < outer_hi)
    };
    let strict_paper_enclosures_hold = check_outer(
        "first_axis_cofactor_norm_squared",
        &primary_nonext.cofactor_norm_sq_box,
        &indep_nonext.cofactor_norm_sq,
    )? && check_outer(
        "positive_minor",
        &primary_nonext.positive_minor_box,
        &indep_nonext.positive_minor,
    )? && check_outer(
        "negative_minor",
        &primary_nonext.negative_minor_box,
        &indep_nonext.negative_minor,
    )?;
    if !strict_paper_enclosures_hold {
        return Err("strict paper outer bounds failed".to_string());
    }

    Ok(FixedPairReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        archive_sha256,
        manifest_sha256,
        verified_members,
        center_numerators: center,
        primary_existence_inverse_norm: format_ratio(&primary_exist.inverse_norm),
        primary_existence_contraction: format_ratio(&primary_exist.contraction),
        primary_existence_displacement: format_ratio(&primary_exist.displacement),
        primary_existence_image_radius: format_ratio(&primary_exist.image_radius),
        independent_within_basis: indep_exist.within_basis,
        independent_cross_basis: indep_exist.cross_basis,
        independent_sign_flip_exchanges: indep_exist.sign_flip_exchanges,
        independent_inverse_norm_upper_21dp: indep_exist.inverse_norm_upper_21dp,
        independent_contraction_upper_21dp: indep_exist.contraction_upper_21dp,
        independent_displacement_upper_21dp: indep_exist.displacement_upper_21dp,
        independent_image_radius_upper_21dp: indep_exist.image_radius_upper_21dp,
        primary_cofactor_norm_sq: primary_nonext.cofactor_norm_sq,
        primary_positive_minor: primary_nonext.positive_minor,
        primary_negative_minor: primary_nonext.negative_minor,
        primary_endpoints_match_archived,
        independent_audit_matches_archived,
        strict_paper_enclosures_hold,
        accepted: true,
    })
}

fn extract_string_pair(obj: &JsonValue, key: &str) -> Result<[String; 2], String> {
    let arr = obj.get(key)?.as_array()?;
    if arr.len() != 2 {
        return Err(format!("expected 2 entries in {key}, got {}", arr.len()));
    }
    let s0 = arr[0].as_str()?.to_string();
    let s1 = arr[1].as_str()?.to_string();
    Ok([s0, s1])
}

fn parse_json_center_array(val: &JsonValue) -> Result<[i64; 20], String> {
    let arr = val.as_array()?;
    if arr.len() != 20 {
        return Err(format!("expected 20 center numerators, got {}", arr.len()));
    }
    let mut out = [0i64; 20];
    for (i, item) in arr.iter().enumerate() {
        out[i] = item.as_i64()?;
    }
    Ok(out)
}

/// Extract the exact 20-integer `CENTER = [...]` list from `verify_mub6_unbiased_pair.py`
/// without executing Python.
fn parse_python_center_list(source: &str) -> Result<[i64; 20], String> {
    let start_idx = source
        .find("CENTER = [")
        .ok_or("CENTER = [ assignment not found in verify_mub6_unbiased_pair.py")?;
    let rest = &source[start_idx + "CENTER = [".len()..];
    let end_idx = rest
        .find(']')
        .ok_or("closing ']' not found for CENTER list")?;
    let body = &rest[..end_idx];
    let mut nums = Vec::with_capacity(20);
    for token in body.split(',') {
        let trimmed = token.trim();
        if trimmed.is_empty() {
            continue;
        }
        let v = trimmed
            .parse::<i64>()
            .map_err(|err| format!("invalid integer in CENTER list ({trimmed}): {err}"))?;
        nums.push(v);
    }
    if nums.len() != 20 {
        return Err(format!(
            "parsed {} CENTER integers, expected 20",
            nums.len()
        ));
    }
    let mut out = [0i64; 20];
    out.copy_from_slice(&nums);
    Ok(out)
}

// ---------------------------------------------------------------------------
// Independent Q(sqrt(3)) check_pair.py verifier
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct QSqrt3(BigRational, BigRational);

impl QSqrt3 {
    fn zero() -> Self {
        Self(BigRational::zero(), BigRational::zero())
    }
    fn from_rat(r: BigRational) -> Self {
        Self(r, BigRational::zero())
    }
    fn from_int(v: i64) -> Self {
        Self(
            BigRational::from_integer(BigInt::from(v)),
            BigRational::zero(),
        )
    }
    fn add(&self, other: &Self) -> Self {
        Self(&self.0 + &other.0, &self.1 + &other.1)
    }
    fn scale_int(&self, c: i64) -> Self {
        let k = BigRational::from_integer(BigInt::from(c));
        Self(&self.0 * &k, &self.1 * &k)
    }
    fn scale_rat(&self, c: &BigRational) -> Self {
        Self(&self.0 * c, &self.1 * c)
    }
    fn mul(&self, other: &Self) -> Self {
        let three = BigRational::from_integer(BigInt::from(3));
        Self(
            &self.0 * &other.0 + &three * &self.1 * &other.1,
            &self.0 * &other.1 + &self.1 * &other.0,
        )
    }
    fn bound_abs(&self, lo_rat: &BigRational, hi_rat: &BigRational) -> BigRational {
        let v1 = (&self.0 + &self.1 * lo_rat).abs();
        let v2 = (&self.0 + &self.1 * hi_rat).abs();
        v1.max(v2)
    }
}

type QuatQ3 = [QSqrt3; 4];

const HAMILTON_SIGNS: [[i64; 4]; 4] =
    [[1, 1, 1, 1], [1, -1, 1, -1], [1, -1, -1, 1], [1, 1, -1, -1]];

fn qq3_zero() -> QuatQ3 {
    [
        QSqrt3::zero(),
        QSqrt3::zero(),
        QSqrt3::zero(),
        QSqrt3::zero(),
    ]
}

fn qq3_basis(idx: usize) -> QuatQ3 {
    let mut q = qq3_zero();
    q[idx] = QSqrt3::from_int(1);
    q
}

fn qq3_neg(q: &QuatQ3) -> QuatQ3 {
    [
        q[0].scale_int(-1),
        q[1].scale_int(-1),
        q[2].scale_int(-1),
        q[3].scale_int(-1),
    ]
}

fn qq3_conj(q: &QuatQ3) -> QuatQ3 {
    [
        q[0].clone(),
        q[1].scale_int(-1),
        q[2].scale_int(-1),
        q[3].scale_int(-1),
    ]
}

fn qq3_dot(a: &QuatQ3, b: &QuatQ3) -> QSqrt3 {
    let mut acc = QSqrt3::zero();
    for i in 0..4 {
        acc = acc.add(&a[i].mul(&b[i]));
    }
    acc
}

fn qq3_mul(p: &QuatQ3, q: &QuatQ3) -> QuatQ3 {
    let mut res = qq3_zero();
    for i in 0..4 {
        for j in 0..4 {
            let k = i ^ j;
            let term = p[i].mul(&q[j]).scale_int(HAMILTON_SIGNS[i][j]);
            res[k] = res[k].add(&term);
        }
    }
    res
}

fn qq3_inner(left: &[QuatQ3; 6], right: &[QuatQ3; 6]) -> QuatQ3 {
    let mut out = qq3_zero();
    for m in 0..6 {
        let p = qq3_mul(&qq3_conj(&left[m]), &right[m]);
        for k in 0..4 {
            out[k] = out[k].add(&p[k]);
        }
    }
    out
}

struct IndependentCheckPairOut {
    within_basis: usize,
    cross_basis: usize,
    sign_flip_exchanges: usize,
    inverse_norm_upper_21dp: String,
    contraction_upper_21dp: String,
    displacement_upper_21dp: String,
    image_radius_upper_21dp: String,
}

fn run_independent_check_pair(
    center: &[i64; 20],
    radius: &BigRational,
    repeat_axis_quartet: bool,
) -> Result<IndependentCheckPairOut, String> {
    // Build the 4 bases over Q(sqrt(3)).
    let mut bases: Vec<Vec<[QuatQ3; 6]>> = Vec::with_capacity(4);
    let mut ident = Vec::with_capacity(6);
    for j in 0..6 {
        let mut col = std::array::from_fn(|_| qq3_zero());
        col[j] = qq3_basis(0);
        ident.push(col);
    }
    bases.push(ident);

    let omega: [QuatQ3; 3] = [
        [
            QSqrt3::from_int(2),
            QSqrt3::zero(),
            QSqrt3::zero(),
            QSqrt3::zero(),
        ],
        [
            QSqrt3::from_int(-1),
            QSqrt3(BigRational::zero(), BigRational::one()),
            QSqrt3::zero(),
            QSqrt3::zero(),
        ],
        [
            QSqrt3::from_int(-1),
            QSqrt3(BigRational::zero(), -BigRational::one()),
            QSqrt3::zero(),
            QSqrt3::zero(),
        ],
    ];
    let axes = [
        qq3_basis(0),
        qq3_basis(1),
        if repeat_axis_quartet {
            qq3_basis(1)
        } else {
            qq3_basis(2)
        },
    ];
    for (t, axis) in axes.iter().enumerate() {
        let mut setting = Vec::with_capacity(6);
        for c in 0..3 {
            for &sign in &[1i64, -1i64] {
                let mut col = std::array::from_fn(|_| qq3_zero());
                let signed_axis = if sign == 1 {
                    axis.clone()
                } else {
                    qq3_neg(axis)
                };
                for r in 0..3 {
                    let x = &omega[(t * r * r + r * c) % 3];
                    col[2 * r] = x.clone();
                    col[2 * r + 1] = qq3_mul(x, &signed_axis);
                }
                setting.push(col);
            }
        }
        bases.push(setting);
    }

    // Verify all 144 within-basis, 216 cross-basis, and 18 sign-flip exchanges.
    let sizes = [1i64, 24, 24, 24];
    let mut within_basis = 0usize;
    let mut cross_basis = 0usize;
    for i in 0..4 {
        for j in i..4 {
            for k in 0..6 {
                for ell in 0..6 {
                    let q = qq3_inner(&bases[i][k], &bases[j][ell]);
                    if i == j {
                        let expected = if k == ell {
                            [
                                QSqrt3::from_int(sizes[i]),
                                QSqrt3::zero(),
                                QSqrt3::zero(),
                                QSqrt3::zero(),
                            ]
                        } else {
                            qq3_zero()
                        };
                        if q != expected {
                            return Err(format!("within-basis Gram failed at ({i},{k},{ell})"));
                        }
                        within_basis += 1;
                    } else {
                        let lhs = qq3_dot(&q, &q).scale_int(6);
                        let rhs = QSqrt3::from_int(sizes[i] * sizes[j]);
                        if lhs != rhs {
                            return Err(format!(
                                "cross-basis MUB Gram failed at ({i},{j},{k},{ell})"
                            ));
                        }
                        cross_basis += 1;
                    }
                }
            }
        }
    }
    let mut sign_flip_exchanges = 0usize;
    for b in &bases[1..4] {
        for idx in 0..6 {
            let flipped: [QuatQ3; 6] = std::array::from_fn(|k| {
                if k % 2 == 0 {
                    b[idx][k].clone()
                } else {
                    qq3_neg(&b[idx][k])
                }
            });
            if flipped != b[idx ^ 1] {
                return Err(format!("sign-flip exchange failed at col {idx}"));
            }
            sign_flip_exchanges += 1;
        }
    }
    if within_basis != 144 || cross_basis != 216 || sign_flip_exchanges != 18 {
        return Err("unexpected basis check counts".to_string());
    }

    // Build exact Q(sqrt(3)) system at center.
    let den50 = pow10_bigint(50);
    let lo50 = (BigInt::from(3) * &den50 * &den50).sqrt();
    let sqrt3_lo = BigRational::new(lo50.clone(), den50.clone());
    let sqrt3_hi = BigRational::new(lo50 + BigInt::one(), den50);

    let scale_bi = BigInt::from(CENTER_SCALE_I64);
    let mut y: [QuatQ3; 6] = std::array::from_fn(|_| qq3_zero());
    y[0] = qq3_basis(0);
    for m in 0..5 {
        for k in 0..4 {
            y[m + 1][k] = QSqrt3::from_rat(BigRational::new(
                BigInt::from(center[4 * m + k]),
                scale_bi.clone(),
            ));
        }
    }

    let mut constraints: Vec<(&[QuatQ3; 6], i64)> = Vec::with_capacity(20);
    for col in &bases[0][1..6] {
        constraints.push((col, 1));
    }
    for b in &bases[1..4] {
        for col in &b[0..5] {
            constraints.push((col, 24));
        }
    }

    let basis4 = [qq3_basis(0), qq3_basis(1), qq3_basis(2), qq3_basis(3)];
    let mut vals: Vec<QSqrt3> = Vec::with_capacity(20);
    let mut jacobian: Vec<Vec<QSqrt3>> = Vec::with_capacity(20);
    let mut row_hess: Vec<BigRational> = Vec::with_capacity(20);

    for (col, target) in constraints {
        let at_c = qq3_inner(col, &y);
        let mut dirs: Vec<QuatQ3> = Vec::with_capacity(20);
        for coord in 1..6 {
            let cconj = qq3_conj(&col[coord]);
            for comp in &basis4 {
                dirs.push(qq3_mul(&cconj, comp));
            }
        }
        vals.push(qq3_dot(&at_c, &at_c).add(&QSqrt3::from_int(-target)));
        let row: Vec<QSqrt3> = dirs
            .iter()
            .map(|d| qq3_dot(&at_c, d).scale_int(2))
            .collect();
        jacobian.push(row);
        let mut h = BigRational::zero();
        for u in &dirs {
            for v in &dirs {
                h += qq3_dot(u, v).scale_int(2).bound_abs(&sqrt3_lo, &sqrt3_hi);
            }
        }
        row_hess.push(h);
    }

    // Substitute root = floor(sqrt(3 * 10^16)) / 10^8 = 4330127 / 2500000 and invert via Bareiss.
    let den8 = pow10_bigint(8);
    let root_rat = BigRational::new((BigInt::from(3) * &den8 * &den8).sqrt(), den8);
    let mut a_rat: Vec<Vec<BigRational>> = Vec::with_capacity(20);
    let mut common_den = BigInt::one();
    for row in &jacobian {
        let mut a_row = Vec::with_capacity(20);
        for entry in row {
            let v = &entry.0 + &entry.1 * &root_rat;
            common_den = lcm_bigint(&common_den, v.denom());
            a_row.push(v);
        }
        a_rat.push(a_row);
    }
    let a_int: Vec<Vec<BigInt>> = a_rat
        .iter()
        .map(|row| {
            row.iter()
                .map(|v| v.numer() * (&common_den / v.denom()))
                .collect()
        })
        .collect();
    let (det, adj) = bareiss_invert_bigint_matrix(&a_int)?;
    let b_rat: Vec<Vec<BigRational>> = adj
        .iter()
        .map(|row| {
            row.iter()
                .map(|v| BigRational::new(v * &common_den, det.clone()))
                .collect()
        })
        .collect();

    // Verify B * A == I.
    for i in 0..20 {
        for j in 0..20 {
            let mut acc = BigRational::zero();
            for k in 0..20 {
                acc += &b_rat[i][k] * &a_rat[k][j];
            }
            let expected = if i == j {
                BigRational::one()
            } else {
                BigRational::zero()
            };
            if acc != expected {
                return Err(format!("independent B*A != I at ({i},{j})"));
            }
        }
    }

    let mut b_norm = BigRational::zero();
    for row in &b_rat {
        let s: BigRational = row.iter().map(|x| x.abs()).sum();
        if s > b_norm {
            b_norm = s;
        }
    }
    let mut max_jac_plus_hess = BigRational::zero();
    for i in 0..20 {
        let mut err = BigRational::zero();
        for j in 0..20 {
            let diff = jacobian[i][j].add(&QSqrt3::from_rat(-a_rat[i][j].clone()));
            err += diff.bound_abs(&sqrt3_lo, &sqrt3_hi);
        }
        let total_i = err + radius * &row_hess[i];
        if total_i > max_jac_plus_hess {
            max_jac_plus_hess = total_i;
        }
    }
    let kappa = &b_norm * max_jac_plus_hess;

    let mut displacement = BigRational::zero();
    for row in &b_rat {
        let mut acc = QSqrt3::zero();
        for (b_ij, f_j) in row.iter().zip(vals.iter()) {
            acc = acc.add(&f_j.scale_rat(b_ij));
        }
        let mag = acc.bound_abs(&sqrt3_lo, &sqrt3_hi);
        if mag > displacement {
            displacement = mag;
        }
    }
    let image = &displacement + &kappa * radius;

    let one_10k = BigRational::new(BigInt::one(), BigInt::from(10_000));
    let one_1e11 = BigRational::new(BigInt::one(), pow10_bigint(11));
    if kappa >= one_10k || displacement >= one_1e11 || image >= *radius {
        return Err(format!(
            "independent check_pair contraction failed: kappa={}, disp={}, image={}",
            format_ratio(&kappa),
            format_ratio(&displacement),
            format_ratio(&image)
        ));
    }

    Ok(IndependentCheckPairOut {
        within_basis,
        cross_basis,
        sign_flip_exchanges,
        inverse_norm_upper_21dp: format_decimal_upper(&b_norm, 21),
        contraction_upper_21dp: format_decimal_upper(&kappa, 21),
        displacement_upper_21dp: format_decimal_upper(&displacement, 21),
        image_radius_upper_21dp: format_decimal_upper(&image, 21),
    })
}

// ---------------------------------------------------------------------------
// Primary 10^24 fixed-scale Hamilton interval nonextension (certify_pair_no_third.py)
// ---------------------------------------------------------------------------

struct PrimaryNonextOut {
    cofactor_norm_sq_box: Box24,
    positive_minor_box: Box24,
    negative_minor_box: Box24,
    cofactor_norm_sq: [String; 2],
    positive_minor: [String; 2],
    negative_minor: [String; 2],
}

fn run_primary_nonextension(
    center: &[i64; 20],
    inflate_box_radius: bool,
    use_singular_minor_rows: bool,
    duplicate_axis_row: bool,
) -> Result<PrimaryNonextOut, String> {
    let s24 = Box24::scale();
    let unit_10 = pow10_bigint(10);
    let rad_units = if inflate_box_radius {
        pow10_bigint(21) // 10^-3 in 10^24 units
    } else {
        pow10_bigint(15) // 10^-9 in 10^24 units
    };

    let mut x: [[Box24; 4]; 6] = std::array::from_fn(|_| {
        [
            Box24::from_int(0),
            Box24::from_int(0),
            Box24::from_int(0),
            Box24::from_int(0),
        ]
    });
    x[0] = [
        Box24::from_int(1),
        Box24::from_int(0),
        Box24::from_int(0),
        Box24::from_int(0),
    ];
    for m in 0..5 {
        for k in 0..4 {
            let base = BigInt::from(center[4 * m + k]) * &unit_10;
            x[m + 1][k] = Box24::raw(&base - &rad_units, &base + &rad_units)?;
        }
    }

    let rows = axrows_box24(&x);
    let mut five: Vec<Vec<Box24>> = rows[1..6].to_vec();
    if duplicate_axis_row {
        five[1] = five[0].clone();
    }

    let mut cofactors: Vec<Box24> = Vec::with_capacity(6);
    for j in 0..6 {
        let sub: Vec<Vec<Box24>> = five
            .iter()
            .map(|r| {
                r.iter()
                    .enumerate()
                    .filter(|&(col_idx, _)| col_idx != j)
                    .map(|(_, v)| v.clone())
                    .collect()
            })
            .collect();
        let d = box24_det(&sub);
        cofactors.push(if j % 2 == 0 { d } else { d.neg() });
    }

    let mut norm2 = Box24::from_int(0);
    for c in &cofactors[0..3] {
        let sq = c.mul(c);
        let clamped = Box24::raw(sq.lo.max(BigInt::zero()), sq.hi)?;
        norm2 = norm2.add(&clamped);
    }
    if norm2.lo <= s24 {
        return Err(format!(
            "primary cofactor norm2.lo <= S: {} <= {}",
            norm2.lo, s24
        ));
    }
    let fac = norm2.sqrt()?.reciprocal()?;
    let axes: Vec<Box24> = cofactors.iter().map(|c| c.mul(&fac)).collect();

    let eval_minor = |sign: i64, ids: [usize; 4]| -> Result<Box24, String> {
        let half = Box24::raw(&s24 / 2, &s24 / 2)?;
        let sn = Box24::from_int(3).sqrt()?.mul(&half);
        let e: [[Box24; 4]; 4] = std::array::from_fn(|j| {
            std::array::from_fn(|i| Box24::from_int(if i == j { 1 } else { 0 }))
        });
        let powers: [[Box24; 4]; 3] = [
            e[0].clone(),
            [half.neg(), sn.neg(), Box24::from_int(0), Box24::from_int(0)],
            [
                half.neg(),
                sn.clone(),
                Box24::from_int(0),
                Box24::from_int(0),
            ],
        ];
        let mut z: Vec<[Box24; 4]> = Vec::with_capacity(6);
        for r in 0..3 {
            for k in 0..2 {
                let q = if r == 0 {
                    e[0].clone()
                } else {
                    let s_factor = Box24::from_int(sign * if r == 1 { 1 } else { -1 }).mul(&sn);
                    [
                        half.neg(),
                        s_factor.mul(&axes[3 * k]),
                        s_factor.mul(&axes[3 * k + 1]),
                        s_factor.mul(&axes[3 * k + 2]),
                    ]
                };
                z.push(q24_mul(&x[2 * r + k], &q));
            }
        }
        let mut cross_rows: Vec<Vec<Box24>> = Vec::with_capacity(9);
        for t in 0..3 {
            for c in 0..3 {
                let p = [
                    &powers[0],
                    &powers[(t + c) % 3],
                    &powers[(4 * t + 2 * c) % 3],
                ];
                let a = q24_sum(&[
                    q24_mul(p[0], &z[0]),
                    q24_mul(p[1], &z[2]),
                    q24_mul(p[2], &z[4]),
                ]);
                let b_inner = q24_sum(&[
                    q24_mul(p[0], &z[1]),
                    q24_mul(p[1], &z[3]),
                    q24_mul(p[2], &z[5]),
                ]);
                let b = q24_mul(&q24_conj(&e[t]), &b_inner);
                let row = q24_conj(&q24_mul(&q24_conj(&a), &b));
                cross_rows.push(row.to_vec());
            }
        }
        let selected: Vec<Vec<Box24>> = ids.iter().map(|&idx| cross_rows[idx].clone()).collect();
        Ok(box24_det(&selected))
    };

    let pos_ids = if use_singular_minor_rows {
        [0, 1, 2, 4]
    } else {
        [4, 5, 7, 8]
    };
    let pos_minor = eval_minor(1, pos_ids)?;
    let neg_minor = eval_minor(-1, [1, 6, 7, 8])?;

    let ten_s = BigInt::from(10) * &s24;
    if pos_minor.lo <= ten_s {
        return Err(format!(
            "positive minor failed > 10: [{}, {}]",
            pos_minor.lo, pos_minor.hi
        ));
    }
    if -&neg_minor.hi <= ten_s {
        return Err(format!(
            "negative minor failed < -10: [{}, {}]",
            neg_minor.lo, neg_minor.hi
        ));
    }

    Ok(PrimaryNonextOut {
        cofactor_norm_sq: norm2.unreduced_endpoints(),
        positive_minor: pos_minor.unreduced_endpoints(),
        negative_minor: neg_minor.unreduced_endpoints(),
        cofactor_norm_sq_box: norm2,
        positive_minor_box: pos_minor,
        negative_minor_box: neg_minor,
    })
}

// ---------------------------------------------------------------------------
// Independent exact BigRational C + Cj dyadic d = 2^100 audit (independent_audit.py)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct RatInterval {
    lo: BigRational,
    hi: BigRational,
}

impl RatInterval {
    fn fixed(q: BigRational) -> Self {
        Self {
            lo: q.clone(),
            hi: q,
        }
    }
    fn from_int(v: i64) -> Self {
        Self::fixed(BigRational::from_integer(BigInt::from(v)))
    }
    fn add(&self, other: &Self) -> Self {
        Self {
            lo: &self.lo + &other.lo,
            hi: &self.hi + &other.hi,
        }
    }
    fn neg(&self) -> Self {
        Self {
            lo: -&self.hi,
            hi: -&self.lo,
        }
    }
    fn mul(&self, other: &Self) -> Self {
        let t0 = &self.lo * &other.lo;
        let t1 = &self.lo * &other.hi;
        let t2 = &self.hi * &other.lo;
        let t3 = &self.hi * &other.hi;
        let lo = t0.clone().min(t1.clone()).min(t2.clone()).min(t3.clone());
        let hi = t0.max(t1).max(t2).max(t3);
        Self { lo, hi }
    }
    fn sqrtbox(&self) -> Result<Self, String> {
        if !self.lo.is_positive() {
            return Err("sqrtbox requires lo > 0".to_string());
        }
        let d = BigInt::one() << 100usize;
        let d2 = &d * &d;
        let floor_sqrt = |x: &BigRational| -> BigInt { ((x.numer() * &d2) / x.denom()).sqrt() };
        let lo = BigRational::new(floor_sqrt(&self.lo), d.clone());
        let hi = BigRational::new(floor_sqrt(&self.hi) + BigInt::one(), d);
        Ok(Self { lo, hi })
    }
}

type CInterval = (RatInterval, RatInterval);
type HInterval = (CInterval, CInterval);

fn c_plus(p: &CInterval, q: &CInterval) -> CInterval {
    (p.0.add(&q.0), p.1.add(&q.1))
}

fn c_neg(p: &CInterval) -> CInterval {
    (p.0.neg(), p.1.neg())
}

fn c_conj(p: &CInterval) -> CInterval {
    (p.0.clone(), p.1.neg())
}

fn c_mul(p: &CInterval, q: &CInterval) -> CInterval {
    (
        p.0.mul(&q.0).add(&p.1.mul(&q.1).neg()),
        p.0.mul(&q.1).add(&p.1.mul(&q.0)),
    )
}

fn h_mul(p: &HInterval, q: &HInterval) -> HInterval {
    (
        c_plus(&c_mul(&p.0, &q.0), &c_neg(&c_mul(&p.1, &c_conj(&q.1)))),
        c_plus(&c_mul(&p.0, &q.1), &c_mul(&p.1, &c_conj(&q.0))),
    )
}

fn h_conj(q: &HInterval) -> HInterval {
    (c_conj(&q.0), c_neg(&q.1))
}

fn h_sum(items: &[HInterval]) -> HInterval {
    let mut acc = (
        (RatInterval::from_int(0), RatInterval::from_int(0)),
        (RatInterval::from_int(0), RatInterval::from_int(0)),
    );
    for q in items {
        acc = (c_plus(&acc.0, &q.0), c_plus(&acc.1, &q.1));
    }
    acc
}

fn h_from_parts(parts: [RatInterval; 4]) -> HInterval {
    let [a, b, c, d] = parts;
    ((a, b), (c, d))
}

fn rat_interval_det(a: &[Vec<RatInterval>]) -> RatInterval {
    if a.len() == 1 {
        return a[0][0].clone();
    }
    let mut total = RatInterval::from_int(0);
    for (j, v) in a[0].iter().enumerate() {
        let sub: Vec<Vec<RatInterval>> = a[1..]
            .iter()
            .map(|r| {
                r.iter()
                    .enumerate()
                    .filter(|&(c, _)| c != j)
                    .map(|(_, val)| val.clone())
                    .collect()
            })
            .collect();
        let w = v.mul(&rat_interval_det(&sub));
        total = total.add(&if j % 2 == 1 { w.neg() } else { w });
    }
    total
}

struct IndependentCcjOut {
    cofactor_norm_sq: RatInterval,
    positive_minor: RatInterval,
    negative_minor: RatInterval,
}

fn run_independent_ccj_audit(center: &[i64; 20]) -> Result<IndependentCcjOut, String> {
    let rad = BigRational::new(BigInt::one(), pow10_bigint(9));
    let scale = BigInt::from(CENTER_SCALE_I64);
    let coords: Vec<RatInterval> = center
        .iter()
        .map(|&x| {
            let c = BigRational::new(BigInt::from(x), scale.clone());
            RatInterval {
                lo: &c - &rad,
                hi: &c + &rad,
            }
        })
        .collect();
    let e: [HInterval; 4] = std::array::from_fn(|j| {
        h_from_parts(std::array::from_fn(|i| {
            RatInterval::from_int(if i == j { 1 } else { 0 })
        }))
    });
    let mut x: Vec<HInterval> = Vec::with_capacity(6);
    x.push(e[0].clone());
    for j in 0..5 {
        x.push(h_from_parts([
            coords[4 * j].clone(),
            coords[4 * j + 1].clone(),
            coords[4 * j + 2].clone(),
            coords[4 * j + 3].clone(),
        ]));
    }

    let mut axis_matrix: Vec<Vec<RatInterval>> = Vec::with_capacity(6);
    for &(r, s) in &[(1usize, 0usize), (2, 1), (0, 2)] {
        let mut row0 = Vec::with_capacity(6);
        let mut row1 = Vec::with_capacity(6);
        for k in 0..2 {
            for d in 1..4 {
                let prod = h_mul(&x[2 * r + k], &h_mul(&e[d], &h_conj(&x[2 * s + k])));
                row0.push(prod.0 .0);
                row1.push(prod.0 .1);
            }
        }
        axis_matrix.push(row0);
        axis_matrix.push(row1);
    }

    let five = &axis_matrix[1..6];
    let mut cofactor: Vec<RatInterval> = Vec::with_capacity(6);
    for j in 0..6 {
        let sub: Vec<Vec<RatInterval>> = five
            .iter()
            .map(|r| {
                r.iter()
                    .enumerate()
                    .filter(|&(c, _)| c != j)
                    .map(|(_, val)| val.clone())
                    .collect()
            })
            .collect();
        let d = rat_interval_det(&sub);
        cofactor.push(if j % 2 == 1 { d.neg() } else { d });
    }

    let mut norm2 = RatInterval::from_int(0);
    for c in &cofactor[0..3] {
        norm2 = norm2.add(&c.mul(c));
    }
    let length = norm2.sqrtbox()?;
    let inv_len = RatInterval {
        lo: length.hi.recip(),
        hi: length.lo.recip(),
    };
    let direction: Vec<RatInterval> = cofactor.iter().map(|c| c.mul(&inv_len)).collect();

    let half = RatInterval::fixed(BigRational::new(BigInt::one(), BigInt::from(2)));
    let s = half.mul(&RatInterval::from_int(3).sqrtbox()?);
    let z0 = RatInterval::from_int(0);
    let conj_phase: [HInterval; 3] = [
        e[0].clone(),
        h_from_parts([half.neg(), s.neg(), z0.clone(), z0.clone()]),
        h_from_parts([half.neg(), s.clone(), z0.clone(), z0]),
    ];

    let eval_minor = |sign: i64, ids: [usize; 4]| -> RatInterval {
        let mut w: Vec<HInterval> = Vec::with_capacity(6);
        for r in 0..3 {
            for k in 0..2 {
                let factor = if r == 0 {
                    e[0].clone()
                } else {
                    let sg = RatInterval::from_int((if r == 1 { 1 } else { -1 }) * sign);
                    let u0 = sg.mul(&s.mul(&direction[3 * k]));
                    let u1 = sg.mul(&s.mul(&direction[3 * k + 1]));
                    let u2 = sg.mul(&s.mul(&direction[3 * k + 2]));
                    h_from_parts([half.neg(), u0, u1, u2])
                };
                w.push(h_mul(&x[2 * r + k], &factor));
            }
        }
        let mut mat: Vec<Vec<RatInterval>> = Vec::with_capacity(4);
        for idx in ids {
            let t = idx / 3;
            let c = idx % 3;
            let p = [
                &conj_phase[0],
                &conj_phase[(t + c) % 3],
                &conj_phase[(4 * t + 2 * c) % 3],
            ];
            let a = h_sum(&[h_mul(p[0], &w[0]), h_mul(p[1], &w[2]), h_mul(p[2], &w[4])]);
            let ec = h_conj(&e[t]);
            let b = h_sum(&[
                h_mul(&h_mul(&ec, p[0]), &w[1]),
                h_mul(&h_mul(&ec, p[1]), &w[3]),
                h_mul(&h_mul(&ec, p[2]), &w[5]),
            ]);
            let ac = h_conj(&a);
            let row: Vec<RatInterval> = e
                .iter()
                .map(|ext| h_mul(&ac, &h_mul(&b, ext)).0 .0)
                .collect();
            mat.push(row);
        }
        rat_interval_det(&mat)
    };

    let positive_minor = eval_minor(1, [4, 5, 7, 8]);
    let negative_minor = eval_minor(-1, [1, 6, 7, 8]);
    let ten = BigRational::from_integer(BigInt::from(10));
    if positive_minor.lo <= ten || negative_minor.hi >= -&ten {
        return Err("independent C+Cj minor failed |minor| > 10".to_string());
    }

    Ok(IndependentCcjOut {
        cofactor_norm_sq: norm2,
        positive_minor,
        negative_minor,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::quaternionic_obstructions::verification_package_root;

    fn fixed_pair_zip_path() -> std::path::PathBuf {
        verification_package_root().join("kits/fixed-pair-v1.4.zip")
    }

    #[test]
    fn test_fixed_pair_full_replay_matches_archived_endpoints() {
        let report = verify_fixed_pair_archive(&fixed_pair_zip_path())
            .expect("fixed-pair-v1.4.zip replay must pass");
        assert_eq!(report.authority_effect, "None");
        assert!(report.accepted);
        assert_eq!(report.archive_sha256, FIXED_PAIR_ZIP_SHA256);
        assert_eq!(report.manifest_sha256, FIXED_PAIR_MANIFEST_SHA256);
        assert_eq!(report.verified_members, 9);
        assert_eq!(report.independent_within_basis, 144);
        assert_eq!(report.independent_cross_basis, 216);
        assert_eq!(report.independent_sign_flip_exchanges, 18);
        assert_eq!(
            report.independent_inverse_norm_upper_21dp,
            "4.577519633238731087465"
        );
        assert_eq!(
            report.independent_contraction_upper_21dp,
            "0.000007139257889666667"
        );
        assert_eq!(
            report.independent_displacement_upper_21dp,
            "0.000000000000004878576"
        );
        assert_eq!(
            report.independent_image_radius_upper_21dp,
            "0.000000000000012017834"
        );
        assert!(report.primary_endpoints_match_archived);
        assert!(report.independent_audit_matches_archived);
        assert!(report.strict_paper_enclosures_hold);
    }

    #[test]
    fn neg_control_fixed_pair_perturbed_center_fails() {
        let bytes = std::fs::read(fixed_pair_zip_path()).expect("read zip");
        let opts = FixedPairOptions {
            perturb_center_coord2: true,
            ..Default::default()
        };
        let err = verify_fixed_pair_bytes(&bytes, opts).unwrap_err();
        assert!(
            err.contains("Krawczyk contraction failed"),
            "expected Krawczyk contraction failure, got: {err}"
        );
    }

    #[test]
    fn neg_control_fixed_pair_repeated_axis_quartet_fails() {
        let bytes = std::fs::read(fixed_pair_zip_path()).expect("read zip");
        let opts = FixedPairOptions {
            repeat_axis_quartet: true,
            ..Default::default()
        };
        let err = verify_fixed_pair_bytes(&bytes, opts).unwrap_err();
        assert!(
            err.contains("cross-basis MUB Gram failed"),
            "expected cross-basis MUB Gram failure, got: {err}"
        );
    }

    #[test]
    fn neg_control_fixed_pair_inflated_box_radius_fails() {
        let bytes = std::fs::read(fixed_pair_zip_path()).expect("read zip");
        let opts = FixedPairOptions {
            inflate_box_radius: true,
            ..Default::default()
        };
        let err = verify_fixed_pair_bytes(&bytes, opts).unwrap_err();
        assert!(
            err.contains("positive minor failed > 10"),
            "expected positive minor failure before endpoint comparison, got: {err}"
        );
    }

    #[test]
    fn neg_control_fixed_pair_singular_minor_rows_enclosing_zero_fails() {
        let bytes = std::fs::read(fixed_pair_zip_path()).expect("read zip");
        let opts = FixedPairOptions {
            use_singular_minor_rows: true,
            ..Default::default()
        };
        let err = verify_fixed_pair_bytes(&bytes, opts).unwrap_err();
        assert!(
            err.contains("positive minor failed > 10"),
            "expected positive minor failure before endpoint comparison, got: {err}"
        );
    }

    #[test]
    fn neg_control_fixed_pair_duplicate_axis_row_fails() {
        let bytes = std::fs::read(fixed_pair_zip_path()).expect("read zip");
        let opts = FixedPairOptions {
            duplicate_axis_row: true,
            ..Default::default()
        };
        let err = verify_fixed_pair_bytes(&bytes, opts).unwrap_err();
        assert!(
            err.contains("primary cofactor norm2.lo <= S"),
            "expected primary cofactor norm failure on duplicate axis row, got: {err}"
        );
    }

    #[test]
    fn neg_control_fixed_pair_tampered_archive_fails() {
        let mut bytes = std::fs::read(fixed_pair_zip_path()).expect("read zip");
        let mid = bytes.len() / 2;
        bytes[mid] ^= 0xff;
        let err = verify_fixed_pair_bytes(&bytes, FixedPairOptions::default()).unwrap_err();
        assert!(
            err.contains("fixed-pair-v1.4.zip SHA-256 mismatch"),
            "expected SHA-256 custody mismatch, got: {err}"
        );
    }
}
