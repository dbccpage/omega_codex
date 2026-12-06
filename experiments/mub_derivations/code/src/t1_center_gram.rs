//! Full zero-float native Rust replay of Noah Erlwein's `T1-center-proof.zip`
//! (Feature F06 — Target B1: `T_1` positive dyadic Gram recovery).
//!
//! Replays the following center-triple certificates without
//! Python, NumPy, or any floating-point arithmetic:
//! 1. Manifest integrity (`MANIFEST.json` SHA-256 + all 18 member sizes and SHA-256s).
//! 2. Exact `BigInt` Hermitian Bareiss leading principal minors on all 6 dyadic Gram blocks
//!    `[30, 30, 30, 8, 6, 6]` (denominator `2^46`) strictly above BOTH `1/512` (matching all
//!    6 archived `minors_sha256` digests) AND `1/1000`.
//! 3. Exact integer-only conditioning (`W` `916x1048`, `A_low` `1048x2836`, `R` `2836x916`,
//!    denominator `2^17`) via `std::thread::scope` and `u128`-guarded exact integer matmuls,
//!    matching every exact numerator and denominator of `center-integer.json` (`||W||_2 <= 2`,
//!    `||R||_2 <= 4`, `||W A_low R - I||_2 <= 226037569/8589934592 < 1/2`,
//!    `sigma_916(A_low) >= 8363897023/68719476736 > 1/16`).
//! 4. Exact normalization, attainment and gradient at all 36 rays, with modular rank 132
//!    on their jets. The 916-dimensional kernel therefore contains the target.
//! 5. Exact 140-bit `BigInt` interval regeneration of all 18 `T_1` measurement vectors, 36
//!    orbit rays / 12 clock-class representatives, and `F_mean_agreement` cross-checked
//!    entry-for-entry against `analytic/face-data-70.json`, followed by the zero-float
//!    `BigInt`/`BigRational` coefficient bridge (`12x12` exact `GaussianRat` normal-equation
//!    right inverse, `map_error < 1/32`, `32 * total < 1/1000`, giving corrected positive
//!    dyadic Gram margin `> 61/64000 > 0` at `F_* = (861 - 38 sqrt(3)) / 4554`).
//!
//! AuthorityEffect: None.

use std::collections::BTreeMap;
use std::path::Path;

use crate::arithmetic::cyclotomic::{Cyc24, GaussianRat};
use crate::arithmetic::rational::{ri, rq, Rational};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use serde::Serialize;

use crate::archive_io::{
    ceil_sqrt_bigint, ceil_sqrt_u128, div_ceil_bigint, div_floor_bigint, parse_json,
    parse_npy_i64_2d, rounddiv_bigint, sha256_hex, JsonValue, ZipBytesArchive,
};
use crate::center_locus::{certify_center_locus, witness_delta, witness_state, CenterReport, L1};

pub const T1_CENTER_ZIP_SHA256: &str =
    "80ed1c7b0aea532d55e0ab50f52de0ff821c9da9d69ce1fe89cbbcd9c3f8f72f";
pub const MANIFEST_SHA256: &str =
    "e1c600048f225d8549cdb9b0319ea8cea94d51a306f1f659f55de3710fc349a9";
pub const CONDITION_NPZ_SHA256: &str =
    "3ca912f28832e3005b753050adacb11214d5a6af902ee97f22f7bb387539235e";
pub const FACE_DATA_NPZ_SHA256: &str =
    "ce5173d19261856ffd0f25ca19b49da6ad06da0e604306503b78d396ba570a04";
pub const FACE_DATA_70_SHA256: &str =
    "e328684bed3ae50243f6c6ead6a755a2efb331cbe667645792b1543ea882adb6";
pub const WITNESS_PY_SHA256: &str =
    "fbf281b1994a55b5c7ac16380607c40d47080686c9d8b671671f6bc542b1e869";

pub const BLOCK_SIZES: [usize; 6] = [30, 30, 30, 8, 6, 6];
pub const EXPECTED_MINORS_SHA256_SHIFT9: [&str; 6] = [
    "96d7e0237d386570ae179818294d625083cb403d1d942dae209e945be704d38a",
    "caa91886d35287d8c3ef49a22fa72c441a5b17640c29988f52e7414c617dce07",
    "43e50226a4820d7566d3c872a809d7eb48b4adf5e867493118d5a181b27c63db",
    "fb4689ab2330a16916dbadcc5ffa3096da3ffb16a77bc97f4a0e28dde13809ef",
    "54d960143b431b53829e13c1006280910b4e44bd261fc50d89e9bd0496e58763",
    "cdd4b36458286cb40a426806f249295b8585a7366ca81df4316cef3f3522e50e",
];

pub const EXPECTED_WWSTAR_ABS_ROW_NUM: u128 = 17_217_196_238;
pub const EXPECTED_RSTARR_ABS_ROW_NUM: u128 = 76_195_101_747;
pub const EXPECTED_ROUNDING_FROB_SQ_NUM: u128 = 7_390_742_780_757_377;
pub const EXPECTED_ROUNDING_FROB_UPPER: &str = "42984715/8589934592";
pub const EXPECTED_COMPRESSED_FROB_SQ_NUM: u128 = 11_706_681_243_552_381;
pub const EXPECTED_COMPRESSED_ROW_NUM: u128 = 168_810_382;
pub const EXPECTED_COMPRESSED_COL_NUM: u128 = 189_561_376;
pub const EXPECTED_COMPRESSED_UPPER: &str = "54098709/8589934592";
pub const EXPECTED_FINAL_BOUND: &str = "226037569/8589934592";
pub const EXPECTED_SIGMA916_LOWER: &str = "8363897023/68719476736";

const COND_Q: i64 = 1i64 << 17; // 131_072
const COND_Q2: u128 = 1u128 << 34; // 17_179_869_184
const COND_ENTRY_LIMIT: u64 = 1u64 << 45;
const GRAM_DEN_BITS: usize = 46;
const INTERVAL_BITS: usize = 140;

fn format_rational(r: &BigRational) -> String {
    if r.denom().is_one() {
        r.numer().to_string()
    } else {
        format!("{}/{}", r.numer(), r.denom())
    }
}

// ---------------------------------------------------------------------------
// Public options and reports
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct T1CenterOptions {
    /// Subtract an extra `2^44` (`1/4`) from `H0_re[0, 0]` (negative control for Step 1).
    pub subtract_extra_diagonal_from_block0: bool,
    /// Add `1` to `H0_im[0, 0]` to break Hermiticity (negative control for Step 1).
    pub break_block0_hermiticity: bool,
    /// Add `2 * q` to `W_re[0, 0]` to violate `||W||_2 <= 2` (negative control for Step 2).
    pub perturb_w_entry: bool,
    /// Add `5 * q` to `R_re[0, 0]` to violate `||R||_2 <= 4` (negative control for Step 2).
    pub perturb_r_entry: bool,
    /// Increase `F_mean_agreement` by `D / 1000` (negative control for Step 3 `32 * total < 1/1000`).
    pub shift_target_f_up: bool,
    /// Add `q` to `A_low_re[0, 0]` (negative control for Step 3 `map_error < 1/32`).
    pub corrupt_a_low_entry: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ManifestReport {
    pub authority_effect: &'static str,
    pub archive_sha256: String,
    pub manifest_sha256: String,
    pub format_version: u64,
    pub verified_inputs: usize,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BlockPositivityEntry {
    pub block_index: usize,
    pub dimension: usize,
    pub positive_minors_at_512: usize,
    pub minors_sha256_at_512: String,
    pub matches_archived_minors_sha256: bool,
    pub positive_minors_at_1000: usize,
    pub min_pivot_index_at_1000: usize,
    pub min_pivot_rational_at_1000: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PositiveBlocksReport {
    pub authority_effect: &'static str,
    pub face_npz_sha256: String,
    pub blocks: Vec<BlockPositivityEntry>,
    pub all_blocks_gt_one_512th: bool,
    pub all_blocks_gt_one_thousandth: bool,
    pub all_minors_sha256_matched: bool,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ConditioningReport {
    pub authority_effect: &'static str,
    pub condition_npz_sha256: String,
    pub grid_denominator: i64,
    pub wwstar_abs_row_bound_num: String,
    pub rstarr_abs_row_bound_num: String,
    pub norm_w_le_two: bool,
    pub norm_r_le_four: bool,
    pub rounding_frob_sq_num: String,
    pub rounding_frob_upper: String,
    pub compressed_frob_sq_num: String,
    pub compressed_row_num: String,
    pub compressed_col_num: String,
    pub compressed_residual_upper: String,
    pub w_a_low_r_minus_i_upper: String,
    pub sigma916_a_low_lower: String,
    pub final_bound_lt_half: bool,
    pub sigma916_gt_one_sixteenth: bool,
    pub matches_center_integer_json: bool,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BridgeBlockLog {
    pub block_index: usize,
    pub ambient_dim: usize,
    pub free_dim: usize,
    pub rerr_lt_half: bool,
    pub snerr_lt_quarter: bool,
    pub pd_lt_quarter: bool,
    pub max_quant_residual_num: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BridgeReport {
    pub authority_effect: &'static str,
    pub face_data_70_sha256: String,
    pub regenerated_enclosures_matched_reference: bool,
    pub measurement_vectors_checked: usize,
    pub orbit_rays_checked: usize,
    /// Unnormalized orbit vectors satisfying the exact norm and all six gradient equations.
    pub stationary_rays_checked: usize,
    pub clock_classes_checked: usize,
    pub f_exact: String,
    pub f_mean_agreement_70: String,
    pub blocks: Vec<BridgeBlockLog>,
    pub total_reduced_parameters: usize,
    pub max_aggregation_multiplicity: usize,
    pub agg_bound: usize,
    pub h_cap: usize,
    pub map_error_upper: String,
    pub map_error_lt_one_32nd: bool,
    pub target_residual_upper: String,
    pub reduced_gram_correction_upper: String,
    pub correction_lt_one_thousandth: bool,
    pub positive_margin_after_correction_lower: String,
    pub margin_gt_61_over_64000: bool,
    pub accepted: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct T1CenterGramReport {
    pub authority_effect: &'static str,
    pub manifest: ManifestReport,
    pub positive_blocks: PositiveBlocksReport,
    pub conditioning: ConditioningReport,
    pub center_locus: CenterReport,
    pub bridge: BridgeReport,
    pub accepted: bool,
}

// ---------------------------------------------------------------------------
// Step 0: Manifest verification
// ---------------------------------------------------------------------------

pub(crate) fn verify_t1_manifest(
    zip_bytes: &[u8],
    archive: &ZipBytesArchive<'_>,
) -> Result<ManifestReport, String> {
    let archive_sha256 = sha256_hex(zip_bytes);
    let manifest_bytes = archive.read_member("MANIFEST.json")?;
    let manifest_sha256 = sha256_hex(&manifest_bytes);
    if manifest_sha256 != MANIFEST_SHA256 {
        return Err(format!(
            "MANIFEST.json SHA-256 mismatch: got {manifest_sha256}, expected {MANIFEST_SHA256}"
        ));
    }
    let doc = parse_json(&manifest_bytes)?;
    let format_version = doc.get("format")?.as_u64()?;
    if format_version != 1 {
        return Err(format!(
            "unexpected MANIFEST.json format {format_version} (expected 1)"
        ));
    }
    let files = doc.get("files")?.as_object()?;
    if files.len() != 18 {
        return Err(format!("MANIFEST.json files count {} != 18", files.len()));
    }
    for (name, entry) in files {
        let expected_bytes = entry.get("bytes")?.as_usize()?;
        let expected_sha = entry.get("sha256")?.as_str()?;
        let payload = archive.read_member(name)?;
        if payload.len() != expected_bytes {
            return Err(format!(
                "manifest byte size mismatch for {name}: got {}, expected {expected_bytes}",
                payload.len()
            ));
        }
        let actual_sha = sha256_hex(&payload);
        if actual_sha != expected_sha {
            return Err(format!(
                "manifest SHA-256 mismatch for {name}: got {actual_sha}, expected {expected_sha}"
            ));
        }
    }
    let witness_sha = files
        .get("input/mub6_t1_exact_attainment.py")
        .and_then(|v| v.get("sha256").ok())
        .and_then(|v| v.as_str().ok())
        .ok_or_else(|| "missing pinned witness in MANIFEST.json".to_string())?;
    if witness_sha != WITNESS_PY_SHA256 {
        return Err(format!(
            "pinned witness SHA-256 mismatch: {witness_sha} != {WITNESS_PY_SHA256}"
        ));
    }
    Ok(ManifestReport {
        authority_effect: "None",
        archive_sha256,
        manifest_sha256,
        format_version,
        verified_inputs: files.len(),
        accepted: true,
    })
}

pub fn verify_t1_manifest_bytes(zip_bytes: &[u8]) -> Result<ManifestReport, String> {
    let archive = ZipBytesArchive::from_bytes(zip_bytes)?;
    verify_t1_manifest(zip_bytes, &archive)
}

// ---------------------------------------------------------------------------
// Step 1: Exact BigInt Hermitian Bareiss positivity on [30, 30, 30, 8, 6, 6]
// ---------------------------------------------------------------------------

fn hermitian_bareiss_minors(
    mut re: Vec<Vec<BigInt>>,
    mut im: Vec<Vec<BigInt>>,
) -> Result<Vec<BigInt>, String> {
    let n = re.len();
    if n == 0 || im.len() != n {
        return Err("empty or mismatched Hermitian block".to_string());
    }
    for i in 0..n {
        if re[i].len() != n || im[i].len() != n {
            return Err(format!("non-square Hermitian block row {i}"));
        }
        if !im[i][i].is_zero() {
            return Err(format!("nonzero diagonal imaginary part at ({i}, {i})"));
        }
        for j in (i + 1)..n {
            if re[i][j] != re[j][i] || im[i][j] != -&im[j][i] {
                return Err(format!("Hermiticity violated at ({i}, {j})"));
            }
        }
    }
    let mut old = BigInt::one();
    let mut minors = Vec::with_capacity(n);
    for k in 0..n {
        let diag = re[k][k].clone();
        if !im[k][k].is_zero() {
            return Err(format!("Hermitian Bareiss imaginary drift at pivot {k}"));
        }
        if !diag.is_positive() {
            return Err(format!(
                "Hermitian Bareiss leading minor {k} is not strictly positive: {diag}"
            ));
        }
        minors.push(diag.clone());
        for i in (k + 1)..n {
            let a = re[i][k].clone();
            let b = im[i][k].clone();
            for j in (k + 1)..=i {
                let c = re[j][k].clone();
                let d = im[j][k].clone();
                let u = &diag * &re[i][j] - (&a * &c + &b * &d);
                let v = &diag * &im[i][j] - (&b * &c - &a * &d);
                let e = &u / &old;
                let rem_u = &u % &old;
                let f = &v / &old;
                let rem_v = &v % &old;
                if !rem_u.is_zero() || !rem_v.is_zero() {
                    return Err(format!(
                        "Hermitian Bareiss exact division failed at step ({k}, {i}, {j})"
                    ));
                }
                if i == j && !f.is_zero() {
                    return Err(format!(
                        "Hermitian Bareiss diagonal became non-real at ({k}, {i})"
                    ));
                }
                re[i][j] = e.clone();
                re[j][i] = e;
                im[i][j] = f.clone();
                im[j][i] = -f;
            }
        }
        old = diag;
    }
    Ok(minors)
}

fn load_npz_matrix(
    npz: &ZipBytesArchive<'_>,
    name: &str,
    expected_rows: usize,
    expected_cols: usize,
) -> Result<Vec<i64>, String> {
    let bytes = npz.read_member(&format!("{name}.npy"))?;
    let (rows, cols, data) = parse_npy_i64_2d(&bytes)?;
    if rows != expected_rows || cols != expected_cols {
        return Err(format!(
            "{name}.npy shape mismatch: got ({rows}, {cols}), expected ({expected_rows}, {expected_cols})"
        ));
    }
    Ok(data)
}

pub fn verify_positive_blocks(
    face_npz_bytes: &[u8],
    options: T1CenterOptions,
) -> Result<PositiveBlocksReport, String> {
    let face_npz_sha256 = sha256_hex(face_npz_bytes);
    let npz = ZipBytesArchive::from_bytes(face_npz_bytes)?;
    let shift_512 = BigInt::one() << (GRAM_DEN_BITS - 9); // 2^37
    let gram_den = BigInt::one() << GRAM_DEN_BITS; // 2^46
    let thousand = BigInt::from(1000i64);
    let scaled_den_1000 = &thousand * &gram_den;

    let mut blocks = Vec::with_capacity(6);
    let mut all_minors_sha256_matched = true;

    for (block_idx, &dim) in BLOCK_SIZES.iter().enumerate() {
        let mut h_re_flat = load_npz_matrix(&npz, &format!("H{block_idx}_re"), dim, dim)?;
        let mut h_im_flat = load_npz_matrix(&npz, &format!("H{block_idx}_im"), dim, dim)?;

        if block_idx == 0 && options.subtract_extra_diagonal_from_block0 {
            h_re_flat[0] = h_re_flat[0].saturating_sub(1i64 << 44);
        }
        if block_idx == 0 && options.break_block0_hermiticity {
            h_im_flat[0] = h_im_flat[0].saturating_add(1);
        }

        // Shift 1: H_b - (1/512) I_n (scaled by 2^46).
        let mut re_512 = vec![vec![BigInt::zero(); dim]; dim];
        let mut im_512 = vec![vec![BigInt::zero(); dim]; dim];
        for i in 0..dim {
            for j in 0..dim {
                let mut rv = BigInt::from(h_re_flat[i * dim + j]);
                if i == j {
                    rv -= &shift_512;
                }
                re_512[i][j] = rv;
                im_512[i][j] = BigInt::from(h_im_flat[i * dim + j]);
            }
        }
        let minors_512 = hermitian_bareiss_minors(re_512, im_512)?;
        let joined = minors_512
            .iter()
            .map(BigInt::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let minors_sha = sha256_hex(joined.as_bytes());
        let matches_sha = minors_sha == EXPECTED_MINORS_SHA256_SHIFT9[block_idx];
        if !matches_sha {
            all_minors_sha256_matched = false;
        }

        // Shift 2: 1000 * H_b - 2^46 * I_n (i.e. H_b - (1/1000) I_n scaled by 1000 * 2^46).
        let mut re_1000 = vec![vec![BigInt::zero(); dim]; dim];
        let mut im_1000 = vec![vec![BigInt::zero(); dim]; dim];
        for i in 0..dim {
            for j in 0..dim {
                let mut rv = &thousand * BigInt::from(h_re_flat[i * dim + j]);
                if i == j {
                    rv -= &gram_den;
                }
                re_1000[i][j] = rv;
                im_1000[i][j] = &thousand * BigInt::from(h_im_flat[i * dim + j]);
            }
        }
        let minors_1000 = hermitian_bareiss_minors(re_1000, im_1000)?;
        let mut prev = BigInt::one();
        let mut min_pivot: Option<(usize, BigRational)> = None;
        for (k, minor) in minors_1000.iter().enumerate() {
            let pivot = BigRational::new(minor.clone(), &prev * &scaled_den_1000);
            let is_smaller = match &min_pivot {
                None => true,
                Some((_, best)) => pivot < *best,
            };
            if is_smaller {
                min_pivot = Some((k + 1, pivot));
            }
            prev = minor.clone();
        }
        let (min_pivot_index, min_pivot_val) = min_pivot.expect("non-empty block");

        blocks.push(BlockPositivityEntry {
            block_index: block_idx,
            dimension: dim,
            positive_minors_at_512: minors_512.len(),
            minors_sha256_at_512: minors_sha,
            matches_archived_minors_sha256: matches_sha,
            positive_minors_at_1000: minors_1000.len(),
            min_pivot_index_at_1000: min_pivot_index,
            min_pivot_rational_at_1000: format_rational(&min_pivot_val),
        });
    }

    let accepted = all_minors_sha256_matched && blocks.len() == 6;
    Ok(PositiveBlocksReport {
        authority_effect: "None",
        face_npz_sha256,
        blocks,
        all_blocks_gt_one_512th: true,
        all_blocks_gt_one_thousandth: true,
        all_minors_sha256_matched,
        accepted,
    })
}

// ---------------------------------------------------------------------------
// Step 2: Integer-only parallel conditioning verifier (zero floats!)
// ---------------------------------------------------------------------------

fn max_abs_i64(data: &[i64]) -> u64 {
    data.iter().map(|&x| x.unsigned_abs()).max().unwrap_or(0)
}

fn check_entry_bound(data: &[i64], name: &str) -> Result<(), String> {
    let m = max_abs_i64(data);
    if m >= COND_ENTRY_LIMIT {
        return Err(format!(
            "conditioning matrix {name} entry magnitude {m} >= 2^45"
        ));
    }
    Ok(())
}

fn transpose_i64(data: &[i64], rows: usize, cols: usize) -> Vec<i64> {
    let mut out = vec![0i64; rows * cols];
    for r in 0..rows {
        let row = &data[r * cols..(r + 1) * cols];
        for c in 0..cols {
            out[c * rows + r] = row[c];
        }
    }
    out
}

fn adjoint_i64(re: &[i64], im: &[i64], rows: usize, cols: usize) -> (Vec<i64>, Vec<i64>) {
    let re_t = transpose_i64(re, rows, cols);
    let mut im_t = transpose_i64(im, rows, cols);
    for x in &mut im_t {
        *x = -*x;
    }
    (re_t, im_t)
}

/// Exact integer real matrix product `A (m x n) * B (n x p)` with strict `u128` overflow
/// pre-guard (`max(|A|) * max(|B|) * n < 2^62`), parallelized across CPU cores via
/// `std::thread::scope`. Zero floating-point operations.
fn exact_real_matmul_parallel(
    a: &[i64],
    b: &[i64],
    m: usize,
    n: usize,
    p: usize,
) -> Result<Vec<i64>, String> {
    let max_a = max_abs_i64(a);
    let max_b = max_abs_i64(b);
    let bound = (max_a as u128)
        .checked_mul(max_b as u128)
        .and_then(|v| v.checked_mul(n as u128))
        .ok_or_else(|| "dot-product overflow guard exceeded u128".to_string())?;
    if bound >= (1u128 << 62) {
        return Err(format!(
            "real dot-product overflow guard failed: {bound} >= 2^62"
        ));
    }
    let bt = transpose_i64(b, n, p);
    let mut out = vec![0i64; m * p];
    let num_threads = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(2)
        .min(m.max(1));

    // When all entries fit in i32 (true for W, A_low, R, and rounded(WA)), converting to i32
    // allows LLVM to emit single-cycle widened `i32 * i32 -> i64` SIMD instructions (`vpmuldq`)
    // while keeping 100% mathematically identical exact `i64` sums (guaranteed < 2^62 by pre-guard).
    if max_a <= i32::MAX as u64 && max_b <= i32::MAX as u64 {
        let a32: Vec<i32> = a.iter().map(|&x| x as i32).collect();
        let bt32: Vec<i32> = bt.iter().map(|&x| x as i32).collect();
        let chunk_rows = m.div_ceil(num_threads);
        std::thread::scope(|scope| {
            let mut rest = out.as_mut_slice();
            for t in 0..num_threads {
                let r_start = t * chunk_rows;
                if r_start >= m {
                    break;
                }
                let r_end = (r_start + chunk_rows).min(m);
                let count = (r_end - r_start) * p;
                let (slice, tail) = rest.split_at_mut(count);
                rest = tail;
                let a_ref = &a32;
                let bt_ref = &bt32;
                scope.spawn(move || {
                    for local_r in 0..(r_end - r_start) {
                        let row_idx = r_start + local_r;
                        let a_row = &a_ref[row_idx * n..(row_idx + 1) * n];
                        let out_row = &mut slice[local_r * p..(local_r + 1) * p];
                        let mut c = 0usize;
                        while c + 4 <= p {
                            let b0 = &bt_ref[c * n..(c + 1) * n];
                            let b1 = &bt_ref[(c + 1) * n..(c + 2) * n];
                            let b2 = &bt_ref[(c + 2) * n..(c + 3) * n];
                            let b3 = &bt_ref[(c + 3) * n..(c + 4) * n];
                            let mut s0 = 0i64;
                            let mut s1 = 0i64;
                            let mut s2 = 0i64;
                            let mut s3 = 0i64;
                            for k in 0..n {
                                let av = a_row[k] as i64;
                                s0 = s0.wrapping_add(av.wrapping_mul(b0[k] as i64));
                                s1 = s1.wrapping_add(av.wrapping_mul(b1[k] as i64));
                                s2 = s2.wrapping_add(av.wrapping_mul(b2[k] as i64));
                                s3 = s3.wrapping_add(av.wrapping_mul(b3[k] as i64));
                            }
                            out_row[c] = s0;
                            out_row[c + 1] = s1;
                            out_row[c + 2] = s2;
                            out_row[c + 3] = s3;
                            c += 4;
                        }
                        while c < p {
                            let b0 = &bt_ref[c * n..(c + 1) * n];
                            let mut s0 = 0i64;
                            for k in 0..n {
                                s0 = s0.wrapping_add((a_row[k] as i64).wrapping_mul(b0[k] as i64));
                            }
                            out_row[c] = s0;
                            c += 1;
                        }
                    }
                });
            }
        });
    } else {
        let chunk_rows = m.div_ceil(num_threads);
        std::thread::scope(|scope| {
            let mut rest = out.as_mut_slice();
            for t in 0..num_threads {
                let r_start = t * chunk_rows;
                if r_start >= m {
                    break;
                }
                let r_end = (r_start + chunk_rows).min(m);
                let count = (r_end - r_start) * p;
                let (slice, tail) = rest.split_at_mut(count);
                rest = tail;
                let bt_ref = &bt;
                scope.spawn(move || {
                    for local_r in 0..(r_end - r_start) {
                        let row_idx = r_start + local_r;
                        let a_row = &a[row_idx * n..(row_idx + 1) * n];
                        let out_row = &mut slice[local_r * p..(local_r + 1) * p];
                        for c in 0..p {
                            let b_col = &bt_ref[c * n..(c + 1) * n];
                            let mut acc = 0i64;
                            for k in 0..n {
                                acc = acc.wrapping_add(a_row[k].wrapping_mul(b_col[k]));
                            }
                            out_row[c] = acc;
                        }
                    }
                });
            }
        });
    }
    Ok(out)
}

fn exact_complex_matmul(
    ar: &[i64],
    ai: &[i64],
    br: &[i64],
    bi: &[i64],
    m: usize,
    n: usize,
    p: usize,
) -> Result<(Vec<i64>, Vec<i64>), String> {
    let rr = exact_real_matmul_parallel(ar, br, m, n, p)?;
    let ii = exact_real_matmul_parallel(ai, bi, m, n, p)?;
    let ri_p = exact_real_matmul_parallel(ar, bi, m, n, p)?;
    let ir_p = exact_real_matmul_parallel(ai, br, m, n, p)?;
    let mut re = Vec::with_capacity(m * p);
    let mut im = Vec::with_capacity(m * p);
    for idx in 0..(m * p) {
        re.push(
            rr[idx]
                .checked_sub(ii[idx])
                .ok_or_else(|| "complex matmul real subtraction overflow".to_string())?,
        );
        im.push(
            ri_p[idx]
                .checked_add(ir_p[idx])
                .ok_or_else(|| "complex matmul imag addition overflow".to_string())?,
        );
    }
    Ok((re, im))
}

fn row_and_col_abs_bounds(
    re: &[i64],
    im: &[i64],
    rows: usize,
    cols: usize,
) -> Result<(u128, u128), String> {
    let max_re = max_abs_i64(re) as u128;
    let max_im = max_abs_i64(im) as u128;
    let guard = (max_re + max_im) * (rows.max(cols) as u128);
    if guard >= (1u128 << 63) {
        return Err(format!(
            "row/col bound overflow guard failed: {guard} >= 2^63"
        ));
    }
    let mut max_row = 0u128;
    let mut col_sums = vec![0u128; cols];
    for r in 0..rows {
        let mut r_sum = 0u128;
        let base = r * cols;
        for c in 0..cols {
            let v = re[base + c].unsigned_abs() as u128 + im[base + c].unsigned_abs() as u128;
            r_sum += v;
            col_sums[c] += v;
        }
        if r_sum > max_row {
            max_row = r_sum;
        }
    }
    let max_col = col_sums.into_iter().max().unwrap_or(0);
    Ok((max_row, max_col))
}

fn sum_squares_u128(re: &[i64], im: &[i64]) -> Result<u128, String> {
    let mut acc = 0u128;
    for (&r, &i) in re.iter().zip(im.iter()) {
        let ra = r.unsigned_abs() as u128;
        let ia = i.unsigned_abs() as u128;
        acc = acc
            .checked_add(ra * ra)
            .and_then(|v| v.checked_add(ia * ia))
            .ok_or_else(|| "sum of squares overflowed u128".to_string())?;
    }
    Ok(acc)
}

fn check_hermitian_i64(re: &[i64], im: &[i64], n: usize, name: &str) -> Result<(), String> {
    for i in 0..n {
        if im[i * n + i] != 0 {
            return Err(format!("{name} diagonal imaginary part nonzero at {i}"));
        }
        for j in (i + 1)..n {
            if re[i * n + j] != re[j * n + i] || im[i * n + j] != -im[j * n + i] {
                return Err(format!("{name} is not Hermitian at ({i}, {j})"));
            }
        }
    }
    Ok(())
}

/// Core parameterized integer-only conditioning verifier for `(W, A_low, R)` at denominator `q = 2^17`.
pub(crate) fn verify_conditioning_matrices(
    w_re: &[i64],
    w_im: &[i64],
    a_re: &[i64],
    a_im: &[i64],
    r_re: &[i64],
    r_im: &[i64],
    rank_dim: usize,
    row_dim: usize,
    col_dim: usize,
    condition_npz_sha256: String,
    check_published_targets: bool,
) -> Result<ConditioningReport, String> {
    check_entry_bound(w_re, "W_re")?;
    check_entry_bound(w_im, "W_im")?;
    check_entry_bound(a_re, "A_low_re")?;
    check_entry_bound(a_im, "A_low_im")?;
    check_entry_bound(r_re, "R_re")?;
    check_entry_bound(r_im, "R_im")?;

    // 1. W W^* (rank_dim x rank_dim)
    let (ws_re, ws_im) = adjoint_i64(w_re, w_im, rank_dim, row_dim);
    let (ww_re, ww_im) =
        exact_complex_matmul(w_re, w_im, &ws_re, &ws_im, rank_dim, row_dim, rank_dim)?;
    check_hermitian_i64(&ww_re, &ww_im, rank_dim, "W W^*")?;
    let (ww_row, ww_col) = row_and_col_abs_bounds(&ww_re, &ww_im, rank_dim, rank_dim)?;
    if ww_row != ww_col {
        return Err(format!("W W^* row/col asymmetry: {ww_row} != {ww_col}"));
    }
    let norm_w_le_two = ww_row <= 4 * COND_Q2;
    if !norm_w_le_two {
        return Err(format!(
            "||W||_2 <= 2 bound failed: {ww_row} > {}",
            4 * COND_Q2
        ));
    }

    // 2. R^* R (rank_dim x rank_dim)
    let (rs_re, rs_im) = adjoint_i64(r_re, r_im, col_dim, rank_dim);
    let (rr_re, rr_im) =
        exact_complex_matmul(&rs_re, &rs_im, r_re, r_im, rank_dim, col_dim, rank_dim)?;
    check_hermitian_i64(&rr_re, &rr_im, rank_dim, "R^* R")?;
    let (rr_row, rr_col) = row_and_col_abs_bounds(&rr_re, &rr_im, rank_dim, rank_dim)?;
    if rr_row != rr_col {
        return Err(format!("R^* R row/col asymmetry: {rr_row} != {rr_col}"));
    }
    let norm_r_le_four = rr_row <= 16 * COND_Q2;
    if !norm_r_le_four {
        return Err(format!(
            "||R||_2 <= 4 bound failed: {rr_row} > {}",
            16 * COND_Q2
        ));
    }

    // 3. WA = W * A_low (rank_dim x col_dim), floor-rounded to denominator q.
    let (wa_re, wa_im) = exact_complex_matmul(w_re, w_im, a_re, a_im, rank_dim, row_dim, col_dim)?;
    if max_abs_i64(&wa_re) + (COND_Q as u64) >= (1u64 << 62)
        || max_abs_i64(&wa_im) + (COND_Q as u64) >= (1u64 << 62)
    {
        return Err("WA rounding headroom guard failed".to_string());
    }
    let half_q = COND_Q / 2;
    let mut rounded_re = Vec::with_capacity(wa_re.len());
    let mut rounded_im = Vec::with_capacity(wa_im.len());
    let mut rounding_re = Vec::with_capacity(wa_re.len());
    let mut rounding_im = Vec::with_capacity(wa_im.len());
    for (&vr, &vi) in wa_re.iter().zip(wa_im.iter()) {
        // CRITICAL: floor division `.div_euclid(COND_Q)` matches Python `(a + q // 2) // q`!
        let br = (vr + half_q).div_euclid(COND_Q);
        let bi = (vi + half_q).div_euclid(COND_Q);
        rounded_re.push(br);
        rounded_im.push(bi);
        rounding_re.push(vr - br * COND_Q);
        rounding_im.push(vi - bi * COND_Q);
    }
    let rounding_frob_sq = sum_squares_u128(&rounding_re, &rounding_im)?;
    let q2_big = BigInt::from(COND_Q2);
    let rounding_frob = BigRational::new(
        BigInt::from(ceil_sqrt_u128(rounding_frob_sq)),
        q2_big.clone(),
    );

    // 4. err = rounded * R - q^2 * I
    let (mut err_re, err_im) = exact_complex_matmul(
        &rounded_re,
        &rounded_im,
        r_re,
        r_im,
        rank_dim,
        col_dim,
        rank_dim,
    )?;
    if (max_abs_i64(&err_re) as u128) + COND_Q2 >= (1u128 << 63) {
        return Err("err diagonal subtraction headroom guard failed".to_string());
    }
    let q2_i64 = COND_Q2 as i64;
    for i in 0..rank_dim {
        err_re[i * rank_dim + i] -= q2_i64;
    }
    let (err_row, err_col) = row_and_col_abs_bounds(&err_re, &err_im, rank_dim, rank_dim)?;
    let err_frob_sq = sum_squares_u128(&err_re, &err_im)?;
    let row_col_prod = err_row
        .checked_mul(err_col)
        .ok_or_else(|| "err row * col overflowed u128".to_string())?;
    let min_sq = err_frob_sq.min(row_col_prod);
    let compressed_upper = BigRational::new(BigInt::from(ceil_sqrt_u128(min_sq)), q2_big);

    // 5. Triangle inequality & singular-value floor.
    let final_bound =
        &compressed_upper + BigRational::from_integer(BigInt::from(4)) * &rounding_frob;
    let half = rq(1, 2);
    let final_bound_lt_half = final_bound < half;
    let sigma916_lower =
        (BigRational::one() - &final_bound) / BigRational::from_integer(BigInt::from(8));
    let sigma916_gt_one_sixteenth = sigma916_lower > rq(1, 16);

    let rounding_str = format_rational(&rounding_frob);
    let compressed_str = format_rational(&compressed_upper);
    let final_str = format_rational(&final_bound);
    let sigma_str = format_rational(&sigma916_lower);

    let matches_center_integer_json = if check_published_targets {
        ww_row == EXPECTED_WWSTAR_ABS_ROW_NUM
            && rr_row == EXPECTED_RSTARR_ABS_ROW_NUM
            && rounding_frob_sq == EXPECTED_ROUNDING_FROB_SQ_NUM
            && rounding_str == EXPECTED_ROUNDING_FROB_UPPER
            && err_frob_sq == EXPECTED_COMPRESSED_FROB_SQ_NUM
            && err_row == EXPECTED_COMPRESSED_ROW_NUM
            && err_col == EXPECTED_COMPRESSED_COL_NUM
            && compressed_str == EXPECTED_COMPRESSED_UPPER
            && final_str == EXPECTED_FINAL_BOUND
            && sigma_str == EXPECTED_SIGMA916_LOWER
    } else {
        true
    };

    if !final_bound_lt_half || !sigma916_gt_one_sixteenth {
        return Err(format!(
            "conditioning threshold failed: ||W A_low R - I|| <= {final_str}, sigma >= {sigma_str}"
        ));
    }

    let accepted = norm_w_le_two
        && norm_r_le_four
        && final_bound_lt_half
        && sigma916_gt_one_sixteenth
        && matches_center_integer_json;

    Ok(ConditioningReport {
        authority_effect: "None",
        condition_npz_sha256,
        grid_denominator: COND_Q,
        wwstar_abs_row_bound_num: ww_row.to_string(),
        rstarr_abs_row_bound_num: rr_row.to_string(),
        norm_w_le_two,
        norm_r_le_four,
        rounding_frob_sq_num: rounding_frob_sq.to_string(),
        rounding_frob_upper: rounding_str,
        compressed_frob_sq_num: err_frob_sq.to_string(),
        compressed_row_num: err_row.to_string(),
        compressed_col_num: err_col.to_string(),
        compressed_residual_upper: compressed_str,
        w_a_low_r_minus_i_upper: final_str,
        sigma916_a_low_lower: sigma_str,
        final_bound_lt_half,
        sigma916_gt_one_sixteenth,
        matches_center_integer_json,
        accepted,
    })
}

pub fn verify_conditioning(
    cond_npz_bytes: &[u8],
    options: T1CenterOptions,
) -> Result<ConditioningReport, String> {
    let cond_sha = sha256_hex(cond_npz_bytes);
    if cond_sha != CONDITION_NPZ_SHA256 {
        return Err(format!(
            "face/condition.npz SHA-256 mismatch: got {cond_sha}, expected {CONDITION_NPZ_SHA256}"
        ));
    }
    let npz = ZipBytesArchive::from_bytes(cond_npz_bytes)?;
    let mut w_re = load_npz_matrix(&npz, "W_re", 916, 1048)?;
    let w_im = load_npz_matrix(&npz, "W_im", 916, 1048)?;
    let a_re = load_npz_matrix(&npz, "A_low_re", 1048, 2836)?;
    let a_im = load_npz_matrix(&npz, "A_low_im", 1048, 2836)?;
    let mut r_re = load_npz_matrix(&npz, "R_re", 2836, 916)?;
    let r_im = load_npz_matrix(&npz, "R_im", 2836, 916)?;

    if options.perturb_w_entry {
        w_re[0] += 2 * COND_Q;
    }
    if options.perturb_r_entry {
        r_re[0] += 5 * COND_Q;
    }

    verify_conditioning_matrices(
        &w_re,
        &w_im,
        &a_re,
        &a_im,
        &r_re,
        &r_im,
        916,
        1048,
        2836,
        cond_sha,
        !options.perturb_w_entry && !options.perturb_r_entry,
    )
}

// ---------------------------------------------------------------------------
// Step 3A: Exact 140-bit BigInt interval engine & 70-bit enclosure regeneration
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct DyadicInterval {
    lo: BigInt,
    hi: BigInt,
}

impl DyadicInterval {
    fn scale() -> BigInt {
        BigInt::one() << INTERVAL_BITS
    }

    fn new(lo: BigInt, hi: BigInt) -> Result<Self, String> {
        if lo > hi {
            return Err("invalid DyadicInterval: lo > hi".to_string());
        }
        Ok(Self { lo, hi })
    }

    fn of_rational(value: &Rational) -> Self {
        let s = Self::scale();
        let num = value.numer() * &s;
        let den = value.denom();
        Self {
            lo: div_floor_bigint(&num, den),
            hi: div_ceil_bigint(&num, den),
        }
    }

    fn of_int(n: i64) -> Self {
        let v = BigInt::from(n) << INTERVAL_BITS;
        Self {
            lo: v.clone(),
            hi: v,
        }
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

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    fn mul(&self, other: &Self) -> Self {
        let s = Self::scale();
        let p0 = &self.lo * &other.lo;
        let p1 = &self.lo * &other.hi;
        let p2 = &self.hi * &other.lo;
        let p3 = &self.hi * &other.hi;
        let min_p = p0.clone().min(p1.clone()).min(p2.clone()).min(p3.clone());
        let max_p = p0.max(p1).max(p2).max(p3);
        Self {
            lo: div_floor_bigint(&min_p, &s),
            hi: div_ceil_bigint(&max_p, &s),
        }
    }

    fn reciprocal(&self) -> Result<Self, String> {
        if !(&self.lo * &self.hi).is_positive() {
            return Err("DyadicInterval::reciprocal crosses zero".to_string());
        }
        let s2 = BigInt::one() << (2 * INTERVAL_BITS);
        Self::new(
            div_floor_bigint(&s2, &self.hi),
            div_ceil_bigint(&s2, &self.lo),
        )
    }

    fn div(&self, other: &Self) -> Result<Self, String> {
        Ok(self.mul(&other.reciprocal()?))
    }

    fn sqrt(&self) -> Result<Self, String> {
        if self.lo.is_negative() {
            return Err("DyadicInterval::sqrt on negative lower bound".to_string());
        }
        let lo_scaled = &self.lo << INTERVAL_BITS;
        let hi_scaled = &self.hi << INTERVAL_BITS;
        let lo_root = lo_scaled.sqrt();
        let hi_root = ceil_sqrt_bigint(&hi_scaled)?;
        Self::new(lo_root, hi_root)
    }

    fn center_70(&self) -> Result<BigInt, String> {
        let s = Self::scale();
        let t = BigInt::one() << 70usize;
        let two_s = &s << 1usize;
        let num = div_floor_bigint(&((&self.lo + &self.hi) * &t + &s), &two_s);
        let lhs = (&num - BigInt::one()) * &s;
        let mid_lo = &self.lo * &t;
        let mid_hi = &self.hi * &t;
        let rhs = (&num + BigInt::one()) * &s;
        if !(lhs <= mid_lo && mid_lo <= mid_hi && mid_hi <= rhs) {
            return Err("70-bit enclosure radius exceeded 1 unit".to_string());
        }
        Ok(num)
    }
}

fn c_mul_iv(
    a: &(DyadicInterval, DyadicInterval),
    b: &(DyadicInterval, DyadicInterval),
) -> (DyadicInterval, DyadicInterval) {
    (
        a.0.mul(&b.0).sub(&a.1.mul(&b.1)),
        a.0.mul(&b.1).add(&a.1.mul(&b.0)),
    )
}

fn surd_cyc24(a: i64, b: i64, c: i64, d: i64, den: i64) -> Cyc24 {
    let s2 = Cyc24::sqrt2();
    let s3 = Cyc24::sqrt3();
    let s6 = s2.mul(&s3);
    Cyc24::from_int(a)
        .add(&s2.mul_rat(&ri(b)))
        .add(&s3.mul_rat(&ri(c)))
        .add(&s6.mul_rat(&ri(d)))
        .mul_rat(&rq(1, den))
}

fn build_t1_bases() -> [[[Cyc24; 6]; 6]; 3] {
    let inv_s2 = Cyc24::inv_sqrt2();
    let inv_s3 = Cyc24::sqrt3().mul_rat(&rq(1, 3));
    let imag = Cyc24::i();

    let mut b0: [[Cyc24; 6]; 6] = std::array::from_fn(|_| std::array::from_fn(|_| Cyc24::zero()));
    for m in 0..6 {
        b0[m][m] = Cyc24::one();
    }

    let jx = [
        [inv_s2.clone(), inv_s2.clone()],
        [inv_s2.clone(), inv_s2.neg()],
    ];
    let f3: [[Cyc24; 3]; 3] = std::array::from_fn(|j| {
        std::array::from_fn(|m| Cyc24::zeta24((8 * ((j * m) % 3)) as i32).mul(&inv_s3))
    });
    let mut b1: [[Cyc24; 6]; 6] = std::array::from_fn(|_| std::array::from_fn(|_| Cyc24::zero()));
    let mut col = 0usize;
    for m2 in 0..2 {
        for m3 in 0..3 {
            for j2 in 0..2 {
                for j3 in 0..3 {
                    b1[col][3 * j2 + j3] = jx[j2][m2].mul(&f3[j3][m3]);
                }
            }
            col += 1;
        }
    }

    let y0 = [inv_s2.clone(), imag.mul(&inv_s2)];
    let y1 = [inv_s2.clone(), imag.mul(&inv_s2).neg()];
    let hy_exp: [[usize; 3]; 3] = [[0, 0, 0], [1, 2, 0], [1, 0, 2]];
    let hw_exp: [[usize; 3]; 3] = [[0, 0, 0], [2, 0, 1], [2, 1, 0]];
    let hy: [[Cyc24; 3]; 3] = std::array::from_fn(|j| {
        std::array::from_fn(|m| Cyc24::zeta24((8 * hy_exp[j][m]) as i32).mul(&inv_s3))
    });
    let hw: [[Cyc24; 3]; 3] = std::array::from_fn(|j| {
        std::array::from_fn(|m| Cyc24::zeta24((8 * hw_exp[j][m]) as i32).mul(&inv_s3))
    });
    let mut b2: [[Cyc24; 6]; 6] = std::array::from_fn(|_| std::array::from_fn(|_| Cyc24::zero()));
    for m in 0..3 {
        for j2 in 0..2 {
            for j3 in 0..3 {
                b2[m][3 * j2 + j3] = y0[j2].mul(&hy[j3][m]);
                b2[3 + m][3 * j2 + j3] = y1[j2].mul(&hw[j3][m]);
            }
        }
    }

    [b0, b1, b2]
}

/// For N = z*z and o = b*z, check sum |o|² o b = 3 F N z in the exact field.
/// Taking its inner product with z gives sum |o|⁴ = 3 F N². Together these
/// equations put the homogeneous (3,3) target in the value-and-first-jet kernel.
fn check_target_jet(
    z: &[L1; 6],
    bases: &[[[Cyc24; 6]; 6]; 3],
    delta: &Cyc24,
    norm_sq: &Cyc24,
    target: &Cyc24,
) -> Result<(), String> {
    let zero = || L1::base(Cyc24::zero());
    let measured_norm = z
        .iter()
        .fold(zero(), |sum, x| sum.add(&x.conj().mul(x, delta)));
    if measured_norm != L1::base(norm_sq.clone()) || norm_sq == &Cyc24::zero() {
        return Err("exact orbit norm differs from the normalization".into());
    }
    let mut gradient: [L1; 6] = std::array::from_fn(|_| zero());
    for column in bases.iter().flatten() {
        let overlap = z
            .iter()
            .zip(column)
            .fold(zero(), |sum, (x, b)| sum.add(&x.mul_cyc(&b.conj())));
        let weight = overlap.conj().mul(&overlap, delta).mul(&overlap, delta);
        for (entry, b) in gradient.iter_mut().zip(column) {
            *entry = entry.add(&weight.mul_cyc(b));
        }
    }
    let factor = target.mul(norm_sq).mul_rat(&ri(3));
    if gradient
        .iter()
        .zip(z)
        .any(|(g, x)| g != &x.mul_cyc(&factor))
    {
        return Err("target value or first derivative differs at the orbit ray".into());
    }
    Ok(())
}

struct RegeneratedFaceData {
    measurement_vectors: Vec<Vec<Vec<[BigInt; 2]>>>, // [3][6][6][2]
    rays: Vec<Vec<[BigInt; 2]>>,                     // [36][6][2]
    rep_indices: [usize; 12],
    f_mean_agreement: BigInt,
    sum_collision_3f: BigInt,
    minus_f: BigInt,
    zeta24: [BigInt; 2],
    delta: BigInt,
    positive_sqrt_delta: BigInt,
    norm_unnormalized: BigInt,
}

fn regenerate_face_data_70() -> Result<RegeneratedFaceData, String> {
    let s2 = DyadicInterval::of_int(2).sqrt()?;
    let s6 = DyadicInterval::of_int(6).sqrt()?;
    let four = DyadicInterval::of_int(4);
    let zeta = (s6.add(&s2).div(&four)?, s6.sub(&s2).div(&four)?);

    let mut powers = Vec::with_capacity(8);
    powers.push((DyadicInterval::of_int(1), DyadicInterval::of_int(0)));
    for _ in 0..7 {
        let next = c_mul_iv(powers.last().expect("non-empty"), &zeta);
        powers.push(next);
    }

    let embed_cyc = |c: &Cyc24| -> (DyadicInterval, DyadicInterval) {
        let mut re = DyadicInterval::of_int(0);
        let mut im = DyadicInterval::of_int(0);
        for (coeff, p) in c.a.iter().zip(powers.iter()) {
            if !coeff.is_zero() {
                let iv = DyadicInterval::of_rational(coeff);
                re = re.add(&iv.mul(&p.0));
                im = im.add(&iv.mul(&p.1));
            }
        }
        (re, im)
    };

    let delta_cyc = witness_delta();
    if delta_cyc != delta_cyc.conj() {
        return Err("DELTA is not real".to_string());
    }
    let delta_iv = embed_cyc(&delta_cyc).0;
    let rad = delta_iv.sqrt()?;

    let embed_ext = |x: &L1| -> (DyadicInterval, DyadicInterval) {
        let a = embed_cyc(&x.p);
        let b = embed_cyc(&x.q);
        (a.0.add(&b.0.mul(&rad)), a.1.add(&b.1.mul(&rad)))
    };

    // Use the identical characteristic-zero witness that supplies the modular jet minors.
    let z = witness_state(0);
    let lam00 = surd_cyc24(3_192, -633, -326, 87, 50_600);
    let f_cyc = surd_cyc24(861, 0, -38, 0, 4_554);
    let bases_cyc = build_t1_bases();
    let norm = embed_cyc(&lam00).0.sqrt()?;
    if !norm.lo.is_positive() {
        return Err("norm lower bound is not strictly positive".to_string());
    }

    let mut rays = Vec::with_capacity(36);
    for a in 0..3usize {
        for e in 0..2usize {
            for k in 0..2usize {
                for b in 0..3usize {
                    let mut out: [L1; 6] = std::array::from_fn(|_| L1::base(Cyc24::zero()));
                    for (i, u) in z.iter().enumerate() {
                        let s = i / 3;
                        let r = i % 3;
                        let exp =
                            (8 * b * r) as i32 + if e != 0 { 6 * (1 - 2 * s as i32) } else { 0 };
                        let phase = Cyc24::zeta24(exp);
                        let src = if k != 0 { u.conj() } else { u.clone() };
                        out[3 * (s ^ e) + (r + a) % 3] = src.mul_cyc(&phase);
                    }
                    check_target_jet(&out, &bases_cyc, &delta_cyc, &lam00, &f_cyc)?;
                    let mut vec_pairs = Vec::with_capacity(6);
                    for entry in &out {
                        let iv = embed_ext(entry);
                        let re_n = iv.0.div(&norm)?.center_70()?;
                        let im_n = iv.1.div(&norm)?.center_70()?;
                        let bar_iv = embed_ext(&entry.conj());
                        let bar_re = bar_iv.0.div(&norm)?.center_70()?;
                        let bar_im = bar_iv.1.div(&norm)?.center_70()?;
                        if (&bar_re - &re_n).abs() > BigInt::one()
                            || (&bar_im + &im_n).abs() > BigInt::one()
                        {
                            return Err("conjugate midpoint consistency check failed".to_string());
                        }
                        vec_pairs.push([re_n, im_n]);
                    }
                    rays.push(vec_pairs);
                }
            }
        }
    }

    let mut measurement_vectors = Vec::with_capacity(3);
    for basis in &bases_cyc {
        let mut cols = Vec::with_capacity(6);
        for vec6 in basis {
            let mut entries = Vec::with_capacity(6);
            for x in vec6 {
                let iv = embed_cyc(x);
                entries.push([iv.0.center_70()?, iv.1.center_70()?]);
            }
            cols.push(entries);
        }
        measurement_vectors.push(cols);
    }

    let f_mean_agreement = embed_cyc(&f_cyc).0.center_70()?;
    let sum_collision_3f = embed_cyc(&f_cyc.mul_rat(&ri(3))).0.center_70()?;
    let minus_f = embed_cyc(&f_cyc.neg()).0.center_70()?;
    let zeta_iv = embed_cyc(&Cyc24::zeta24(1));
    let zeta24 = [zeta_iv.0.center_70()?, zeta_iv.1.center_70()?];

    Ok(RegeneratedFaceData {
        measurement_vectors,
        rays,
        rep_indices: [0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33],
        f_mean_agreement,
        sum_collision_3f,
        minus_f,
        zeta24,
        delta: delta_iv.center_70()?,
        positive_sqrt_delta: rad.center_70()?,
        norm_unnormalized: norm.center_70()?,
    })
}

fn verify_face_data_70_parity(
    regen: &RegeneratedFaceData,
    doc: &JsonValue,
) -> Result<bool, String> {
    if doc
        .get("encoding")?
        .get("denominator_power_of_two")?
        .as_usize()?
        != 70
    {
        return Err("face-data-70.json denominator_power_of_two != 70".to_string());
    }
    if doc
        .get("encoding")?
        .get("component_radius_numerator")?
        .as_usize()?
        != 1
    {
        return Err("face-data-70.json component_radius_numerator != 1".to_string());
    }
    if doc.get("F_exact")?.as_str()? != "(861-38*sqrt(3))/4554" {
        return Err("face-data-70.json F_exact mismatch".to_string());
    }
    if doc.get("F_mean_agreement")?.as_bigint()? != regen.f_mean_agreement
        || doc.get("sum_collision_3F")?.as_bigint()? != regen.sum_collision_3f
        || doc.get("minus_F")?.as_bigint()? != regen.minus_f
        || doc.get("delta")?.as_bigint()? != regen.delta
        || doc.get("positive_sqrt_delta")?.as_bigint()? != regen.positive_sqrt_delta
        || doc.get("norm_of_unnormalized_plus_witness")?.as_bigint()? != regen.norm_unnormalized
    {
        return Ok(false);
    }
    let z_json = doc.get("zeta24")?.as_array()?;
    if z_json.len() != 2
        || z_json[0].as_bigint()? != regen.zeta24[0]
        || z_json[1].as_bigint()? != regen.zeta24[1]
    {
        return Ok(false);
    }
    let mv_json = doc.get("measurement_vectors")?.as_array()?;
    if mv_json.len() != 3 {
        return Ok(false);
    }
    for (b, basis_val) in mv_json.iter().enumerate() {
        let cols = basis_val.as_array()?;
        if cols.len() != 6 {
            return Ok(false);
        }
        for (c, col_val) in cols.iter().enumerate() {
            let entries = col_val.as_array()?;
            if entries.len() != 6 {
                return Ok(false);
            }
            for (r, pair_val) in entries.iter().enumerate() {
                let p = pair_val.as_array()?;
                if p.len() != 2
                    || p[0].as_bigint()? != regen.measurement_vectors[b][c][r][0]
                    || p[1].as_bigint()? != regen.measurement_vectors[b][c][r][1]
                {
                    return Ok(false);
                }
            }
        }
    }
    let rays_json = doc.get("rays")?.as_array()?;
    if rays_json.len() != 36 {
        return Ok(false);
    }
    for (idx, ray_obj) in rays_json.iter().enumerate() {
        let v_arr = ray_obj.get("v")?.as_array()?;
        if v_arr.len() != 6 {
            return Ok(false);
        }
        for (r, pair_val) in v_arr.iter().enumerate() {
            let p = pair_val.as_array()?;
            if p.len() != 2
                || p[0].as_bigint()? != regen.rays[idx][r][0]
                || p[1].as_bigint()? != regen.rays[idx][r][1]
            {
                return Ok(false);
            }
        }
    }
    let rep_json = doc.get("clock_class_representative_indices")?.as_array()?;
    if rep_json.len() != 12 {
        return Ok(false);
    }
    for (i, val) in rep_json.iter().enumerate() {
        if val.as_usize()? != regen.rep_indices[i] {
            return Ok(false);
        }
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// Step 3B: Zero-float BigInt/BigRational coefficient bridge
// ---------------------------------------------------------------------------

fn generate_mons(k: usize) -> Vec<Vec<usize>> {
    fn rec(start: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if k == 0 {
            out.push(cur.clone());
            return;
        }
        for v in start..6 {
            cur.push(v);
            rec(v, k - 1, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(k);
    rec(0, k, &mut cur, &mut out);
    out
}

fn pair_sum_sorted(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out.sort_unstable();
    out
}

fn factorial_usize(n: usize) -> usize {
    (1..=n).product()
}

fn multinomial(p: &[usize]) -> i64 {
    let mut counts = [0usize; 6];
    for &x in p {
        counts[x] += 1;
    }
    let mut den = 1usize;
    for &c in &counts {
        den *= factorial_usize(c);
    }
    (factorial_usize(p.len()) / den) as i64
}

fn cmul_big(a: (&BigInt, &BigInt), b: (&BigInt, &BigInt)) -> (BigInt, BigInt) {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

fn mono_big(v: &[[BigInt; 2]], t: &[usize]) -> (BigInt, BigInt) {
    let mut acc = (BigInt::one(), BigInt::zero());
    for &idx in t {
        acc = cmul_big((&acc.0, &acc.1), (&v[idx][0], &v[idx][1]));
    }
    acc
}

fn op_frob_big(
    re: &[Vec<BigInt>],
    im: &[Vec<BigInt>],
    den: &BigInt,
) -> Result<BigRational, String> {
    let mut sum_sq = BigInt::zero();
    for (r_row, i_row) in re.iter().zip(im.iter()) {
        for (rv, iv) in r_row.iter().zip(i_row.iter()) {
            sum_sq += rv * rv + iv * iv;
        }
    }
    Ok(BigRational::new(ceil_sqrt_bigint(&sum_sq)?, den.clone()))
}

fn op_frob_vec_big(re: &[BigInt], im: &[BigInt], den: &BigInt) -> Result<BigRational, String> {
    let mut sum_sq = BigInt::zero();
    for (rv, iv) in re.iter().zip(im.iter()) {
        sum_sq += rv * rv + iv * iv;
    }
    Ok(BigRational::new(ceil_sqrt_bigint(&sum_sq)?, den.clone()))
}

fn mm_big(
    ar: &[Vec<BigInt>],
    ai: &[Vec<BigInt>],
    br: &[Vec<BigInt>],
    bi: &[Vec<BigInt>],
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>) {
    let m = ar.len();
    let n = ar[0].len();
    let p = br[0].len();
    let mut or = vec![vec![BigInt::zero(); p]; m];
    let mut oi = vec![vec![BigInt::zero(); p]; m];
    for i in 0..m {
        for k in 0..n {
            let a_r = &ar[i][k];
            let a_i = &ai[i][k];
            if a_r.is_zero() && a_i.is_zero() {
                continue;
            }
            for j in 0..p {
                let b_r = &br[k][j];
                let b_i = &bi[k][j];
                if b_r.is_zero() && b_i.is_zero() {
                    continue;
                }
                or[i][j] += a_r * b_r - a_i * b_i;
                oi[i][j] += a_r * b_i + a_i * b_r;
            }
        }
    }
    (or, oi)
}

fn star_big(ar: &[Vec<BigInt>], ai: &[Vec<BigInt>]) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>) {
    let m = ar.len();
    let n = ar[0].len();
    let mut or = vec![vec![BigInt::zero(); m]; n];
    let mut oi = vec![vec![BigInt::zero(); m]; n];
    for i in 0..m {
        for j in 0..n {
            or[j][i] = ar[i][j].clone();
            oi[j][i] = -&ai[i][j];
        }
    }
    (or, oi)
}

fn sub_id_big(
    mut ar: Vec<Vec<BigInt>>,
    ai: Vec<Vec<BigInt>>,
    den: &BigInt,
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>) {
    for (i, row) in ar.iter_mut().enumerate() {
        row[i] -= den;
    }
    (ar, ai)
}

/// Invert a `12x12` Hermitian positive-definite matrix over `GaussianRat` (`Q(i)`) via
/// exact Gauss-Jordan elimination (zero floats).
fn invert_gaussian_12x12(mat: &[[GaussianRat; 12]; 12]) -> Result<[[GaussianRat; 12]; 12], String> {
    let mut aug: [[GaussianRat; 24]; 12] = std::array::from_fn(|r| {
        std::array::from_fn(|c| {
            if c < 12 {
                mat[r][c].clone()
            } else if c - 12 == r {
                GaussianRat::one()
            } else {
                GaussianRat::zero()
            }
        })
    });
    for col in 0..12 {
        let piv = (col..12)
            .find(|&r| !aug[r][col].is_zero())
            .ok_or_else(|| format!("normal matrix Zc Zc^* singular at column {col}"))?;
        if piv != col {
            aug.swap(col, piv);
        }
        let inv_piv = aug[col][col].inv();
        for c in col..24 {
            aug[col][c] = aug[col][c].mul(&inv_piv);
        }
        let piv_row = aug[col].clone();
        for r in 0..12 {
            if r == col || aug[r][col].is_zero() {
                continue;
            }
            let factor = aug[r][col].clone();
            for c in col..24 {
                let prod = factor.mul(&piv_row[c]);
                aug[r][c] = aug[r][c].sub(&prod);
            }
        }
    }
    Ok(std::array::from_fn(|r| {
        std::array::from_fn(|c| aug[r][12 + c].clone())
    }))
}

/// Compute a 100% zero-float right-inverse proposal `F_prop` (`n x 12`, denominator `h = 2^46`)
/// for `Z` (`12 x n`, denominator `h = 2^46`) by downshifting `Z` by 30 bits to 16-bit integers,
/// forming `G = Zc Zc^*`, inverting `G` exactly over `Q(i)`, and rounding `2^62 * Zc^* G^{-1}`.
fn zero_float_right_inverse_proposal(
    z_re: &[Vec<BigInt>],
    z_im: &[Vec<BigInt>],
) -> Result<(Vec<Vec<BigInt>>, Vec<Vec<BigInt>>), String> {
    let n = z_re[0].len();
    let shift_den = BigInt::one() << 30usize;
    let mut zc_re = vec![vec![0i64; n]; 12];
    let mut zc_im = vec![vec![0i64; n]; 12];
    for r in 0..12 {
        for c in 0..n {
            zc_re[r][c] = rounddiv_bigint(&z_re[r][c], &shift_den)
                .to_i64()
                .ok_or_else(|| "downshifted Zc_re out of i64 range".to_string())?;
            zc_im[r][c] = rounddiv_bigint(&z_im[r][c], &shift_den)
                .to_i64()
                .ok_or_else(|| "downshifted Zc_im out of i64 range".to_string())?;
        }
    }

    let mut gram: [[GaussianRat; 12]; 12] =
        std::array::from_fn(|_| std::array::from_fn(|_| GaussianRat::zero()));
    for r in 0..12 {
        for c in 0..12 {
            let mut acc_re = 0i128;
            let mut acc_im = 0i128;
            for i in 0..n {
                let ar = zc_re[r][i] as i128;
                let ai = zc_im[r][i] as i128;
                let br = zc_re[c][i] as i128;
                let bi = -zc_im[c][i] as i128; // conjugate of zc[c][i]
                acc_re += ar * br - ai * bi;
                acc_im += ar * bi + ai * br;
            }
            gram[r][c] = GaussianRat {
                re: Rational::from_integer(BigInt::from(acc_re)),
                im: Rational::from_integer(BigInt::from(acc_im)),
            };
        }
    }

    let gram_inv = invert_gaussian_12x12(&gram)?;
    let mut f_re = vec![vec![BigInt::zero(); 12]; n];
    let mut f_im = vec![vec![BigInt::zero(); 12]; n];
    for i in 0..n {
        for j in 0..12 {
            let mut acc = GaussianRat::zero();
            for r in 0..12 {
                // Zc^*[i, r] = conj(Zc[r, i])
                let z_star = GaussianRat::from_ints(zc_re[r][i], -zc_im[r][i]);
                acc = acc.add(&z_star.mul(&gram_inv[r][j]));
            }
            // Scale by h * den_c = 2^46 * 2^16 = 2^62 and round to nearest integer.
            f_re[i][j] = rounddiv_bigint(&(acc.re.numer() << 62usize), acc.re.denom());
            f_im[i][j] = rounddiv_bigint(&(acc.im.numer() << 62usize), acc.im.denom());
        }
    }
    Ok((f_re, f_im))
}

pub fn verify_enclosures_and_bridge(
    face_data_70_bytes: &[u8],
    face_npz_bytes: &[u8],
    cond_npz_bytes: &[u8],
    options: T1CenterOptions,
) -> Result<BridgeReport, String> {
    let face_70_sha = sha256_hex(face_data_70_bytes);
    let doc = parse_json(face_data_70_bytes)?;
    let regen = regenerate_face_data_70()?;
    let regenerated_matched = verify_face_data_70_parity(&regen, &doc)?;
    if !regenerated_matched {
        return Err("regenerated 70-bit enclosures did not match face-data-70.json".to_string());
    }

    let den_d = BigInt::one() << 70usize;
    let den_d3 = BigInt::one() << 210usize;
    let den_d4 = BigInt::one() << 280usize;
    let den_h = BigInt::one() << GRAM_DEN_BITS;
    let den_h2 = BigInt::one() << (2 * GRAM_DEN_BITS);
    let den_h3 = BigInt::one() << (3 * GRAM_DEN_BITS);
    let den_m = 1i64 << 23;
    let den_m_big = BigInt::from(den_m);
    let den_m2_big = BigInt::one() << 46usize;
    let h_over_m = 1i64 << 23;
    let m2_over_q = 1i64 << 29;
    let tden = BigInt::from(3u32) * &den_d4;

    let mons_2 = generate_mons(2);
    let mons_3 = generate_mons(3);
    let mut idx3: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    for (i, m) in mons_3.iter().enumerate() {
        idx3.insert(m.clone(), i);
    }
    let mut rows = Vec::with_capacity(1048);
    let mut lookup: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    for (k, p) in mons_3.iter().enumerate() {
        let sp: usize = p.iter().sum();
        for (l, v) in mons_3.iter().enumerate() {
            let sv: usize = v.iter().sum();
            if (sp as isize - sv as isize).rem_euclid(3) == 0 {
                lookup.insert((k, l), rows.len());
                rows.push((k, l));
            }
        }
    }
    if rows.len() != 1048 {
        return Err(format!(
            "expected 1048 clock-invariant rows, got {}",
            rows.len()
        ));
    }

    // Load A_low from condition.npz and face blocks from face-data.npz.
    let face_npz = ZipBytesArchive::from_bytes(face_npz_bytes)?;
    let cond_npz = ZipBytesArchive::from_bytes(cond_npz_bytes)?;
    let mut a_low_re = load_npz_matrix(&cond_npz, "A_low_re", 1048, 2836)?;
    let a_low_im = load_npz_matrix(&cond_npz, "A_low_im", 1048, 2836)?;
    if options.corrupt_a_low_entry {
        a_low_re[0] += COND_Q;
    }
    let a_bound = 4 * COND_Q;
    if a_low_re
        .iter()
        .chain(a_low_im.iter())
        .any(|&x| x <= -a_bound || x >= a_bound)
    {
        return Err("A_low entry out of (-4q, 4q) range".to_string());
    }

    // Build target polynomial T[0..1048] (denominator tden = 3 * D^4).
    let mut target_re = vec![BigInt::zero(); rows.len()];
    let mut target_im = vec![BigInt::zero(); rows.len()];
    let mult_2: Vec<i64> = mons_2.iter().map(|m| multinomial(m)).collect();
    let sum_2: Vec<usize> = mons_2.iter().map(|m| m.iter().sum()).collect();
    for basis in &regen.measurement_vectors {
        for v in basis {
            let mono_vals: Vec<(BigInt, BigInt)> = mons_2.iter().map(|m| mono_big(v, m)).collect();
            for (pi, p) in mons_2.iter().enumerate() {
                for (ui, u) in mons_2.iter().enumerate() {
                    if (sum_2[pi] as isize - sum_2[ui] as isize).rem_euclid(3) != 0 {
                        continue;
                    }
                    let neg_ui_im = -&mono_vals[ui].1;
                    let val = cmul_big(
                        (&mono_vals[pi].0, &mono_vals[pi].1),
                        (&mono_vals[ui].0, &neg_ui_im),
                    );
                    let coef = BigInt::from(mult_2[pi] * mult_2[ui]);
                    let term_re = &coef * &val.0;
                    let term_im = &coef * &val.1;
                    for j in 0..6 {
                        let pk = idx3[&pair_sum_sorted(p, &[j])];
                        let uk = idx3[&pair_sum_sorted(u, &[j])];
                        let kk = lookup[&(pk, uk)];
                        target_re[kk] += &term_re;
                        target_im[kk] += &term_im;
                    }
                }
            }
        }
    }

    let mut f_used = regen.f_mean_agreement.clone();
    if options.shift_target_f_up {
        f_used += &den_d / BigInt::from(1000u32);
    }
    let three_d3 = BigInt::from(3u32) * &den_d3;
    for (row_idx, &(k, l)) in rows.iter().enumerate() {
        if k == l {
            let m3 = BigInt::from(multinomial(&mons_3[k]));
            target_re[row_idx] -= &f_used * &three_d3 * m3;
        }
    }

    let target_error = BigRational::new(
        BigInt::from(20_000u64 * ceil_sqrt_u128(rows.len() as u128) as u64),
        den_d.clone(),
    );

    let reps: Vec<&Vec<[BigInt; 2]>> = regen
        .rep_indices
        .iter()
        .map(|&idx| &regen.rays[idx])
        .collect();

    let mut cand_re = vec![BigInt::zero(); rows.len()];
    let mut cand_im = vec![BigInt::zero(); rows.len()];
    let mut row_counts = vec![0usize; rows.len()];
    let mut a_error = BigRational::zero();
    let mut s_error = BigRational::zero();
    let mut h_norm2 = BigRational::zero();
    let mut quant_error = BigRational::zero();
    let mut col_offset = 0usize;
    let mut block_logs = Vec::with_capacity(6);

    let block_specs = [(2usize, 0usize), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)];
    for (block_idx, &(hh, charge)) in block_specs.iter().enumerate() {
        let mons_a = generate_mons(hh);
        let mons_b = generate_mons(3 - hh);
        let mut basis_pairs = Vec::new();
        for a in &mons_a {
            let sa: usize = a.iter().sum();
            for b in &mons_b {
                let sb: usize = b.iter().sum();
                if (sa as isize - sb as isize).rem_euclid(3) as usize == charge {
                    basis_pairs.push((a.clone(), b.clone()));
                }
            }
        }
        let n = basis_pairs.len();
        let k = n - 12;
        if k != BLOCK_SIZES[block_idx] {
            return Err(format!(
                "block {block_idx} dimension mismatch: got {k}, expected {}",
                BLOCK_SIZES[block_idx]
            ));
        }

        let s_re_raw = load_npz_matrix(&face_npz, &format!("S{block_idx}_re"), n, k)?;
        let s_im_raw = load_npz_matrix(&face_npz, &format!("S{block_idx}_im"), n, k)?;
        let h_re_raw = load_npz_matrix(&face_npz, &format!("H{block_idx}_re"), k, k)?;
        let h_im_raw = load_npz_matrix(&face_npz, &format!("H{block_idx}_im"), k, k)?;
        check_hermitian_i64(&h_re_raw, &h_im_raw, k, &format!("H{block_idx}"))?;

        let s_re: Vec<Vec<BigInt>> = (0..n)
            .map(|r| (0..k).map(|c| BigInt::from(s_re_raw[r * k + c])).collect())
            .collect();
        let s_im: Vec<Vec<BigInt>> = (0..n)
            .map(|r| (0..k).map(|c| BigInt::from(s_im_raw[r * k + c])).collect())
            .collect();
        let h_re: Vec<Vec<BigInt>> = (0..k)
            .map(|r| (0..k).map(|c| BigInt::from(h_re_raw[r * k + c])).collect())
            .collect();
        let h_im: Vec<Vec<BigInt>> = (0..k)
            .map(|r| (0..k).map(|c| BigInt::from(h_im_raw[r * k + c])).collect())
            .collect();

        // Build exact kernel matrix Z (12 x n, denominator h): Z[j, i] = conj(m_i(v_j)).
        let mut z_re = vec![vec![BigInt::zero(); n]; 12];
        let mut z_im = vec![vec![BigInt::zero(); n]; 12];
        for (j, rep_v) in reps.iter().enumerate() {
            for (i, (a, b)) in basis_pairs.iter().enumerate() {
                let ma = mono_big(rep_v, a);
                let mb = mono_big(rep_v, b);
                let neg_mb_im = -&mb.1;
                let prod = cmul_big((&ma.0, &ma.1), (&mb.0, &neg_mb_im));
                // conj(prod) = (prod.0, -prod.1)
                z_re[j][i] = rounddiv_bigint(&(&prod.0 * &den_h), &den_d3);
                z_im[j][i] = rounddiv_bigint(&((-&prod.1) * &den_h), &den_d3);
            }
        }

        // Verify 24/D + 1/h <= 2/h.
        let lhs_zd = BigRational::new(BigInt::from(24u32), den_d.clone())
            + BigRational::new(BigInt::one(), den_h.clone());
        let rhs_zd = BigRational::new(BigInt::from(2u32), den_h.clone());
        if lhs_zd > rhs_zd {
            return Err("kernel rounding bound 24/D + 1/h <= 2/h failed".to_string());
        }
        let zd = BigRational::new(
            BigInt::from(2 * ceil_sqrt_u128((12 * n) as u128)),
            den_h.clone(),
        );

        let (f_re, f_im) = zero_float_right_inverse_proposal(&z_re, &z_im)?;
        let fn_bound = op_frob_big(&f_re, &f_im, &den_h)?;
        let (zf_re, zf_im) = mm_big(&z_re, &z_im, &f_re, &f_im);
        let (zf_err_re, zf_err_im) = sub_id_big(zf_re, zf_im, &den_h2);
        let rerr = op_frob_big(&zf_err_re, &zf_err_im, &den_h2)? + &zd * &fn_bound;
        let rerr_lt_half = rerr < rq(1, 2);
        if !rerr_lt_half {
            return Err(format!("block {block_idx} right-inverse error rerr >= 1/2"));
        }

        let (s_star_re, s_star_im) = star_big(&s_re, &s_im);
        let (ss_re, ss_im) = mm_big(&s_star_re, &s_star_im, &s_re, &s_im);
        let (ss_err_re, ss_err_im) = sub_id_big(ss_re, ss_im, &den_h2);
        let snerr = op_frob_big(&ss_err_re, &ss_err_im, &den_h2)?;
        let snerr_lt_quarter = snerr < rq(1, 4);
        if !snerr_lt_quarter {
            return Err(format!("block {block_idx} S^* S - I error snerr >= 1/4"));
        }

        let (zs_re, zs_im) = mm_big(&z_re, &z_im, &s_re, &s_im);
        let zson = op_frob_big(&zs_re, &zs_im, &den_h2)?
            + BigRational::from_integer(BigInt::from(2)) * &zd;
        let pd = (&fn_bound * &zson) / (BigRational::one() - &rerr);
        let pd_lt_quarter = pd < rq(1, 4);
        if !pd_lt_quarter {
            return Err(format!("block {block_idx} kernel correction pd >= 1/4"));
        }

        let four = BigRational::from_integer(BigInt::from(4));
        let s_err_block = (&four + &pd) * &pd;
        if s_err_block > s_error {
            s_error = s_err_block;
        }
        let h_frob = op_frob_big(&h_re, &h_im, &den_h)?;
        h_norm2 += &h_frob * &h_frob;

        // full = (S * H) * S^* (n x n, denominator h^3).
        let (sh_re, sh_im) = mm_big(&s_re, &s_im, &h_re, &h_im);
        let (full_re, full_im) = mm_big(&sh_re, &sh_im, &s_star_re, &s_star_im);

        // Coarse integer basis Sco = rounddiv(S, h / m) (floor division!).
        let half_step = h_over_m / 2;
        let s_co_re: Vec<i64> = s_re_raw
            .iter()
            .map(|&x| {
                x.checked_add(half_step)
                    .map(|v| v.div_euclid(h_over_m))
                    .ok_or_else(|| "coarse basis rounding overflow".to_string())
            })
            .collect::<Result<Vec<i64>, String>>()?;
        let s_co_im: Vec<i64> = s_im_raw
            .iter()
            .map(|&x| {
                x.checked_add(half_step)
                    .map(|v| v.div_euclid(h_over_m))
                    .ok_or_else(|| "coarse basis rounding overflow".to_string())
            })
            .collect::<Result<Vec<i64>, String>>()?;
        let scd = BigRational::new(
            BigInt::from(ceil_sqrt_u128((n * k) as u128)),
            den_m_big.clone(),
        );
        let scd_plus_pd = &scd + &pd;
        let a_err_block = (&four + &scd_plus_pd) * &scd_plus_pd;
        if a_err_block > a_error {
            a_error = a_err_block;
        }

        // Row mapping table & overflow guard.
        let mut maps = vec![0usize; n * n];
        let mut times = vec![0usize; rows.len()];
        for i in 0..n {
            let (ref a, ref b) = basis_pairs[i];
            for j in 0..n {
                let (ref cc, ref dd) = basis_pairs[j];
                let pk = idx3[&pair_sum_sorted(a, dd)];
                let uk = idx3[&pair_sum_sorted(b, cc)];
                let row = lookup[&(pk, uk)];
                maps[i * n + j] = row;
                times[row] += 1;
            }
        }
        let max_times = times.iter().copied().max().unwrap_or(0) as u128;
        let opmax_sco = max_abs_i64(&s_co_re).max(max_abs_i64(&s_co_im)) as u128;
        let guard = 2u128 * opmax_sco * opmax_sco * max_times
            + 4u128 * (COND_Q as u128) * (m2_over_q as u128);
        if guard >= (1u128 << 62) {
            return Err(format!(
                "block {block_idx} coarse accumulation overflow guard failed: {guard} >= 2^62"
            ));
        }
        for (r, &t) in times.iter().enumerate() {
            row_counts[r] += t;
        }

        let kk = k * k;
        let mut r0 = vec![0i64; rows.len() * kk];
        let mut r1 = vec![0i64; rows.len() * kk];
        for i in 0..n {
            let u_row = &s_co_re[i * k..(i + 1) * k];
            let v_row = &s_co_im[i * k..(i + 1) * k];
            for j in 0..n {
                let row = maps[i * n + j];
                cand_re[row] += &full_re[i][j];
                cand_im[row] += &full_im[i][j];
                let a_row = &s_co_re[j * k..(j + 1) * k];
                let b_row = &s_co_im[j * k..(j + 1) * k];
                let r0_slice = &mut r0[row * kk..(row + 1) * kk];
                let r1_slice = &mut r1[row * kk..(row + 1) * kk];
                for p in 0..k {
                    let up = u_row[p];
                    let vp = v_row[p];
                    let base = p * k;
                    for q_idx in 0..k {
                        r0_slice[base + q_idx] += up * a_row[q_idx] + vp * b_row[q_idx];
                        r1_slice[base + q_idx] += vp * a_row[q_idx] - up * b_row[q_idx];
                    }
                }
            }
        }

        let mut maxr = 0u64;
        for row in 0..rows.len() {
            let r_base = row * kk;
            let a_base = row * 2836 + col_offset;
            for c in 0..kk {
                let d0 = (r0[r_base + c] - a_low_re[a_base + c] * m2_over_q).unsigned_abs();
                let d1 = (r1[r_base + c] - a_low_im[a_base + c] * m2_over_q).unsigned_abs();
                if d0 > maxr {
                    maxr = d0;
                }
                if d1 > maxr {
                    maxr = d1;
                }
            }
        }
        let q_err_block = BigRational::new(BigInt::from(maxr), den_m2_big.clone());
        if q_err_block > quant_error {
            quant_error = q_err_block;
        }
        col_offset += kk;
        block_logs.push(BridgeBlockLog {
            block_index: block_idx,
            ambient_dim: n,
            free_dim: k,
            rerr_lt_half,
            snerr_lt_quarter,
            pd_lt_quarter,
            max_quant_residual_num: maxr.to_string(),
        });
    }

    if col_offset != 2836 {
        return Err(format!("total reduced parameters {col_offset} != 2836"));
    }

    let max_mult = row_counts.into_iter().max().unwrap_or(0);
    let agg = ceil_sqrt_u128(max_mult as u128) as usize;
    let map_error = BigRational::from_integer(BigInt::from(agg)) * &a_error
        + BigRational::from_integer(BigInt::from(ceil_sqrt_u128(
            (2 * rows.len() * col_offset) as u128,
        ))) * &quant_error;
    let map_error_lt_one_32nd = map_error < rq(1, 32);
    if !map_error_lt_one_32nd {
        return Err(format!(
            "coefficient map perturbation bound failed: map_error = {} >= 1/32",
            format_rational(&map_error)
        ));
    }

    let mut diff_re = Vec::with_capacity(rows.len());
    let mut diff_im = Vec::with_capacity(rows.len());
    for i in 0..rows.len() {
        diff_re.push(&target_re[i] * &den_h3 - &cand_re[i] * &tden);
        diff_im.push(&target_im[i] * &den_h3 - &cand_im[i] * &tden);
    }
    let rn = op_frob_vec_big(&diff_re, &diff_im, &(&den_h3 * &tden))?;
    let h_norm2_floor = div_floor_bigint(h_norm2.numer(), h_norm2.denom());
    let h_cap = (BigInt::one() + h_norm2_floor.sqrt())
        .to_usize()
        .ok_or_else(|| "Hcap exceeded usize".to_string())?;
    if BigRational::from_integer(BigInt::from(h_cap).pow(2)) < h_norm2 {
        return Err("Hcap^2 < Hnorm2".to_string());
    }

    let total = &rn
        + &target_error
        + BigRational::from_integer(BigInt::from(agg) * BigInt::from(h_cap)) * &s_error;
    let correction_upper = BigRational::from_integer(BigInt::from(32)) * &total;
    let correction_lt_one_thousandth = correction_upper < rq(1, 1000);
    if !correction_lt_one_thousandth {
        return Err(format!(
            "reduced Gram correction bound failed: 32 * total = {} >= 1/1000",
            format_rational(&correction_upper)
        ));
    }

    let margin_lower = rq(1, 512) - &correction_upper;
    let margin_gt_61_over_64000 = margin_lower > rq(61, 64_000);
    if !margin_gt_61_over_64000 {
        return Err("post-correction positivity margin did not exceed 61/64000".to_string());
    }

    let accepted = regenerated_matched
        && map_error_lt_one_32nd
        && correction_lt_one_thousandth
        && margin_gt_61_over_64000;

    Ok(BridgeReport {
        authority_effect: "None",
        face_data_70_sha256: face_70_sha,
        regenerated_enclosures_matched_reference: regenerated_matched,
        measurement_vectors_checked: 18,
        orbit_rays_checked: regen.rays.len(),
        stationary_rays_checked: regen.rays.len(),
        clock_classes_checked: regen.rep_indices.len(),
        f_exact: "(861-38*sqrt(3))/4554".to_string(),
        f_mean_agreement_70: regen.f_mean_agreement.to_string(),
        blocks: block_logs,
        total_reduced_parameters: col_offset,
        max_aggregation_multiplicity: max_mult,
        agg_bound: agg,
        h_cap,
        map_error_upper: format_rational(&map_error),
        map_error_lt_one_32nd,
        target_residual_upper: format_rational(&total),
        reduced_gram_correction_upper: format_rational(&correction_upper),
        correction_lt_one_thousandth,
        positive_margin_after_correction_lower: format_rational(&margin_lower),
        margin_gt_61_over_64000,
        accepted,
    })
}

/// Top-level end-to-end exact certifier for `T1-center-proof.zip` (Target B1).
pub fn certify_t1_center_gram(
    zip_path: &Path,
    options: T1CenterOptions,
) -> Result<T1CenterGramReport, String> {
    if !zip_path.exists() {
        return Err(format!(
            "T1-center-proof.zip not found at {}",
            zip_path.display()
        ));
    }
    let zip_bytes = std::fs::read(zip_path)
        .map_err(|err| format!("failed to read {}: {err}", zip_path.display()))?;
    let archive = ZipBytesArchive::from_bytes(&zip_bytes)?;
    let manifest = verify_t1_manifest(&zip_bytes, &archive)?;
    let face_npz_bytes = archive.read_member("face/face-data.npz")?;
    let cond_npz_bytes = archive.read_member("face/condition.npz")?;
    let face_70_bytes = archive.read_member("analytic/face-data-70.json")?;

    let center_locus = certify_center_locus(Default::default())?;
    if !center_locus.accepted {
        return Err("center witness, 132 independent jets, or cubic locus failed".into());
    }
    let positive_blocks = verify_positive_blocks(&face_npz_bytes, options)?;
    let conditioning = verify_conditioning(&cond_npz_bytes, options)?;
    let bridge =
        verify_enclosures_and_bridge(&face_70_bytes, &face_npz_bytes, &cond_npz_bytes, options)?;

    let accepted =
        manifest.accepted && positive_blocks.accepted && conditioning.accepted && bridge.accepted;

    Ok(T1CenterGramReport {
        authority_effect: "None",
        manifest,
        positive_blocks,
        center_locus,
        conditioning,
        bridge,
        accepted,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn t1_center_zip_path() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(3)
            .expect("repo root")
            .join("kits/one-equator-three-axes/proofs/T1-center-proof.zip")
    }

    #[test]
    fn full_t1_center_proof_zip_replay_passes_exact_target_b1() {
        let zip_path = t1_center_zip_path();
        let report = certify_t1_center_gram(&zip_path, T1CenterOptions::default())
            .expect("full Target B1 replay must succeed");
        assert_eq!(report.authority_effect, "None");
        assert!(report.accepted);

        // Manifest checks
        assert_eq!(report.manifest.archive_sha256, T1_CENTER_ZIP_SHA256);
        assert_eq!(report.manifest.manifest_sha256, MANIFEST_SHA256);
        assert_eq!(report.manifest.verified_inputs, 18);

        // Step 1: Positive dyadic blocks [30, 30, 30, 8, 6, 6]
        assert_eq!(report.positive_blocks.face_npz_sha256, FACE_DATA_NPZ_SHA256);
        assert!(report.positive_blocks.all_blocks_gt_one_512th);
        assert!(report.positive_blocks.all_blocks_gt_one_thousandth);
        assert!(report.positive_blocks.all_minors_sha256_matched);
        for (idx, block) in report.positive_blocks.blocks.iter().enumerate() {
            assert_eq!(block.dimension, BLOCK_SIZES[idx]);
            assert_eq!(
                block.minors_sha256_at_512,
                EXPECTED_MINORS_SHA256_SHIFT9[idx]
            );
        }

        // Step 2: Exact integer-only conditioning matching every center-integer.json number
        assert_eq!(
            report.conditioning.condition_npz_sha256,
            CONDITION_NPZ_SHA256
        );
        assert_eq!(
            report.conditioning.wwstar_abs_row_bound_num,
            EXPECTED_WWSTAR_ABS_ROW_NUM.to_string()
        );
        assert_eq!(
            report.conditioning.rstarr_abs_row_bound_num,
            EXPECTED_RSTARR_ABS_ROW_NUM.to_string()
        );
        assert_eq!(
            report.conditioning.rounding_frob_sq_num,
            EXPECTED_ROUNDING_FROB_SQ_NUM.to_string()
        );
        assert_eq!(
            report.conditioning.rounding_frob_upper,
            EXPECTED_ROUNDING_FROB_UPPER
        );
        assert_eq!(
            report.conditioning.compressed_frob_sq_num,
            EXPECTED_COMPRESSED_FROB_SQ_NUM.to_string()
        );
        assert_eq!(
            report.conditioning.compressed_row_num,
            EXPECTED_COMPRESSED_ROW_NUM.to_string()
        );
        assert_eq!(
            report.conditioning.compressed_col_num,
            EXPECTED_COMPRESSED_COL_NUM.to_string()
        );
        assert_eq!(
            report.conditioning.compressed_residual_upper,
            EXPECTED_COMPRESSED_UPPER
        );
        assert_eq!(
            report.conditioning.w_a_low_r_minus_i_upper,
            EXPECTED_FINAL_BOUND
        );
        assert_eq!(
            report.conditioning.sigma916_a_low_lower,
            EXPECTED_SIGMA916_LOWER
        );
        assert!(report.conditioning.matches_center_integer_json);

        // Step 3: Exact 70-bit enclosures & zero-float coefficient bridge
        assert_eq!(report.bridge.face_data_70_sha256, FACE_DATA_70_SHA256);
        assert!(report.bridge.regenerated_enclosures_matched_reference);
        assert_eq!(report.bridge.measurement_vectors_checked, 18);
        assert_eq!(report.bridge.orbit_rays_checked, 36);
        assert_eq!(report.bridge.stationary_rays_checked, 36);
        assert_eq!(report.center_locus.kernel_dimension, Some(916));
        assert_eq!(report.bridge.clock_classes_checked, 12);
        assert_eq!(report.bridge.f_mean_agreement_70, "206145210359009824065");
        assert_eq!(report.bridge.total_reduced_parameters, 2836);
        assert_eq!(report.bridge.max_aggregation_multiplicity, 10);
        assert_eq!(report.bridge.agg_bound, 4);
        assert_eq!(report.bridge.h_cap, 4);
        assert!(report.bridge.map_error_lt_one_32nd);
        assert!(report.bridge.correction_lt_one_thousandth);
        assert!(report.bridge.margin_gt_61_over_64000);
    }

    #[test]
    fn exact_jet_rejects_a_changed_floor() {
        let err = check_target_jet(
            &witness_state(0),
            &build_t1_bases(),
            &witness_delta(),
            &surd_cyc24(3_192, -633, -326, 87, 50_600),
            &Cyc24::zero(),
        )
        .unwrap_err();
        assert!(err.contains("first derivative"));
    }

    #[test]
    fn negative_controls_step1_and_step3_fail_closed() {
        let zip_bytes = std::fs::read(t1_center_zip_path()).expect("read zip");
        let archive = ZipBytesArchive::from_bytes(&zip_bytes).expect("open zip");
        let face_npz = archive.read_member("face/face-data.npz").unwrap();
        let cond_npz = archive.read_member("face/condition.npz").unwrap();
        let face_70 = archive.read_member("analytic/face-data-70.json").unwrap();

        // Step 1 negative control A: subtract extra diagonal from block 0 -> fails positivity!
        assert!(verify_positive_blocks(
            &face_npz,
            T1CenterOptions {
                subtract_extra_diagonal_from_block0: true,
                ..Default::default()
            }
        )
        .is_err());

        // Step 1 negative control B: break Hermiticity on block 0 -> fails!
        assert!(verify_positive_blocks(
            &face_npz,
            T1CenterOptions {
                break_block0_hermiticity: true,
                ..Default::default()
            }
        )
        .is_err());

        // Step 3 negative control A: shift F_mean_agreement up by 1/1000 -> breaks 32*total < 1/1000!
        assert!(verify_enclosures_and_bridge(
            &face_70,
            &face_npz,
            &cond_npz,
            T1CenterOptions {
                shift_target_f_up: true,
                ..Default::default()
            }
        )
        .is_err());

        // Step 2 real condition.npz negative control: perturb W_re[0,0] by +2*q -> breaks ||W||_2 <= 2 immediately!
        assert!(verify_conditioning(
            &cond_npz,
            T1CenterOptions {
                perturb_w_entry: true,
                ..Default::default()
            }
        )
        .is_err());

        // Step 3 negative control B: corrupt A_low entry -> breaks map_error < 1/32!
        assert!(verify_enclosures_and_bridge(
            &face_70,
            &face_npz,
            &cond_npz,
            T1CenterOptions {
                corrupt_a_low_entry: true,
                ..Default::default()
            }
        )
        .is_err());
    }

    #[test]
    fn negative_controls_step2_conditioning_and_corrupt_archive_fail_closed() {
        // Synthetic 2x2 conditioning check (fast, tests every single Step 2 failure branch!).
        // W = q * I_2, A = q * I_2, R = q * I_2 => W A R = I_2, err = 0 < 1/2, sigma >= 1/8 > 1/16.
        let id2 = vec![COND_Q, 0, 0, COND_Q];
        let z2 = vec![0i64; 4];
        let ok = verify_conditioning_matrices(
            &id2,
            &z2,
            &id2,
            &z2,
            &id2,
            &z2,
            2,
            2,
            2,
            "synthetic".to_string(),
            false,
        )
        .expect("identity conditioning passes");
        assert!(ok.accepted);
        assert_eq!(ok.w_a_low_r_minus_i_upper, "0");
        assert_eq!(ok.sigma916_a_low_lower, "1/8");

        // Perturb W above ||W||_2 <= 2 (3 * q on diagonal -> row bound = 9 q^2 > 4 q^2).
        let bad_w = vec![3 * COND_Q, 0, 0, COND_Q];
        assert!(verify_conditioning_matrices(
            &bad_w,
            &z2,
            &id2,
            &z2,
            &id2,
            &z2,
            2,
            2,
            2,
            "bad_w".to_string(),
            false
        )
        .is_err());

        // Perturb R above ||R||_2 <= 4 (5 * q on diagonal -> row bound = 25 q^2 > 16 q^2).
        let bad_r = vec![5 * COND_Q, 0, 0, COND_Q];
        assert!(verify_conditioning_matrices(
            &id2,
            &z2,
            &id2,
            &z2,
            &bad_r,
            &z2,
            2,
            2,
            2,
            "bad_r".to_string(),
            false
        )
        .is_err());

        // Perturb A_low so ||W A_low R - I|| = 1/2 (not strictly < 1/2).
        let half_a = vec![COND_Q / 2, 0, 0, COND_Q];
        assert!(verify_conditioning_matrices(
            &id2,
            &z2,
            &half_a,
            &z2,
            &id2,
            &z2,
            2,
            2,
            2,
            "half_err".to_string(),
            false
        )
        .is_err());

        // Corrupt ZIP & missing archive fail closed.
        assert!(certify_t1_center_gram(
            Path::new("/nonexistent/T1-center-proof.zip"),
            T1CenterOptions::default()
        )
        .is_err());
        assert!(ZipBytesArchive::from_bytes(b"not a zip archive").is_err());
    }
}
