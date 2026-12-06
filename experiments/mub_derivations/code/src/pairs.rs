//! Sovereign zero-float replay of Noah Erlwein's `kits/quaternionic-pairs.zip` and
//! `cross-checks/` (Feature F08).
//!
//! Independently verifies with zero floats, zero NumPy, and zero symmetry shortcuts:
//! 1. ZIP SHA-256, `SHA256.json` (20/20 members), and `cross-checks/` file digests.
//! 2. Exact screening of all `C(384, 2) = 73,536` unordered pairs -> `816` candidate edges
//!    and `0` triangles, plus parallel `20x20` Bareiss Krawczyk contraction confirming
//!    `max_image_radius < 1/10^10`.
//! 3. Parallel zero-float MGS2 QR + Sparse `K`-Gram Tikhonov Cholesky certification of
//!    ALL `816` candidate edges from scratch:
//!    - `624` quadratic exclusions (`528` rank-20 / `k = 8` / `m2 = 36` and
//!      `96` rank-19 / `k = 9` / `m2 = 45`), strictly `< 1`.
//!    - `192` cubic physical-trace exclusions (rank-17 / `k = 11` / `N3 = 286`),
//!      strictly `< 1/8` and matching the `192` conjugation-by-`i` pairs.
//! 4. Independent `10^24`-scale interval sign-flip cross-check on all `192` sign-flip pairs
//!    (`168` `six_equations_full_rank` + `24` `no_final_phase`, using exact zero-float
//!    Cauchy-Binet midpoint cofactor-norm sorting).
//! 5. Exact disjoint-partition coverage audit (`quadratic ∩ cubic = ∅`,
//!    `quadratic ∪ cubic = edges`, `sign_flip ⊆ quadratic`, `uncovered = 0`).
//!
//! AuthorityEffect: None.

use std::collections::BTreeSet;
use std::path::Path;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};
use serde::Serialize;

use crate::archive_io::{parse_json, sha256_hex, ZipBytesArchive};

use super::pluecker_kernel::{
    build_pluecker_q_raw_s, certify_cubic_with_l_s, certify_kernel_with_proposals_s,
    certify_quadratic_with_l_s, dh_bound_noah_s, dq_cubic_bound_noah_s, dq_quad_bound_s,
    dt_bound_noah_s, exact_measurements_s, form_unbiasedness_h_s, propose_cubic_l_s,
    propose_kernel_and_pinv_s, propose_left_inv_s, scale_q_raw_to_cubic_s, select_rows_zero_float,
    trace_covector_s, CMatrixS, S_SCALE,
};
use super::regular::{parse_expanded_centers, run_parallel_krawczyk_384, CENTERS_MEMBER_PATH};
use super::{
    axrows_box24, box24_det, ceil_rational_at, format_ratio, pow10_bigint, q24_conj, q24_mul,
    q24_sum, screen_upper_graph, Box24, AUTHORITY_EFFECT_NONE, CENTER_SCALE_I64,
};

pub const PAIRS_ZIP_SHA256: &str =
    "09073eb32fcbcdacbdfbf60386683729026805992253a377de265d76a8401ac1";
pub const PAIRS_SHA256_MANIFEST_SHA256: &str =
    "d6f9f1165769410756af8c1c1c69881011756ab3574d929a982b72bdd2b75a60";

pub const CROSS_CHECK_EXPECTED_SHA256: [(&str, &str); 6] = [
    (
        "QUATERNIONIC-TRACE.md",
        "9ce41be50078457cae4f6c395f4ffe79b2b485d219b8c36d2bf6de034fa7ac90",
    ),
    (
        "audit_pair_coverage.py",
        "0afe3986c26c730033b3ee694351bca8d8495a70b57ba8e8cefb0a7cc5e266fc",
    ),
    (
        "pair-coverage-audit.json",
        "6563c94705eda4757319594e84416947637a586d3a4295c87912ca9fc43a29bf",
    ),
    (
        "pluecker-selected-diagnostic.json",
        "4e860126743a8985a1ad0e77aa95c92db093a3b6001c4b3b123aa0bf5e5e20d0",
    ),
    (
        "trace-cubic-receipt.json",
        "1f34b0d4e5810ed5e211aaedb4ff07530afe268ebc482e915fbde6b2462ed616",
    ),
    (
        "verify_trace_cubic.py",
        "1ea182e13ca201718b9b0ed9744efa18665d2a615575df8ff9babfc0c37b750e",
    ),
];

const GRAPH_RECEIPT_PATH: &str =
    "2026-11-28/pap/work/general-triples-graph/expanded-graph-receipt.json";

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PairsObstructionReport {
    pub authority_effect: &'static str,
    pub archive_sha256: String,
    pub sha256_manifest_sha256: String,
    pub verified_members: usize,
    pub cross_check_files_verified: usize,
    pub certified_roots: usize,
    pub unordered_pairs_tested: usize,
    pub candidate_edges: usize,
    pub upper_graph_triangles: usize,
    pub quadratic_total: usize,
    pub quadratic_rank20_k8: usize,
    pub quadratic_rank19_k9: usize,
    pub cubic_rank17_k11: usize,
    pub sign_flip_total: usize,
    pub sign_flip_six_eq_full_rank: usize,
    pub sign_flip_no_final_phase: usize,
    pub sign_flip_unequal_axis_norms: usize,
    pub uncovered_candidate_edges: usize,
    pub max_conjugation_partner_diff_units: i64,
    pub max_image_radius_upper: String,
    pub minimum_separated_center_component: String,
    pub max_quadratic_left_residual: String,
    pub max_cubic_upper: String,
    pub strict_physical_cubic_lower: String,
    pub min_cubic_strict_margin: String,
    pub accepted: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SignFlipOutcome {
    SixEquationsFullRank,
    UnequalAxisNorms,
    NoFinalPhase,
}

#[derive(Clone, Debug)]
enum EdgeCertOutcome {
    Quadratic {
        pair: (usize, usize),
        rank_rows: usize,
        left_residual: i128,
    },
    Cubic {
        pair: (usize, usize),
        cube_upper_scaled: i128,
    },
}

/// Build the exact `4x12` Gaussian-integer measurement bra matrix `A` (scale `S = 10^14`)
/// directly from two 20-integer centers in `expanded-centers.json` (zero floats!).
pub(crate) fn build_pair_bra_s(c_i: &[i64; 20], c_j: &[i64; 20]) -> CMatrixS {
    let mut a_mat = CMatrixS::zeros(4, 12);
    let fill_ray = |mat: &mut CMatrixS, row_off: usize, ctr: &[i64; 20]| {
        // Coordinate 0: q_0 = (S, 0, 0, 0)
        mat.set(row_off, 0, S_SCALE, 0);
        mat.set(row_off + 1, 6, S_SCALE, 0);
        for m in 0..5 {
            let col = m + 1;
            let a = i128::from(ctr[4 * m]);
            let b = i128::from(ctr[4 * m + 1]);
            let c = i128::from(ctr[4 * m + 2]);
            let d = i128::from(ctr[4 * m + 3]);
            // Row 0: cols 0..6 = (a, -b), cols 6..12 = (c, d)
            mat.set(row_off, col, a, -b);
            mat.set(row_off, col + 6, c, d);
            // Row 1: cols 0..6 = (-c, d), cols 6..12 = (a, b)
            mat.set(row_off + 1, col, -c, d);
            mat.set(row_off + 1, col + 6, a, b);
        }
    };
    fill_ray(&mut a_mat, 0, c_i);
    fill_ray(&mut a_mat, 2, c_j);
    a_mat
}

/// Certify a single candidate edge `(i, j)` in 100% zero-float arithmetic.
fn certify_single_pair_edge(
    pair: (usize, usize),
    c_i: &[i64; 20],
    c_j: &[i64; 20],
    meas: &CMatrixS,
    delta: i128,
) -> Result<EdgeCertOutcome, String> {
    let a_mat = build_pair_bra_s(c_i, c_j);
    let (w_prop, pa_prop) = propose_kernel_and_pinv_s(&a_mat)?;
    let w_cert = certify_kernel_with_proposals_s(&a_mat, delta, w_prop, &pa_prop, true)?;
    let h_mat = form_unbiasedness_h_s(&w_cert.basis, meas)?;
    let dh = dh_bound_noah_s(w_cert.error, w_cert.norm_upper)?;
    let selected_rows = select_rows_zero_float(&h_mat)?;
    let rank_rows = selected_rows.len();
    let k = 28usize
        .checked_sub(rank_rows)
        .ok_or_else(|| format!("invalid rank_rows={rank_rows}"))?;
    let h_sel = h_mat.select_rows(&selected_rows)?;
    let (v_prop, ph_prop) = propose_kernel_and_pinv_s(&h_sel)?;
    let v_cert = certify_kernel_with_proposals_s(&h_sel, dh, v_prop, &ph_prop, k == 11)?;
    let q_raw = build_pluecker_q_raw_s(&v_cert.basis)?;

    match rank_rows {
        20 | 19 => {
            let dq = dq_quad_bound_s(v_cert.error, v_cert.norm_upper, q_raw.cols)?;
            let l_prop = propose_left_inv_s(&q_raw)?;
            let lhs = certify_quadratic_with_l_s(&q_raw, &l_prop, dq)?;
            Ok(EdgeCertOutcome::Quadratic {
                pair,
                rank_rows,
                left_residual: lhs,
            })
        }
        17 => {
            let t_cov = trace_covector_s(&w_cert.basis, &v_cert.basis)?;
            let dt = dt_bound_noah_s(
                w_cert.error,
                w_cert.norm_upper,
                v_cert.error,
                v_cert.norm_upper,
            )?;
            let q_cub = scale_q_raw_to_cubic_s(&q_raw, k)?;
            let dq_cub = dq_cubic_bound_noah_s(v_cert.error, v_cert.norm_upper, q_cub.cols)?;
            let l_prop = propose_cubic_l_s(&t_cov, &q_cub, k)?;
            let cub = certify_cubic_with_l_s(&t_cov, &q_cub, &l_prop, k, dt, dq_cub, 1, 8)?;
            Ok(EdgeCertOutcome::Cubic {
                pair,
                cube_upper_scaled: cub.cube_upper_scaled,
            })
        }
        other => Err(format!(
            "unexpected linear rank {other} on pair ({}, {})",
            pair.0, pair.1
        )),
    }
}

/// Strictly verify disjoint partition coverage matching `audit_pair_coverage.py`.
pub fn audit_coverage_sets(
    candidate_edges: &BTreeSet<(usize, usize)>,
    quadratic: &BTreeSet<(usize, usize)>,
    cubic: &BTreeSet<(usize, usize)>,
    sign_flip: &BTreeSet<(usize, usize)>,
) -> Result<(), String> {
    if !quadratic.is_disjoint(cubic) {
        return Err("CoverageOverlap: quadratic and cubic edge sets overlap".to_string());
    }
    let union: BTreeSet<(usize, usize)> = quadratic.union(cubic).copied().collect();
    if union != *candidate_edges {
        let missing = candidate_edges.difference(&union).count();
        let extra = union.difference(candidate_edges).count();
        return Err(format!(
            "CoverageMismatch: union != candidate_edges (missing={missing}, extra={extra})"
        ));
    }
    if !sign_flip.is_subset(quadratic) {
        return Err("CoverageMismatch: sign_flip is not a subset of quadratic".to_string());
    }
    if candidate_edges.len() != 816
        || quadratic.len() != 624
        || cubic.len() != 192
        || sign_flip.len() != 192
    {
        return Err(format!(
            "CoverageCountMismatch: edges={}, quad={}, cubic={}, sign_flip={}",
            candidate_edges.len(),
            quadratic.len(),
            cubic.len(),
            sign_flip.len()
        ));
    }
    Ok(())
}

/// Verify `kits/quaternionic-pairs.zip` and optional `cross-checks/` directory from disk.
pub fn verify_pairs_archive(
    zip_path: &Path,
    cross_checks_dir: Option<&Path>,
) -> Result<PairsObstructionReport, String> {
    let bytes = std::fs::read(zip_path)
        .map_err(|err| format!("failed to read {}: {err}", zip_path.display()))?;
    verify_pairs_bytes(&bytes, cross_checks_dir)
}

/// Verify `kits/quaternionic-pairs.zip` bytes and optional `cross-checks/` directory.
pub fn verify_pairs_bytes(
    zip_bytes: &[u8],
    cross_checks_dir: Option<&Path>,
) -> Result<PairsObstructionReport, String> {
    let archive_sha256 = sha256_hex(zip_bytes);
    if archive_sha256 != PAIRS_ZIP_SHA256 {
        return Err(format!(
            "quaternionic-pairs.zip SHA-256 mismatch: got {archive_sha256}"
        ));
    }
    let archive = ZipBytesArchive::from_bytes(zip_bytes)?;
    let manifest_bytes = archive.read_member("SHA256.json")?;
    let sha256_manifest_sha256 = sha256_hex(&manifest_bytes);
    if sha256_manifest_sha256 != PAIRS_SHA256_MANIFEST_SHA256 {
        return Err(format!(
            "pairs SHA256.json SHA-256 mismatch: got {sha256_manifest_sha256}"
        ));
    }
    let manifest = parse_json(&manifest_bytes)?;
    let sha_map = manifest.as_object()?;
    let mut verified_members = 0usize;
    for (member, expected_val) in sha_map {
        let expected = expected_val.as_str()?;
        let data = archive.read_member(member)?;
        let actual = sha256_hex(&data);
        if actual != expected {
            return Err(format!(
                "pairs SHA256.json mismatch for {member}: got {actual}, expected {expected}"
            ));
        }
        verified_members += 1;
    }
    if verified_members != 20 {
        return Err(format!(
            "expected 20 verified pairs ZIP members, got {verified_members}"
        ));
    }

    // Verify cross-checks/ directory digests if supplied.
    let mut cross_check_files_verified = 0usize;
    if let Some(dir) = cross_checks_dir {
        for &(fname, expected_sha) in &CROSS_CHECK_EXPECTED_SHA256 {
            let p = dir.join(fname);
            let data = std::fs::read(&p)
                .map_err(|err| format!("failed to read {}: {err}", p.display()))?;
            let actual = sha256_hex(&data);
            if actual != expected_sha {
                return Err(format!(
                    "cross-checks/{fname} SHA-256 mismatch: got {actual}, expected {expected_sha}"
                ));
            }
            cross_check_files_verified += 1;
        }
    }

    let centers_json = parse_json(&archive.read_member(CENTERS_MEMBER_PATH)?)?;
    let centers = parse_expanded_centers(&centers_json)?;
    if centers.len() != 384 {
        return Err(format!("expected 384 centers, got {}", centers.len()));
    }
    let graph_receipt = parse_json(&archive.read_member(GRAPH_RECEIPT_PATH)?)?;

    // 1. Exact 73,536 -> 816 upper-graph screen + 0 triangles.
    let radius = BigRational::new(BigInt::one(), pow10_bigint(9));
    let screen = screen_upper_graph(&centers, CENTER_SCALE_I64, &radius, 100_000_000)?;
    if screen.unordered_pairs_tested != 73_536
        || screen.candidate_edges.len() != 816
        || screen.triangles != 0
    {
        return Err("pairs upper graph screen counts mismatch".to_string());
    }

    // 2. Parallel 20x20 Bareiss Krawczyk contraction across all 384 boxes -> r_img < 10^-10.
    let (_max_k, max_img_rad) = run_parallel_krawczyk_384(&centers, &radius)?;
    let max_img_up = ceil_rational_at(&max_img_rad, &pow10_bigint(18));
    let ten_neg10 = BigRational::new(BigInt::one(), pow10_bigint(10));
    if max_img_up >= ten_neg10 {
        return Err(format!(
            "max_image_radius {} >= 10^-10",
            format_ratio(&max_img_up)
        ));
    }
    let arch_max_r = graph_receipt
        .get("maximum_image_radius_rounded_up")?
        .as_str()?;
    if format_ratio(&max_img_up) != arch_max_r {
        return Err(format!(
            "pairs max_image_radius {} != archived {arch_max_r}",
            format_ratio(&max_img_up)
        ));
    }

    // 3. Parallel zero-float certification of ALL 816 candidate edges from scratch!
    let meas = exact_measurements_s();
    let delta: i128 = S_SCALE / 1_000_000_000; // 100_000
    let n_threads = std::thread::available_parallelism()
        .map(|v| v.get().clamp(1, 4))
        .unwrap_or(2);
    let chunk_size = screen.candidate_edges.len().div_ceil(n_threads);

    let edge_results: Vec<EdgeCertOutcome> = std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in screen.candidate_edges.chunks(chunk_size) {
            let centers_ref = &centers;
            let meas_ref = &meas;
            handles.push(
                scope.spawn(move || -> Result<Vec<EdgeCertOutcome>, String> {
                    let mut local = Vec::with_capacity(chunk.len());
                    for &(i, j) in chunk {
                        local.push(certify_single_pair_edge(
                            (i, j),
                            &centers_ref[i],
                            &centers_ref[j],
                            meas_ref,
                            delta,
                        )?);
                    }
                    Ok(local)
                }),
            );
        }
        let mut all = Vec::with_capacity(screen.candidate_edges.len());
        for h in handles {
            let part = h
                .join()
                .map_err(|_| "worker thread panicked in pairs edge certification".to_string())??;
            all.extend(part);
        }
        Ok::<Vec<EdgeCertOutcome>, String>(all)
    })?;

    let mut quad_set = BTreeSet::new();
    let mut cubic_set = BTreeSet::new();
    let mut quad_r20 = 0usize;
    let mut quad_r19 = 0usize;
    let mut max_quad_lhs: i128 = 0;
    let mut max_cubic_upper: i128 = 0;

    for outcome in edge_results {
        match outcome {
            EdgeCertOutcome::Quadratic {
                pair,
                rank_rows,
                left_residual,
            } => {
                quad_set.insert(pair);
                if rank_rows == 20 {
                    quad_r20 += 1;
                } else {
                    quad_r19 += 1;
                }
                if left_residual > max_quad_lhs {
                    max_quad_lhs = left_residual;
                }
            }
            EdgeCertOutcome::Cubic {
                pair,
                cube_upper_scaled,
            } => {
                cubic_set.insert(pair);
                if cube_upper_scaled > max_cubic_upper {
                    max_cubic_upper = cube_upper_scaled;
                }
            }
        }
    }

    if quad_r20 != 528 || quad_r19 != 96 || cubic_set.len() != 192 {
        return Err(format!(
            "pairs partition count mismatch: r20={quad_r20}, r19={quad_r19}, cubic={}",
            cubic_set.len()
        ));
    }

    // 4. Verify conjugation-by-i pairing on all 192 cubic pairs.
    let mut max_conj_diff_u128: u128 = 0;
    for &(i, j) in &cubic_set {
        for l in 0..20 {
            let ci = i128::from(centers[i][l]);
            let signed = if l % 4 < 2 { ci } else { -ci };
            let d = (signed - i128::from(centers[j][l])).unsigned_abs();
            if d > max_conj_diff_u128 {
                max_conj_diff_u128 = d;
            }
        }
    }
    let conj_err = BigRational::new(
        BigInt::from(max_conj_diff_u128),
        BigInt::from(CENTER_SCALE_I64),
    ) + &max_img_up;
    if conj_err >= radius {
        return Err(format!(
            "conjugation-by-i partner error {} >= 10^-9",
            format_ratio(&conj_err)
        ));
    }
    let max_conj_diff = i64::try_from(max_conj_diff_u128)
        .map_err(|_| "Overflow: max_conj_diff exceeds i64::MAX".to_string())?;

    // 5. Independent 10^24 interval sign-flip pair cross-check (all 192 pairs, zero floats!).
    let sign_flip_res = verify_sign_flip_pairs_zero_float(&centers, &max_img_up)?;
    if sign_flip_res.six_eq_full_rank != 168
        || sign_flip_res.no_final_phase != 24
        || sign_flip_res.unequal_axis_norms != 0
    {
        return Err(format!(
            "sign-flip classification mismatch: full_rank={}, no_final_phase={}, unequal={}",
            sign_flip_res.six_eq_full_rank,
            sign_flip_res.no_final_phase,
            sign_flip_res.unequal_axis_norms
        ));
    }

    // 6. Disjoint-partition coverage audit.
    let edge_set: BTreeSet<(usize, usize)> = screen.candidate_edges.iter().copied().collect();
    audit_coverage_sets(&edge_set, &quad_set, &cubic_set, &sign_flip_res.pairs)?;

    let s_bi = BigInt::from(S_SCALE);
    let max_quad_rat = BigRational::new(BigInt::from(max_quad_lhs), s_bi.clone());
    let max_cubic_rat = BigRational::new(BigInt::from(max_cubic_upper), s_bi);
    let lower_eighth = BigRational::new(BigInt::one(), BigInt::from(8));
    let min_margin = &lower_eighth - &max_cubic_rat;

    Ok(PairsObstructionReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        archive_sha256,
        sha256_manifest_sha256,
        verified_members,
        cross_check_files_verified,
        certified_roots: centers.len(),
        unordered_pairs_tested: screen.unordered_pairs_tested,
        candidate_edges: screen.candidate_edges.len(),
        upper_graph_triangles: screen.triangles,
        quadratic_total: quad_set.len(),
        quadratic_rank20_k8: quad_r20,
        quadratic_rank19_k9: quad_r19,
        cubic_rank17_k11: cubic_set.len(),
        sign_flip_total: sign_flip_res.pairs.len(),
        sign_flip_six_eq_full_rank: sign_flip_res.six_eq_full_rank,
        sign_flip_no_final_phase: sign_flip_res.no_final_phase,
        sign_flip_unequal_axis_norms: sign_flip_res.unequal_axis_norms,
        uncovered_candidate_edges: 0,
        max_conjugation_partner_diff_units: max_conj_diff,
        max_image_radius_upper: format_ratio(&max_img_up),
        minimum_separated_center_component: format_ratio(&screen.minimum_separated_component),
        max_quadratic_left_residual: format_ratio(&max_quad_rat),
        max_cubic_upper: format_ratio(&max_cubic_rat),
        strict_physical_cubic_lower: format_ratio(&lower_eighth),
        min_cubic_strict_margin: format_ratio(&min_margin),
        accepted: true,
    })
}

// ---------------------------------------------------------------------------
// Zero-float 10^24 interval sign-flip pair cross-check (verify_sign_flip_pairs.py)
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct SignFlipReport {
    pairs: BTreeSet<(usize, usize)>,
    six_eq_full_rank: usize,
    no_final_phase: usize,
    unequal_axis_norms: usize,
}

/// Exact integer `n x n` determinant on scaled midpoint entries (`n in {4, 5}`) for zero-float
/// subset ordering (replaces `np.linalg.det` / `np.linalg.svd` purely for ordering subsets!).
fn det_i128_small(mat: &[Vec<i128>]) -> i128 {
    let n = mat.len();
    let mut perm: Vec<usize> = (0..n).collect();
    let mut total: i128 = 0;
    fn next_perm(a: &mut [usize]) -> bool {
        let n = a.len();
        if n < 2 {
            return false;
        }
        let mut i = n - 2;
        while a[i] >= a[i + 1] {
            if i == 0 {
                return false;
            }
            i -= 1;
        }
        let mut j = n - 1;
        while a[j] <= a[i] {
            j -= 1;
        }
        a.swap(i, j);
        a[i + 1..].reverse();
        true
    }
    loop {
        let mut inv = 0usize;
        for i in 0..n {
            for j in (i + 1)..n {
                if perm[i] > perm[j] {
                    inv += 1;
                }
            }
        }
        let mut term: i128 = if inv % 2 == 0 { 1 } else { -1 };
        for (i, &j) in perm.iter().enumerate() {
            term = term.saturating_mul(mat[i][j]);
        }
        total = total.saturating_add(term);
        if !next_perm(&mut perm) {
            break;
        }
    }
    total
}

/// Scale a `Box24` midpoint to ~6-digit integer `(lo + hi) / (2 * 10^18)` for exact subset ranking.
fn box24_mid_scaled_i128(b: &Box24) -> i128 {
    let div = BigInt::from(2) * pow10_bigint(18);
    ((&b.lo + &b.hi) / div).to_i128().unwrap_or(0)
}

fn certify_sign_flip_second_stage(
    x: &[[Box24; 4]; 6],
    unit_h: &[Box24],
    sign: i64,
) -> Result<bool, String> {
    let s24 = Box24::scale();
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
    let mut y: Vec<[Box24; 4]> = Vec::with_capacity(6);
    for r in 0..3 {
        for k in 0..2 {
            let u = if r == 0 {
                e[0].clone()
            } else {
                let fac = Box24::from_int(sign * if r == 1 { 1 } else { -1 }).mul(&sn);
                [
                    half.neg(),
                    fac.mul(&unit_h[3 * k]),
                    fac.mul(&unit_h[3 * k + 1]),
                    fac.mul(&unit_h[3 * k + 2]),
                ]
            };
            y.push(q24_mul(&x[2 * r + k], &u));
        }
    }
    let mut rows: Vec<Vec<Box24>> = Vec::with_capacity(9);
    for t in 0..3 {
        for c in 0..3 {
            let p = [
                &powers[0],
                &powers[(t + c) % 3],
                &powers[(4 * t + 2 * c) % 3],
            ];
            let a = q24_sum(&[
                q24_mul(p[0], &y[0]),
                q24_mul(p[1], &y[2]),
                q24_mul(p[2], &y[4]),
            ]);
            let b_in = q24_sum(&[
                q24_mul(p[0], &y[1]),
                q24_mul(p[1], &y[3]),
                q24_mul(p[2], &y[5]),
            ]);
            let b = q24_mul(&q24_conj(&e[t]), &b_in);
            rows.push(q24_conj(&q24_mul(&q24_conj(&a), &b)).to_vec());
        }
    }

    // Rank all C(9, 4) = 126 subsets by descending exact midpoint |det| (zero floats).
    let mid: Vec<Vec<i128>> = rows
        .iter()
        .map(|r| r.iter().map(box24_mid_scaled_i128).collect())
        .collect();
    let mut subsets: Vec<([usize; 4], u128)> = Vec::with_capacity(126);
    for i0 in 0..9 {
        for i1 in (i0 + 1)..9 {
            for i2 in (i1 + 1)..9 {
                for i3 in (i2 + 1)..9 {
                    let sub_mid = vec![
                        mid[i0].clone(),
                        mid[i1].clone(),
                        mid[i2].clone(),
                        mid[i3].clone(),
                    ];
                    let score = det_i128_small(&sub_mid).unsigned_abs();
                    subsets.push(([i0, i1, i2, i3], score));
                }
            }
        }
    }
    subsets.sort_by(|a, b| b.1.cmp(&a.1));

    for (ids, _) in subsets {
        let sub: Vec<Vec<Box24>> = ids.iter().map(|&idx| rows[idx].clone()).collect();
        if !box24_det(&sub).dist_zero().is_zero() {
            return Ok(true);
        }
    }
    Ok(false)
}

fn certify_single_sign_flip(center: &[i64; 20]) -> Result<SignFlipOutcome, String> {
    let unit_10 = pow10_bigint(10);
    let rad_15 = pow10_bigint(15);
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
            x[m + 1][k] = Box24::raw(&base - &rad_15, &base + &rad_15)?;
        }
    }
    let a = axrows_box24(&x);
    if !box24_det(&a).dist_zero().is_zero() {
        return Ok(SignFlipOutcome::SixEquationsFullRank);
    }

    // Exact Cauchy-Binet midpoint score sum_j (det M_{I, -j})^2 for the 6 five-row subsets.
    let mid: Vec<Vec<i128>> = a
        .iter()
        .map(|r| r.iter().map(box24_mid_scaled_i128).collect())
        .collect();
    let mut choices: Vec<(usize, BigInt)> = Vec::with_capacity(6);
    for skip_r in 0..6 {
        let five_mid: Vec<Vec<i128>> = (0..6)
            .filter(|&r| r != skip_r)
            .map(|r| mid[r].clone())
            .collect();
        let mut cb_score = BigInt::zero();
        for skip_c in 0..6 {
            let sub: Vec<Vec<i128>> = five_mid
                .iter()
                .map(|r| {
                    r.iter()
                        .enumerate()
                        .filter(|&(c, _)| c != skip_c)
                        .map(|(_, &v)| v)
                        .collect()
                })
                .collect();
            let d = BigInt::from(det_i128_small(&sub));
            cb_score += &d * &d;
        }
        choices.push((skip_r, cb_score));
    }
    choices.sort_by(|a, b| b.1.cmp(&a.1));

    for (skip_r, _) in choices {
        let five: Vec<Vec<Box24>> = (0..6)
            .filter(|&r| r != skip_r)
            .map(|r| a[r].clone())
            .collect();
        let mut h: Vec<Box24> = Vec::with_capacity(6);
        for j in 0..6 {
            let sub: Vec<Vec<Box24>> = five
                .iter()
                .map(|r| {
                    r.iter()
                        .enumerate()
                        .filter(|&(c, _)| c != j)
                        .map(|(_, v)| v.clone())
                        .collect()
                })
                .collect();
            let d = box24_det(&sub);
            h.push(if j % 2 == 0 { d } else { d.neg() });
        }
        let clamp_sq = |v: &Box24| -> Result<Box24, String> {
            let sq = v.mul(v);
            Box24::raw(sq.lo.max(BigInt::zero()), sq.hi)
        };
        let n0 = clamp_sq(&h[0])?
            .add(&clamp_sq(&h[1])?)
            .add(&clamp_sq(&h[2])?);
        let n1 = clamp_sq(&h[3])?
            .add(&clamp_sq(&h[4])?)
            .add(&clamp_sq(&h[5])?);
        if n0.lo <= BigInt::zero() {
            continue;
        }
        if !n0.sub(&n1).dist_zero().is_zero() {
            return Ok(SignFlipOutcome::UnequalAxisNorms);
        }
        let inv = n0.sqrt()?.reciprocal()?;
        let unit: Vec<Box24> = h.iter().map(|v| v.mul(&inv)).collect();
        if certify_sign_flip_second_stage(&x, &unit, 1)?
            && certify_sign_flip_second_stage(&x, &unit, -1)?
        {
            return Ok(SignFlipOutcome::NoFinalPhase);
        }
    }
    Err("sign-flip pair remained unresolved".to_string())
}

fn verify_sign_flip_pairs_zero_float(
    centers: &[[i64; 20]],
    max_img_up: &BigRational,
) -> Result<SignFlipReport, String> {
    let radius = BigRational::new(BigInt::one(), pow10_bigint(9));
    let scale_bi = BigInt::from(CENTER_SCALE_I64);
    let sign_mask: [i64; 20] = [
        -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1,
    ];
    let mut pairs_vec = Vec::with_capacity(192);
    let mut seen = BTreeSet::new();
    for i in 0..centers.len() {
        let mut flipped = [0i128; 20];
        for k in 0..20 {
            flipped[k] = i128::from(centers[i][k]) * i128::from(sign_mask[k]);
        }
        let mut hits = Vec::new();
        for (j, cj) in centers.iter().enumerate() {
            let delta = (0..20)
                .map(|k| (i128::from(cj[k]) - flipped[k]).unsigned_abs())
                .max()
                .unwrap_or(0);
            if delta < 90_000 {
                hits.push((j, delta));
            }
        }
        if hits.len() != 1 {
            return Err(format!(
                "sign-flip partner not unique for box {i}: found {}",
                hits.len()
            ));
        }
        let (j, delta) = hits[0];
        if j == i {
            return Err(format!("sign-flip partner equals self at {i}"));
        }
        let err = BigRational::new(BigInt::from(delta), scale_bi.clone()) + max_img_up;
        if err >= radius {
            return Err(format!("sign-flip box inclusion failed for ({i}, {j})"));
        }
        if i < j {
            pairs_vec.push((i, j));
            seen.insert(i);
            seen.insert(j);
        }
    }
    if pairs_vec.len() != 192 || seen.len() != 384 {
        return Err(format!(
            "expected 192 disjoint sign-flip pairs covering 384 boxes, got {} pairs / {} boxes",
            pairs_vec.len(),
            seen.len()
        ));
    }

    let n_threads = std::thread::available_parallelism()
        .map(|v| v.get().clamp(1, 4))
        .unwrap_or(2);
    let chunk_size = pairs_vec.len().div_ceil(n_threads);
    let outcomes: Vec<SignFlipOutcome> = std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in pairs_vec.chunks(chunk_size) {
            handles.push(
                scope.spawn(move || -> Result<Vec<SignFlipOutcome>, String> {
                    let mut local = Vec::with_capacity(chunk.len());
                    for &(i, _j) in chunk {
                        local.push(certify_single_sign_flip(&centers[i])?);
                    }
                    Ok(local)
                }),
            );
        }
        let mut all = Vec::with_capacity(pairs_vec.len());
        for h in handles {
            all.extend(
                h.join()
                    .map_err(|_| "sign-flip thread panicked".to_string())??,
            );
        }
        Ok::<Vec<SignFlipOutcome>, String>(all)
    })?;

    let mut six_eq_full_rank = 0usize;
    let mut no_final_phase = 0usize;
    let mut unequal_axis_norms = 0usize;
    for out in outcomes {
        match out {
            SignFlipOutcome::SixEquationsFullRank => six_eq_full_rank += 1,
            SignFlipOutcome::NoFinalPhase => no_final_phase += 1,
            SignFlipOutcome::UnequalAxisNorms => unequal_axis_norms += 1,
        }
    }

    Ok(SignFlipReport {
        pairs: pairs_vec.into_iter().collect(),
        six_eq_full_rank,
        no_final_phase,
        unequal_axis_norms,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::quaternionic_obstructions::verification_package_root;

    fn pairs_zip_path() -> std::path::PathBuf {
        verification_package_root().join("kits/quaternionic-pairs.zip")
    }

    fn cross_checks_dir() -> std::path::PathBuf {
        verification_package_root().join("cross-checks")
    }

    fn load_centers() -> Vec<[i64; 20]> {
        let bytes = std::fs::read(pairs_zip_path()).expect("read pairs zip");
        let arch = ZipBytesArchive::from_bytes(&bytes).expect("zip");
        let cj = parse_json(&arch.read_member(CENTERS_MEMBER_PATH).unwrap()).unwrap();
        parse_expanded_centers(&cj).unwrap()
    }

    #[test]
    fn test_pairs_full_816_edges_zero_float_replay() {
        let report = verify_pairs_archive(&pairs_zip_path(), Some(&cross_checks_dir()))
            .expect("quaternionic-pairs.zip full 816-edge replay must pass");
        assert_eq!(report.authority_effect, "None");
        assert!(report.accepted);
        assert_eq!(report.archive_sha256, PAIRS_ZIP_SHA256);
        assert_eq!(report.sha256_manifest_sha256, PAIRS_SHA256_MANIFEST_SHA256);
        assert_eq!(report.verified_members, 20);
        assert_eq!(report.cross_check_files_verified, 6);
        assert_eq!(report.certified_roots, 384);
        assert_eq!(report.unordered_pairs_tested, 73_536);
        assert_eq!(report.candidate_edges, 816);
        assert_eq!(report.upper_graph_triangles, 0);
        assert_eq!(report.quadratic_total, 624);
        assert_eq!(report.quadratic_rank20_k8, 528);
        assert_eq!(report.quadratic_rank19_k9, 96);
        assert_eq!(report.cubic_rank17_k11, 192);
        assert_eq!(report.sign_flip_total, 192);
        assert_eq!(report.sign_flip_six_eq_full_rank, 168);
        assert_eq!(report.sign_flip_no_final_phase, 24);
        assert_eq!(report.sign_flip_unequal_axis_norms, 0);
        assert_eq!(report.uncovered_candidate_edges, 0);
        assert_eq!(report.max_conjugation_partner_diff_units, 1);
        assert_eq!(report.strict_physical_cubic_lower, "1/8");
    }

    #[test]
    fn neg_controls_nc1_through_nc12_all_fail_closed() {
        let centers = load_centers();
        let meas = exact_measurements_s();
        let delta = S_SCALE / 1_000_000_000;

        // Pick a genuine k=11 cubic pair (237, 351) and a genuine k=8 quadratic pair (66, 140).
        let a_cub = build_pair_bra_s(&centers[237], &centers[351]);
        let (w_c, pa_c) = propose_kernel_and_pinv_s(&a_cub).unwrap();
        let wc_cert =
            certify_kernel_with_proposals_s(&a_cub, delta, w_c.clone(), &pa_c, true).unwrap();
        let h_c = form_unbiasedness_h_s(&wc_cert.basis, &meas).unwrap();
        let dh_c = dh_bound_noah_s(wc_cert.error, wc_cert.norm_upper).unwrap();
        let rows_c = select_rows_zero_float(&h_c).unwrap();
        assert_eq!(rows_c.len(), 17);
        let h_sel_c = h_c.select_rows(&rows_c).unwrap();
        let (v_c, ph_c) = propose_kernel_and_pinv_s(&h_sel_c).unwrap();
        let vc_cert =
            certify_kernel_with_proposals_s(&h_sel_c, dh_c, v_c.clone(), &ph_c, true).unwrap();
        let t_c = trace_covector_s(&wc_cert.basis, &vc_cert.basis).unwrap();
        let dt_c = dt_bound_noah_s(
            wc_cert.error,
            wc_cert.norm_upper,
            vc_cert.error,
            vc_cert.norm_upper,
        )
        .unwrap();
        let q_raw_c = build_pluecker_q_raw_s(&vc_cert.basis).unwrap();
        let q_cub_c = scale_q_raw_to_cubic_s(&q_raw_c, 11).unwrap();
        let dq_cub_c = dq_cubic_bound_noah_s(vc_cert.error, vc_cert.norm_upper, 66).unwrap();
        let l_c = propose_cubic_l_s(&t_c, &q_cub_c, 11).unwrap();
        let good_cub =
            certify_cubic_with_l_s(&t_c, &q_cub_c, &l_c, 11, dt_c, dq_cub_c, 1, 8).unwrap();

        // NC1: Exact threshold equality fails closed (bound == threshold is rejected).
        let err_nc1a = certify_cubic_with_l_s(
            &t_c,
            &q_cub_c,
            &l_c,
            11,
            dt_c,
            dq_cub_c,
            good_cub.cube_upper_scaled,
            S_SCALE,
        )
        .unwrap_err();
        assert!(
            err_nc1a.contains("CubicThresholdNotStrict"),
            "unexpected NC1a err: {err_nc1a}"
        );
        // Also exact dq_cub inflated so bound >= S/8 fails at (1, 8).
        let err_nc1b =
            certify_cubic_with_l_s(&t_c, &q_cub_c, &l_c, 11, dt_c, S_SCALE / 8, 1, 8).unwrap_err();
        assert!(
            err_nc1b.contains("CubicThresholdNotStrict"),
            "unexpected NC1b err: {err_nc1b}"
        );

        // NC2: Exact trace error boundary 2 * dt == S / 2 (dt = S / 4) fails closed.
        let err_nc2 = certify_cubic_with_l_s(&t_c, &q_cub_c, &l_c, 11, S_SCALE / 4, dq_cub_c, 1, 8)
            .unwrap_err();
        assert!(
            err_nc2.contains("TraceErrorNotStrict"),
            "unexpected NC2 err: {err_nc2}"
        );

        // NC3 / NC4 / NC5: Coverage set mutations (drop quad, drop cubic, overlap).
        let quad_edges: BTreeSet<(usize, usize)> = (0..624).map(|k| (0, k)).collect();
        let cub_edges: BTreeSet<(usize, usize)> = (624..816).map(|k| (0, k)).collect();
        let flip_edges: BTreeSet<(usize, usize)> = (0..192).map(|k| (0, k)).collect();
        let all_edges: BTreeSet<(usize, usize)> = quad_edges.union(&cub_edges).copied().collect();
        assert!(audit_coverage_sets(&all_edges, &quad_edges, &cub_edges, &flip_edges).is_ok());

        // NC3: Drop 1 quadratic edge.
        let mut q_drop = quad_edges.clone();
        q_drop.remove(&(0, 500));
        let err_nc3 =
            audit_coverage_sets(&all_edges, &q_drop, &cub_edges, &flip_edges).unwrap_err();
        assert!(
            err_nc3.contains("CoverageMismatch"),
            "unexpected NC3 err: {err_nc3}"
        );

        // NC4: Drop 1 cubic edge.
        let mut c_drop = cub_edges.clone();
        c_drop.remove(&(0, 700));
        let err_nc4 =
            audit_coverage_sets(&all_edges, &quad_edges, &c_drop, &flip_edges).unwrap_err();
        assert!(
            err_nc4.contains("CoverageMismatch"),
            "unexpected NC4 err: {err_nc4}"
        );

        // NC5: Copy 1 cubic edge into quadratic (overlap).
        let mut q_overlap = quad_edges.clone();
        q_overlap.insert((0, 700));
        let err_nc5 =
            audit_coverage_sets(&all_edges, &q_overlap, &cub_edges, &flip_edges).unwrap_err();
        assert!(
            err_nc5.contains("CoverageOverlap"),
            "unexpected NC5 err: {err_nc5}"
        );

        // NC6: Corrupt kernel basis W by adding S/5 to W[0, 0].
        let mut w_bad = w_c.clone();
        let (r0, i0) = w_bad.get(0, 0);
        w_bad.set(0, 0, r0 + S_SCALE / 5, i0);
        let err_nc6 =
            certify_kernel_with_proposals_s(&a_cub, delta, w_bad, &pa_c, true).unwrap_err();
        assert!(
            err_nc6.contains("KernelGramDefectTooLarge"),
            "unexpected NC6 err: {err_nc6}"
        );

        // NC7: Corrupt right inverse P_A by zeroing row 0..12 col 0.
        let mut pa_bad = pa_c.clone();
        for r in 0..pa_bad.rows {
            pa_bad.set(r, 0, 0, 0);
        }
        let err_nc7 =
            certify_kernel_with_proposals_s(&a_cub, delta, w_c.clone(), &pa_bad, true).unwrap_err();
        assert!(
            err_nc7.contains("RightInverseDefectTooLarge"),
            "unexpected NC7 err: {err_nc7}"
        );

        // NC8: Corrupt kernel basis V by adding S/5 to V[0, 0].
        let mut v_bad = v_c.clone();
        let (vr, vi) = v_bad.get(0, 0);
        v_bad.set(0, 0, vr + S_SCALE / 5, vi);
        let err_nc8 =
            certify_kernel_with_proposals_s(&h_sel_c, dh_c, v_bad, &ph_c, true).unwrap_err();
        assert!(
            err_nc8.contains("KernelGramDefectTooLarge"),
            "unexpected NC8 err: {err_nc8}"
        );

        // NC9: Corrupt quadratic left inverse L on k=8 pair (66, 140).
        let a_q = build_pair_bra_s(&centers[66], &centers[140]);
        let (wq, paq) = propose_kernel_and_pinv_s(&a_q).unwrap();
        let wq_cert = certify_kernel_with_proposals_s(&a_q, delta, wq, &paq, true).unwrap();
        let hq = form_unbiasedness_h_s(&wq_cert.basis, &meas).unwrap();
        let dhq = dh_bound_noah_s(wq_cert.error, wq_cert.norm_upper).unwrap();
        let rq = select_rows_zero_float(&hq).unwrap();
        assert_eq!(rq.len(), 20);
        let hq_sel = hq.select_rows(&rq).unwrap();
        let (vq, phq) = propose_kernel_and_pinv_s(&hq_sel).unwrap();
        let vq_cert = certify_kernel_with_proposals_s(&hq_sel, dhq, vq, &phq, false).unwrap();
        let qq_raw = build_pluecker_q_raw_s(&vq_cert.basis).unwrap();
        let dqq = dq_quad_bound_s(vq_cert.error, vq_cert.norm_upper, qq_raw.cols).unwrap();
        let mut lq_bad = propose_left_inv_s(&qq_raw).unwrap();
        for c in 0..lq_bad.cols {
            lq_bad.set(0, c, 0, 0);
        }
        let err_nc9 = certify_quadratic_with_l_s(&qq_raw, &lq_bad, dqq).unwrap_err();
        assert!(
            err_nc9.contains("QuadraticResidualTooLarge"),
            "unexpected NC9 err: {err_nc9}"
        );

        // NC10: Corrupt cubic multiplier L (zero out L completely).
        let l_zero = CMatrixS::zeros(11, 70);
        let err_nc10 =
            certify_cubic_with_l_s(&t_c, &q_cub_c, &l_zero, 11, dt_c, dq_cub_c, 1, 8).unwrap_err();
        assert!(
            err_nc10.contains("CubicThresholdNotStrict"),
            "unexpected NC10 err: {err_nc10}"
        );

        // NC11: Inflate perturbation delta from 10^5 to S/2.
        let err_nc11 =
            certify_kernel_with_proposals_s(&a_cub, S_SCALE / 2, w_c, &pa_c, true).unwrap_err();
        assert!(
            err_nc11.contains("KernelErrorTooLarge"),
            "unexpected NC11 err: {err_nc11}"
        );

        // NC12: Perturb center[0][0] by +10^11 (breaks sign-flip partner check).
        let mut bad_centers = centers;
        bad_centers[0][0] += 100_000_000_000;
        let max_img = BigRational::new(
            BigInt::from(625_107),
            BigInt::from(20_000_000_000_000_000i64),
        );
        let err_nc12 = verify_sign_flip_pairs_zero_float(&bad_centers, &max_img).unwrap_err();
        assert!(
            err_nc12.contains("sign-flip partner not unique"),
            "unexpected NC12 err: {err_nc12}"
        );
    }

    #[test]
    fn neg_control_pairs_tampered_archive_fails() {
        let mut bytes = std::fs::read(pairs_zip_path()).expect("read zip");
        let mid = bytes.len() / 2;
        bytes[mid] ^= 0xaa;
        let err = verify_pairs_bytes(&bytes, None).unwrap_err();
        assert!(
            err.contains("quaternionic-pairs.zip SHA-256 mismatch"),
            "unexpected pairs tamper err: {err}"
        );
    }

    #[test]
    fn neg_control_pairs_i64_min_and_i128_min_no_wrap_or_panic() {
        // Sweep check: i64::MIN in centers must not panic or wrap under sign_mask negation.
        let min_centers = [[i64::MIN; 20]];
        let max_img = BigRational::new(
            BigInt::from(625_107),
            BigInt::from(20_000_000_000_000_000i64),
        );
        let err = verify_sign_flip_pairs_zero_float(&min_centers, &max_img).unwrap_err();
        assert!(
            err.contains("sign-flip partner not unique"),
            "expected clean non-wraparound rejection on i64::MIN center, got: {err}"
        );

        // Sweep check: saturating det_i128_small returning i128::MIN must not panic under unsigned_abs().
        let mat = vec![
            vec![i128::MIN, 0, 0, 0],
            vec![0, 1, 0, 0],
            vec![0, 0, 1, 0],
            vec![0, 0, 0, 1],
        ];
        let det = det_i128_small(&mat);
        assert_eq!(det, i128::MIN);
        assert_eq!(det.unsigned_abs(), 1u128 << 127);
    }
}
