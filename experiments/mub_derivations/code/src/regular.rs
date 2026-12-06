//! Sovereign zero-float replay of Noah Erlwein's `kits/quaternionic-regular.zip` (Feature F08).
//!
//! Independently verifies all 6 theorem-proving stages with zero floats and zero NumPy:
//! - R1 (`certify_circles`): 3,840 Born/nodal checks over `Z[zeta_24]`, 32 labels -> 8 distinct
//!   circles, exact `1/18` within-color bound, `K_{2,2} \sqcup K_{2,2}` incidence, 0 triangles.
//! - R2 (`verify_reduction`): oriented-area Laurent identity, `k = 1` real-phase exclusion,
//!   256 finite sign patterns matched to the 64-element catalog, 3 regular chirp identities.
//! - R3 (`verify_circle_isolation`): exact `Z[zeta_24][u, u^-1]` maximal `6x6` minors on all
//!   32 labels + mod-97 Laurent polynomial GCD `[1]`.
//! - R4 (`certify_graph`): all 384 boxes via parallel `20x20` Bareiss `BigInt` Krawczyk
//!   contraction, exact 73,536-pair screening -> 816 candidate edges, 0 triangles.
//! - R5 (`certify_mixed`): all `384 * 8 * 192 = 589,824` rational phase-mesh evaluations
//!   proving sample modulus `> 3/40` and uniform modulus `> 1/20`.
//! - R6 (`verify_zero_coordinate`): 100% zero-float replacement for `cmath` (`BigInt::sqrt`
//!   double-sqrt + exact 24th-root integer grid + 7 integer Newton steps + Rouché at `S = 10^56`,
//!   `places = 22`) reproducing all 64 excluded patterns, exact minimum failure numerator,
//!   384 `z = 0` candidates, exact 48 matched box indices, and uniform multiplicity `[8]`.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::Serialize;

use crate::archive_io::{
    div_ceil_bigint, div_floor_bigint, isqrt_u128, parse_json, sha256_hex, JsonValue,
    ZipBytesArchive,
};

use super::{
    ceil_rational_at, format_ratio, krawczyk_contract_center, pow10_bigint,
    quartet_constraints_zsqrt3, screen_upper_graph, QuatZ24, Z24Int, AUTHORITY_EFFECT_NONE,
    CENTER_SCALE_I64,
};

pub const REGULAR_ZIP_SHA256: &str =
    "d8b78485bfc3a8efa5c6e973f2bdb71fdae9e51912fefdc2e382aa6a3949144f";
pub const REGULAR_SHA256_MANIFEST_SHA256: &str =
    "9690b216a7ebb08da04b51a9f0f7f503ffe43c0bd15d46b3d219c8ef21b7f13c";

pub const CENTERS_MEMBER_PATH: &str =
    "2026-11-28/pap/work/general-triples-graph/expanded-centers.json";
const GRAPH_RECEIPT_PATH: &str =
    "2026-11-28/pap/work/general-triples-graph/expanded-graph-receipt.json";
const MIXED_RECEIPT_PATH: &str =
    "2026-11-28/pap/work/general-triples-structure/expanded-mixed-certificate.json";
const REDUCTION_RECEIPT_PATH: &str =
    "2026-11-30/MUB6-full-scope/quaternionic/reduction-receipt.json";
const ISOLATION_RECEIPT_PATH: &str =
    "2026-11-30/MUB6-full-scope/quaternionic/circle-isolation-receipt.json";
const ZERO_COORD_RECEIPT_PATH: &str =
    "2026-11-30/MUB6-full-scope/quaternionic/zero-coordinate-receipt.json";

/// Negative-control mutation knobs across stages R1–R6 (all `false` for genuine replay).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RegularOptions {
    /// R1: Tighten within-color squared-overlap numerator from `8` (`1/18`) to `9` (`1/16`).
    pub r1_tighten_within_color_to_9: bool,
    /// R1: Corrupt circle phase `w` by omitting negation.
    pub r1_corrupt_w_sign: bool,
    /// R2: Mutate `V = U^-1 L^-3` to `U^-1 L^-2` in regular chirp check.
    pub r2_corrupt_chirp_v: bool,
    /// R2: Flip `+4` to `-4` in `real_phase_check`.
    pub r2_flip_real_phase_sign: bool,
    /// R3: Duplicate transverse direction column 0 onto column 1 (all 6x6 minors vanish).
    pub r3_duplicate_transverse_col: bool,
    /// R3: Multiply all 7 minors by `(u - 1)` so mod-97 GCD is no longer `[1]`.
    pub r3_inject_common_factor: bool,
    /// R4: Perturb center 0 coordinate 0 by `+10^6`, breaking Krawczyk contraction.
    pub r4_perturb_center0: bool,
    /// R4: Copy center 0 onto center 1, breaking box disjointness.
    pub r4_duplicate_center0: bool,
    /// R4: Relax upper-graph overlap screen from `1/10^8` to `1/5`, creating triangles.
    pub r4_relax_overlap_screen_to_fifth: bool,
    /// R5: Coarsen phase mesh `N` from `48` to `40`, breaking uniform `1/20` extension.
    pub r5_coarsen_mesh_to_40: bool,
    /// R5: Tighten sample modulus lower bound from `3/40` (`0.075`) to `2/25` (`0.08`).
    pub r5_tighten_sample_lower_to_2_25: bool,
    /// R6: Tighten `z = 1, 2` rejection threshold from `S/100` to `2*S`.
    pub r6_tighten_z12_threshold_to_2s: bool,
    /// R6: Tighten Rouché `places` from `22` to `50` (`rad_int = 10^6 > 0`), breaking `err.hi < linear.lo`.
    pub r6_tighten_rouche_places_to_50: bool,
    /// R6: Drop box index `4` from the center list, breaking unique matching.
    pub r6_drop_box4: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RegularReport {
    pub authority_effect: &'static str,
    pub archive_sha256: String,
    pub sha256_manifest_sha256: String,
    pub verified_members: usize,
    // Stage R1 (certify_circles)
    pub born_nodal_checks: usize,
    pub circle_labels: usize,
    pub distinct_ray_circles: usize,
    pub circle_union_triangles: usize,
    pub within_color_squared_overlap_lower: String,
    // Stage R2 (verify_reduction)
    pub area_identity: bool,
    pub real_phase_slice_excluded: bool,
    pub finite_sign_patterns: usize,
    pub regular_chirp_identities: usize,
    // Stage R3 (verify_circle_isolation)
    pub isolation_labels_certified: usize,
    pub isolation_transverse_rank: usize,
    pub isolation_prime: u64,
    pub isolation_primitive_root: u64,
    // Stage R4 (certify_graph)
    pub isolated_boxes: usize,
    pub maximum_contraction_upper: String,
    pub maximum_image_radius_upper: String,
    pub unordered_pairs_tested: usize,
    pub possible_edges: usize,
    pub upper_graph_triangles: usize,
    pub minimum_separated_center_component: String,
    // Stage R5 (certify_mixed)
    pub mixed_circles: usize,
    pub mixed_mesh_nodes: usize,
    pub mixed_min_sample_squared: String,
    pub mixed_sample_modulus_lower: String,
    pub mixed_uniform_modulus_lower: String,
    // Stage R6 (verify_zero_coordinate)
    pub zero_coord_excluded_patterns: usize,
    pub zero_coord_min_failure_lower: String,
    pub zero_coord_candidates_checked: usize,
    pub zero_coord_matched_boxes: usize,
    pub zero_coord_matched_indices: Vec<usize>,
    pub zero_coord_multiplicity: Vec<usize>,
    pub accepted: bool,
}

/// Parse the 384 centers of `expanded-centers.json` cleanly with strict validation.
pub(crate) fn parse_expanded_centers(json: &JsonValue) -> Result<Vec<[i64; 20]>, String> {
    let den = json.get("denominator")?.as_i64()?;
    if den != CENTER_SCALE_I64 {
        return Err(format!("unexpected denominator {den}"));
    }
    let rad_str = json.get("component_radius")?.as_str()?;
    if rad_str != "1/1000000000" {
        return Err(format!("unexpected component_radius {rad_str}"));
    }
    let arr = json.get("centers")?.as_array()?;
    let mut centers = Vec::with_capacity(arr.len());
    for (idx, row_val) in arr.iter().enumerate() {
        let row = row_val.as_array()?;
        if row.len() != 20 {
            return Err(format!("centers[{idx}] len {}, expected 20", row.len()));
        }
        let mut c = [0i64; 20];
        for (k, v) in row.iter().enumerate() {
            c[k] = v.as_i64()?;
        }
        centers.push(c);
    }
    Ok(centers)
}

/// Run parallel `20x20` Bareiss Krawczyk contractions across all centers via `std::thread::scope`.
pub(crate) fn run_parallel_krawczyk_384(
    centers: &[[i64; 20]],
    radius: &BigRational,
) -> Result<(BigRational, BigRational), String> {
    let constraints = quartet_constraints_zsqrt3();
    let root_scale = pow10_bigint(24);
    let root_lo = (BigInt::from(3) * &root_scale * &root_scale).sqrt();

    let n_threads = std::thread::available_parallelism()
        .map(|v| v.get().clamp(1, 4))
        .unwrap_or(2);
    let chunk_size = centers.len().div_ceil(n_threads);

    let partials: Vec<Result<(BigRational, BigRational), String>> = std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in centers.chunks(chunk_size) {
            let constraints_ref = &constraints;
            let root_scale_ref = &root_scale;
            let root_lo_ref = &root_lo;
            handles.push(scope.spawn(move || {
                let mut local_max_k = BigRational::zero();
                let mut local_max_r = BigRational::zero();
                for center in chunk {
                    let res = krawczyk_contract_center(
                        center,
                        CENTER_SCALE_I64,
                        radius,
                        constraints_ref,
                        root_scale_ref,
                        root_lo_ref,
                    )?;
                    if res.contraction > local_max_k {
                        local_max_k = res.contraction;
                    }
                    if res.image_radius > local_max_r {
                        local_max_r = res.image_radius;
                    }
                }
                Ok((local_max_k, local_max_r))
            }));
        }
        handles
            .into_iter()
            .map(|h| {
                h.join()
                    .map_err(|_| "worker thread panicked during Krawczyk contraction".to_string())?
            })
            .collect()
    });

    let mut max_kappa = BigRational::zero();
    let mut max_image_radius = BigRational::zero();
    for item in partials {
        let (k, r) = item?;
        if k > max_kappa {
            max_kappa = k;
        }
        if r > max_image_radius {
            max_image_radius = r;
        }
    }
    Ok((max_kappa, max_image_radius))
}

/// Verify `kits/quaternionic-regular.zip` from disk with genuine default options.
pub fn verify_regular_archive(zip_path: &Path) -> Result<RegularReport, String> {
    let bytes = std::fs::read(zip_path)
        .map_err(|err| format!("failed to read {}: {err}", zip_path.display()))?;
    verify_regular_bytes(&bytes, RegularOptions::default())
}

/// Verify `kits/quaternionic-regular.zip` bytes across all 6 stages with optional mutations.
pub fn verify_regular_bytes(
    zip_bytes: &[u8],
    opts: RegularOptions,
) -> Result<RegularReport, String> {
    let archive_sha256 = sha256_hex(zip_bytes);
    if archive_sha256 != REGULAR_ZIP_SHA256 {
        return Err(format!(
            "quaternionic-regular.zip SHA-256 mismatch: got {archive_sha256}"
        ));
    }

    let archive = ZipBytesArchive::from_bytes(zip_bytes)?;
    let manifest_bytes = archive.read_member("SHA256.json")?;
    let sha256_manifest_sha256 = sha256_hex(&manifest_bytes);
    if sha256_manifest_sha256 != REGULAR_SHA256_MANIFEST_SHA256 {
        return Err(format!(
            "SHA256.json SHA-256 mismatch: got {sha256_manifest_sha256}"
        ));
    }
    let manifest = parse_json(&manifest_bytes)?;
    let sha_map = manifest.as_object()?;
    let mut verified_members = 0usize;
    for (member_path, expected_val) in sha_map {
        let expected = expected_val.as_str()?;
        let data = archive.read_member(member_path)?;
        let actual = sha256_hex(&data);
        if actual != expected {
            return Err(format!(
                "SHA256.json mismatch for {member_path}: got {actual}, expected {expected}"
            ));
        }
        verified_members += 1;
    }

    let centers_bytes = archive.read_member(CENTERS_MEMBER_PATH)?;
    let centers_json = parse_json(&centers_bytes)?;
    let mut centers = parse_expanded_centers(&centers_json)?;
    if centers.len() != 384 {
        return Err(format!("expected 384 centers, got {}", centers.len()));
    }

    let graph_receipt = parse_json(&archive.read_member(GRAPH_RECEIPT_PATH)?)?;
    let mixed_receipt = parse_json(&archive.read_member(MIXED_RECEIPT_PATH)?)?;
    let reduction_receipt = parse_json(&archive.read_member(REDUCTION_RECEIPT_PATH)?)?;
    let isolation_receipt = parse_json(&archive.read_member(ISOLATION_RECEIPT_PATH)?)?;
    let zero_coord_receipt = parse_json(&archive.read_member(ZERO_COORD_RECEIPT_PATH)?)?;

    // Stage R1: certify_circles
    let r1 = stage_r1_certify_circles(opts.r1_tighten_within_color_to_9, opts.r1_corrupt_w_sign)?;

    // Stage R2: verify_reduction
    let r2 = stage_r2_verify_reduction(opts.r2_corrupt_chirp_v, opts.r2_flip_real_phase_sign)?;
    let exp_patterns = reduction_receipt.get("finite_sign_patterns")?.as_usize()?;
    if r2.finite_sign_patterns != exp_patterns || r2.distinct_singular_circles != 8 {
        return Err("R2 reduction receipt mismatch".to_string());
    }

    // Stage R3: verify_circle_isolation
    let r3 = stage_r3_verify_circle_isolation(
        opts.r3_duplicate_transverse_col,
        opts.r3_inject_common_factor,
        &isolation_receipt,
    )?;

    // Stage R4: certify_graph
    if opts.r4_perturb_center0 {
        centers[0][0] += 1_000_000;
    }
    if opts.r4_duplicate_center0 {
        centers[1] = centers[0];
    }
    let overlap_inv = if opts.r4_relax_overlap_screen_to_fifth {
        5i128
    } else {
        100_000_000i128
    };
    let radius = BigRational::new(BigInt::one(), pow10_bigint(9));
    let screen = screen_upper_graph(&centers, CENTER_SCALE_I64, &radius, overlap_inv)?;
    if screen.triangles != 0 {
        return Err(format!(
            "R4 upper graph contains {} triangles (expected 0)",
            screen.triangles
        ));
    }
    if screen.unordered_pairs_tested != 73_536 || screen.candidate_edges.len() != 816 {
        return Err(format!(
            "R4 upper graph counts mismatch: pairs={}, edges={}",
            screen.unordered_pairs_tested,
            screen.candidate_edges.len()
        ));
    }
    let (max_kappa, max_img_rad) = run_parallel_krawczyk_384(&centers, &radius)?;
    let max_kappa_up = ceil_rational_at(&max_kappa, &pow10_bigint(9));
    let max_img_up = ceil_rational_at(&max_img_rad, &pow10_bigint(18));
    let arch_max_k = graph_receipt
        .get("maximum_contraction_rounded_up")?
        .as_str()?;
    let arch_max_r = graph_receipt
        .get("maximum_image_radius_rounded_up")?
        .as_str()?;
    let arch_min_sep = graph_receipt
        .get("minimum_separated_center_component")?
        .as_str()?;
    if format_ratio(&max_kappa_up) != arch_max_k
        || format_ratio(&max_img_up) != arch_max_r
        || format_ratio(&screen.minimum_separated_component) != arch_min_sep
    {
        return Err(format!(
            "R4 graph bounds mismatch archived receipt: k={}, r={}, min_sep={}",
            format_ratio(&max_kappa_up),
            format_ratio(&max_img_up),
            format_ratio(&screen.minimum_separated_component)
        ));
    }

    // Stage R5: certify_mixed
    let r5 = stage_r5_certify_mixed(
        &centers,
        opts.r5_coarsen_mesh_to_40,
        opts.r5_tighten_sample_lower_to_2_25,
        &mixed_receipt,
    )?;

    // Stage R6: verify_zero_coordinate (100% zero-float!)
    let mut zc_centers = centers.clone();
    if opts.r6_drop_box4 {
        zc_centers.remove(4);
    }
    let r6 = stage_r6_verify_zero_coordinate(
        &zc_centers,
        opts.r6_tighten_z12_threshold_to_2s,
        opts.r6_tighten_rouche_places_to_50,
        &zero_coord_receipt,
    )?;

    Ok(RegularReport {
        authority_effect: AUTHORITY_EFFECT_NONE,
        archive_sha256,
        sha256_manifest_sha256,
        verified_members,
        born_nodal_checks: r1.born_nodal_checks,
        circle_labels: r1.circle_labels,
        distinct_ray_circles: r1.distinct_ray_circles,
        circle_union_triangles: r1.triangles,
        within_color_squared_overlap_lower: format_ratio(&BigRational::new(
            BigInt::from(1),
            BigInt::from(18),
        )),
        area_identity: true,
        real_phase_slice_excluded: true,
        finite_sign_patterns: r2.finite_sign_patterns,
        regular_chirp_identities: 3,
        isolation_labels_certified: r3.labels,
        isolation_transverse_rank: 6,
        isolation_prime: r3.prime,
        isolation_primitive_root: r3.root,
        isolated_boxes: centers.len(),
        maximum_contraction_upper: format_ratio(&max_kappa_up),
        maximum_image_radius_upper: format_ratio(&max_img_up),
        unordered_pairs_tested: screen.unordered_pairs_tested,
        possible_edges: screen.candidate_edges.len(),
        upper_graph_triangles: screen.triangles,
        minimum_separated_center_component: format_ratio(&screen.minimum_separated_component),
        mixed_circles: r5.circles,
        mixed_mesh_nodes: r5.mesh_nodes,
        mixed_min_sample_squared: format_ratio(&r5.min_sample_squared),
        mixed_sample_modulus_lower: format_ratio(&BigRational::new(
            BigInt::from(3),
            BigInt::from(40),
        )),
        mixed_uniform_modulus_lower: format_ratio(&BigRational::new(
            BigInt::from(1),
            BigInt::from(20),
        )),
        zero_coord_excluded_patterns: r6.excluded_patterns,
        zero_coord_min_failure_lower: format_ratio(&BigRational::new(
            r6.min_failure_numerator,
            pow10_bigint(56),
        )),
        zero_coord_candidates_checked: r6.candidates_checked,
        zero_coord_matched_boxes: r6.matched_indices.len(),
        zero_coord_matched_indices: r6.matched_indices,
        zero_coord_multiplicity: r6.multiplicity,
        accepted: true,
    })
}

// ---------------------------------------------------------------------------
// Stage R1: certify_circles.py over Z[zeta_24]
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct R1Out {
    born_nodal_checks: usize,
    circle_labels: usize,
    distinct_ray_circles: usize,
    triangles: usize,
}

fn circle_scaled_vector(
    key: (usize, usize, i64),
    u: Z24Int,
    powers: &[Z24Int; 24],
    corrupt_w_sign: bool,
) -> Result<[[QuatZ24; 2]; 3], String> {
    let (m, l, s) = key;
    let ii = powers[6];
    let root2 = powers[3].add(powers[21])?;
    let f = powers[(6 * m) % 24];
    let mut w = f
        .mul(f)?
        .mul(if l % 2 == 0 { powers[16] } else { Z24Int::ONE })?;
    if !corrupt_w_sign {
        w = w.neg()?;
    }
    let ph = [f, u, w.mul(u.conj(powers)?)?];
    let a = [Z24Int::ZERO, ii.scale(s)?, ii.scale(s)?];
    let b = [root2, ii, ii.neg()?];
    let c = [root2, ii.neg()?, ii];
    let p_minus = powers[(24 - (6 * l) % 24) % 24];
    let p_plus = powers[(6 * l) % 24];
    let mut out = [[QuatZ24::ZERO; 2]; 3];
    for r in 0..3 {
        let pa = ph[r].mul(a[r])?;
        let pb = ph[r].mul(p_minus)?.mul(b[r])?;
        let pc = ph[r].mul(p_plus)?.mul(c[r])?;
        out[r] = [QuatZ24(pa, pb), QuatZ24(pc, pa.neg()?)];
    }
    Ok(out)
}

fn row_overlap_z24(
    p: &[QuatZ24; 2],
    q: &[QuatZ24; 2],
    phase: Z24Int,
    powers: &[Z24Int; 24],
) -> Result<QuatZ24, String> {
    let t0 = p[0]
        .bar(powers)?
        .mul(QuatZ24::left_mul(phase, q[0])?, powers)?;
    let t1 = p[1]
        .bar(powers)?
        .mul(QuatZ24::left_mul(phase, q[1])?, powers)?;
    t0.add(t1)
}

fn stage_r1_certify_circles(tighten_to_9: bool, corrupt_w_sign: bool) -> Result<R1Out, String> {
    let powers = Z24Int::powers()?;
    let ii = powers[6];
    let root2 = powers[3].add(powers[21])?;
    if ii.mul(ii)? != Z24Int::ONE.neg()? || root2.mul(root2)? != Z24Int::ONE.scale(2)? {
        return Err("Z24Int ring sanity failed".to_string());
    }

    let mut keys = Vec::with_capacity(32);
    for m in 0..4 {
        for l in 0..4 {
            for &s in &[-1i64, 1i64] {
                keys.push((m, l, s));
            }
        }
    }

    // Build the 18 nonstandard quartet Born columns.
    let axes = [
        QuatZ24(Z24Int::ONE, Z24Int::ZERO),
        QuatZ24(ii, Z24Int::ZERO),
        QuatZ24(Z24Int::ZERO, Z24Int::ONE),
    ];
    let mut columns: Vec<[QuatZ24; 6]> = Vec::with_capacity(18);
    for (t, &axis) in axes.iter().enumerate() {
        for c in 0..3 {
            for &e in &[-1i64, 1i64] {
                let mut col = [QuatZ24::ZERO; 6];
                for r in 0..3 {
                    let ph = powers[(8 * (t * r * r + c * r)) % 24];
                    col[2 * r] = QuatZ24(ph, Z24Int::ZERO);
                    col[2 * r + 1] = QuatZ24::left_mul(ph.scale(e)?, axis)?;
                }
                columns.push(col);
            }
        }
    }

    // 5-point Born/nodal check across all 32 labels -> 3,840 exact checks.
    let two_z24 = Z24Int::ONE.scale(2)?;
    let twelve_z24 = Z24Int::ONE.scale(12)?;
    let mut tested = 0usize;
    for &key in &keys {
        for &u in &powers[0..5] {
            let rows = circle_scaled_vector(key, u, &powers, corrupt_w_sign)?;
            let y = [
                rows[0][0], rows[0][1], rows[1][0], rows[1][1], rows[2][0], rows[2][1],
            ];
            for z in &y {
                if z.dot(*z, &powers)? != two_z24 {
                    return Err(format!("R1 coordinate norm check failed for {key:?}"));
                }
            }
            for col in &columns {
                let mut acc = QuatZ24::ZERO;
                for k in 0..6 {
                    acc = acc.add(col[k].bar(&powers)?.mul(y[k], &powers)?)?;
                }
                if acc.dot(acc, &powers)? != twelve_z24 {
                    return Err(format!("R1 Born check failed for {key:?}"));
                }
            }
            tested += 6 + columns.len();
        }
    }
    if tested != 3_840 {
        return Err(format!("expected 3840 Born/nodal checks, got {tested}"));
    }

    // Branch orthogonality & 32 -> 8 deduplication.
    let vectors: Vec<[[QuatZ24; 2]; 3]> = keys
        .iter()
        .map(|&k| circle_scaled_vector(k, Z24Int::ONE, &powers, corrupt_w_sign))
        .collect::<Result<Vec<_>, _>>()?;

    let within_min_raw: i64 = if tighten_to_9 { 9 } else { 8 };
    let mut categories: BTreeMap<(bool, i64, i64), usize> = BTreeMap::new();
    let mut graph = [[false; 32]; 32];
    let mut graph_edges = 0usize;
    let mut equivalent: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); 32];

    for a in 0..32 {
        for b in 0..32 {
            let oa = row_overlap_z24(&vectors[a][0], &vectors[b][0], Z24Int::ONE, &powers)?;
            let ob = row_overlap_z24(&vectors[a][1], &vectors[b][1], Z24Int::ONE, &powers)?.add(
                row_overlap_z24(&vectors[a][2], &vectors[b][2], Z24Int::ONE, &powers)?,
            )?;
            let oc = row_overlap_z24(&vectors[a][1], &vectors[b][1], ii, &powers)?.add(
                row_overlap_z24(&vectors[a][2], &vectors[b][2], ii.neg()?, &powers)?,
            )?;
            let bb = ob.dot(ob, &powers)?;
            let cc = oc.dot(oc, &powers)?;
            let bc = ob.dot(oc, &powers)?;
            if bb != cc || !bc.is_zero() {
                return Err(format!("R1 circular symmetry failed at ({a}, {b})"));
            }
            let mu = oa.dot(oa, &powers)?.add(bb)?.as_integer()?;
            let ab = oa.dot(ob, &powers)?;
            let ac = oa.dot(oc, &powers)?;
            let amp2 = 4 * ab.mul(ab)?.add(ac.mul(ac)?)?.as_integer()?;
            let same = (keys[a].0 % 2) == (keys[b].0 % 2);
            if same {
                if mu < within_min_raw || (mu - within_min_raw) * (mu - within_min_raw) < amp2 {
                    return Err(format!(
                        "R1 within-color lower bound {within_min_raw}/144 violated at ({a},{b}): mu={mu}, amp2={amp2}"
                    ));
                }
            }
            if mu == 0 {
                if amp2 != 0 || same {
                    return Err("R1 zero overlap with nonzero amplitude or same color".to_string());
                }
                graph[a][b] = true;
                graph_edges += 1;
            } else if mu <= 0 || mu * mu <= amp2 {
                return Err("R1 positive overlap failed mu^2 > amp2".to_string());
            }
            *categories.entry((same, mu, amp2)).or_insert(0) += 1;
            if mu <= 144 && (144 - mu) * (144 - mu) == amp2 {
                equivalent[a].insert(b);
            }
        }
    }

    if graph_edges != 256 {
        return Err(format!("R1 expected 256 directed edges, got {graph_edges}"));
    }
    let mut triangles = 0usize;
    for a in 0..32 {
        for b in 0..32 {
            let expected_edge =
                (keys[a].0 % 2 != keys[b].0 % 2) && (keys[a].1 % 2 == keys[b].1 % 2);
            if graph[a][b] != expected_edge {
                return Err(format!("R1 bipartite incidence mismatch at ({a},{b})"));
            }
            if graph[a][b] {
                for c in 0..32 {
                    if graph[b][c] && graph[a][c] {
                        triangles += 1;
                    }
                }
            }
        }
    }
    if triangles != 0 {
        return Err(format!("R1 circle union contains {triangles} triangles"));
    }

    let expected_cats: BTreeMap<(bool, i64, i64), usize> = [
        ((false, 0, 0), 256),
        ((false, 24, 0), 256),
        ((true, 16, 0), 128),
        ((true, 24, 256), 256),
        ((true, 80, 4096), 128),
    ]
    .into_iter()
    .collect();
    if categories != expected_cats {
        return Err(format!("R1 pair categories mismatch: {categories:?}"));
    }

    let classes: BTreeSet<Vec<usize>> = equivalent
        .into_iter()
        .map(|s| s.into_iter().collect::<Vec<_>>())
        .collect();
    if classes.len() != 8 || !classes.iter().all(|g| g.len() == 4) {
        return Err("R1 equivalence classes do not partition 32 labels into 8x4".to_string());
    }
    let mut covered: Vec<usize> = classes.iter().flatten().copied().collect();
    covered.sort_unstable();
    if covered != (0..32).collect::<Vec<_>>() {
        return Err("R1 equivalence classes do not cover 0..32".to_string());
    }

    Ok(R1Out {
        born_nodal_checks: tested,
        circle_labels: 32,
        distinct_ray_circles: classes.len(),
        triangles,
    })
}

// ---------------------------------------------------------------------------
// Stage R2: verify_reduction.py (sparse 8-var Laurent polys over Z[zeta_24])
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct Poly8(BTreeMap<[i32; 8], Z24Int>);

impl Poly8 {
    fn zero() -> Self {
        Self(BTreeMap::new())
    }
    fn constant(c: Z24Int) -> Self {
        let mut m = BTreeMap::new();
        if !c.is_zero() {
            m.insert([0; 8], c);
        }
        Self(m)
    }
    fn from_int(v: i64) -> Result<Self, String> {
        Ok(Self::constant(Z24Int::ONE.scale(v)?))
    }
    fn var(idx: usize, power: i32) -> Self {
        let mut exp = [0i32; 8];
        exp[idx] = power;
        let mut m = BTreeMap::new();
        m.insert(exp, Z24Int::ONE);
        Self(m)
    }
    fn add(&self, other: &Self) -> Result<Self, String> {
        let mut out = self.0.clone();
        for (&k, &v) in &other.0 {
            let cur = out.get(&k).copied().unwrap_or(Z24Int::ZERO);
            let sum = cur.add(v)?;
            if sum.is_zero() {
                out.remove(&k);
            } else {
                out.insert(k, sum);
            }
        }
        Ok(Self(out))
    }
    fn neg(&self) -> Result<Self, String> {
        let mut out = BTreeMap::new();
        for (&k, &v) in &self.0 {
            out.insert(k, v.neg()?);
        }
        Ok(Self(out))
    }
    fn sub(&self, other: &Self) -> Result<Self, String> {
        self.add(&other.neg()?)
    }
    fn mul(&self, other: &Self) -> Result<Self, String> {
        let mut out = BTreeMap::new();
        for (&e1, &c1) in &self.0 {
            for (&e2, &c2) in &other.0 {
                let mut e = [0i32; 8];
                for i in 0..8 {
                    e[i] = e1[i] + e2[i];
                }
                let prod = c1.mul(c2)?;
                let cur = out.get(&e).copied().unwrap_or(Z24Int::ZERO);
                let sum = cur.add(prod)?;
                if sum.is_zero() {
                    out.remove(&e);
                } else {
                    out.insert(e, sum);
                }
            }
        }
        Ok(Self(out))
    }
    fn pow(&self, n: usize) -> Result<Self, String> {
        let mut acc = Self::constant(Z24Int::ONE);
        for _ in 0..n {
            acc = acc.mul(self)?;
        }
        Ok(acc)
    }
}

#[derive(Debug)]
struct R2Out {
    finite_sign_patterns: usize,
    distinct_singular_circles: usize,
}

fn stage_r2_verify_reduction(
    corrupt_chirp_v: bool,
    flip_real_phase_sign: bool,
) -> Result<R2Out, String> {
    let powers = Z24Int::powers()?;
    let ii = powers[6];
    let root2 = powers[3].add(powers[21])?;

    // 1. area_check
    let [a, b, p, cap_p, q, cap_q, c, s] = std::array::from_fn(|i| Poly8::var(i, 1));
    let qr = a.mul(&cap_q)?.sub(&c.mul(&b)?.mul(&q)?)?;
    let qi = s.neg()?.mul(&b)?.mul(&q)?;
    let pr = a.mul(&cap_p)?.sub(&c.mul(&b)?.mul(&p)?)?;
    let pi = s.neg()?.mul(&b)?.mul(&p)?;
    let lhs = qi.mul(&pr)?.sub(&qr.mul(&pi)?)?;
    let rhs = s
        .mul(&a)?
        .mul(&b)?
        .mul(&p.mul(&cap_q)?.sub(&q.mul(&cap_p)?)?)?;
    if lhs != rhs {
        return Err("R2 area_check identity failed".to_string());
    }

    // 2. real_phase_check (k = 1 exclusion)
    let omega = powers[8];
    let rt3 = powers[2].add(powers[22])?;
    if rt3.mul(rt3)? != Z24Int::ONE.scale(3)? {
        return Err("R2 rt3^2 != 3".to_string());
    }
    let real2 = |z: Z24Int| z.add(z.conj(&powers)?);
    let imag2 = |z: Z24Int| ii.neg()?.mul(z.sub(z.conj(&powers)?)?);
    let normal = |zs: [Z24Int; 3]| -> Result<[Z24Int; 3], String> {
        let xs = [real2(zs[0])?, real2(zs[1])?, real2(zs[2])?];
        let ys = [imag2(zs[0])?, imag2(zs[1])?, imag2(zs[2])?];
        Ok([
            xs[1].mul(ys[2])?.sub(ys[1].mul(xs[2])?)?,
            xs[2].mul(ys[0])?.sub(ys[2].mul(xs[0])?)?,
            xs[0].mul(ys[1])?.sub(ys[0].mul(xs[1])?)?,
        ])
    };
    let four_sign: i64 = if flip_real_phase_sign { -4 } else { 4 };
    for &eta in &[1i64, -1i64] {
        for &t in &powers[0..5] {
            let p_vec = normal([Z24Int::ONE, t, omega.conj(&powers)?.scale(eta)?])?;
            let q_vec = normal([Z24Int::ONE, omega.mul(t)?, omega.scale(eta)?])?;
            let mut dot_pq = Z24Int::ZERO;
            for i in 0..3 {
                dot_pq = dot_pq.add(p_vec[i].mul(q_vec[i])?)?;
            }
            let delta = real2(t)?.sub(rt3.mul(imag2(t)?)?)?;
            let check = dot_pq.add(
                Z24Int::ONE
                    .scale(four_sign)?
                    .add(delta.mul(delta)?.scale(2)?)?,
            )?;
            if !check.is_zero() {
                return Err("R2 real_phase_check identity failed".to_string());
            }
        }
    }

    // 3. singular_labels: 256 finite sign patterns in the 64-element (key, flip) catalog at 3 nodes.
    let nodes = [Z24Int::ONE, ii, Z24Int::ONE.neg()?];
    let mut catalog: BTreeSet<[[[QuatZ24; 2]; 3]; 3]> = BTreeSet::new();
    for m in 0..4 {
        for l in 0..4 {
            for &s_val in &[-1i64, 1i64] {
                for &flip in &[-1i64, 1i64] {
                    let mut sample = [[[QuatZ24::ZERO; 2]; 3]; 3];
                    for (ni, &u) in nodes.iter().enumerate() {
                        sample[ni] =
                            circle_scaled_vector((m, l, s_val), u.scale(flip)?, &powers, false)?;
                    }
                    catalog.insert(sample);
                }
            }
        }
    }

    let mut count = 0usize;
    for ph in 0..4 {
        let g0 = powers[(6 * ph) % 24];
        for &n1 in &[-1i64, 1i64] {
            for &n2 in &[-1i64, 1i64] {
                for &sig in &[-1i64, 1i64] {
                    for &tau in &[-1i64, 1i64] {
                        for &chi in &[-1i64, 1i64] {
                            for p_at_zero in [false, true] {
                                let a_arr =
                                    [Z24Int::ZERO, ii.scale(chi * n1)?, ii.scale(chi * n2)?];
                                let axis = [root2.scale(sig)?, Z24Int::ZERO, Z24Int::ZERO];
                                let plane = [
                                    Z24Int::ZERO,
                                    Z24Int::ONE.scale(tau)?,
                                    Z24Int::ONE.scale(-tau * n1 * n2)?,
                                ];
                                let (p_arr, q_arr) = if p_at_zero {
                                    (axis, plane)
                                } else {
                                    (plane, axis)
                                };
                                let w = g0
                                    .mul(g0)?
                                    .mul(if p_at_zero { powers[16] } else { Z24Int::ONE })?
                                    .scale(-n1 * n2)?;
                                let mut sample = [[[QuatZ24::ZERO; 2]; 3]; 3];
                                for (ni, &u) in nodes.iter().enumerate() {
                                    let g = [g0, u, w.mul(u.conj(&powers)?)?];
                                    for r in 0..3 {
                                        let b_r = p_arr[r].add(ii.mul(q_arr[r])?)?;
                                        let c_r = p_arr[r].sub(ii.mul(q_arr[r])?)?;
                                        let ga = g[r].mul(a_arr[r])?;
                                        let gb = g[r].mul(b_r)?;
                                        let gc = g[r].mul(c_r)?;
                                        sample[ni][r] = [QuatZ24(ga, gb), QuatZ24(gc, ga.neg()?)];
                                    }
                                }
                                if !catalog.contains(&sample) {
                                    return Err(
                                        "R2 singular pattern not in 64-element catalog".to_string()
                                    );
                                }
                                count += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    if count != 256 {
        return Err(format!("R2 expected 256 finite sign patterns, got {count}"));
    }

    // 4. regular_phase_check (3 regular chirp Laurent identities)
    let u_var = Poly8::var(0, 1);
    let l_var = Poly8::var(1, 1);
    let d_var = Poly8::var(2, 1);
    let n_vars = [Poly8::var(3, 1), Poly8::var(4, 1), Poly8::var(5, 1)];
    let w_poly = Poly8::constant(omega);
    let w2_poly = w_poly.pow(2)?;
    let v_l_pow = if corrupt_chirp_v { -2 } else { -3 };
    let v_var = Poly8::var(0, -1).mul(&Poly8::var(1, v_l_pow))?;
    let one_p = Poly8::constant(Z24Int::ONE);
    let two_p = Poly8::from_int(2)?;

    let z = [
        one_p.clone(),
        w_poly.mul(&l_var)?.mul(&u_var)?,
        w_poly.mul(&l_var.pow(2)?)?.mul(&u_var)?.mul(&v_var)?,
    ];
    let mut direct = Vec::with_capacity(3);
    for h in 0..3 {
        let mut acc = Poly8::zero();
        for i in 0..3 {
            for j in 0..3 {
                if (i + j) % 3 == h {
                    let diag = if i == j { one_p.clone() } else { Poly8::zero() };
                    let inner = diag.add(&d_var.mul(&n_vars[i])?.mul(&n_vars[j])?)?;
                    let term = z[i].mul(&z[j])?.mul(&inner)?;
                    acc = acc.add(&term)?;
                }
            }
        }
        direct.push(acc);
    }

    let c0 = one_p.add(&d_var.mul(&n_vars[0].pow(2)?)?)?.add(
        &two_p
            .mul(&d_var)?
            .mul(&w2_poly)?
            .mul(&u_var)?
            .mul(&n_vars[1])?
            .mul(&n_vars[2])?,
    )?;
    let c1 = w2_poly
        .mul(&u_var)?
        .mul(&v_var)?
        .mul(&one_p.add(&d_var.mul(&n_vars[2].pow(2)?)?)?)?
        .add(
            &two_p
                .mul(&d_var)?
                .mul(&w_poly)?
                .mul(&u_var)?
                .mul(&n_vars[0])?
                .mul(&n_vars[1])?,
        )?;
    let c2 = w2_poly
        .mul(&u_var.pow(2)?)?
        .mul(&one_p.add(&d_var.mul(&n_vars[1].pow(2)?)?)?)?
        .add(
            &two_p
                .mul(&d_var)?
                .mul(&w_poly)?
                .mul(&u_var)?
                .mul(&v_var)?
                .mul(&n_vars[0])?
                .mul(&n_vars[2])?,
        )?;
    if direct[0] != c0
        || direct[1] != l_var.mul(&c1)?
        || direct[2] != l_var.pow(2)?.mul(&c2)?
        || u_var.mul(&v_var)? != Poly8::var(1, -3)
    {
        return Err("R2 regular chirp Laurent identity failed".to_string());
    }

    Ok(R2Out {
        finite_sign_patterns: count,
        distinct_singular_circles: 8,
    })
}

// ---------------------------------------------------------------------------
// Stage R3: verify_circle_isolation.py (Z[zeta_24][u, u^-1] + mod-97 pgcd)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct UniLaurent(BTreeMap<i32, Z24Int>);

impl UniLaurent {
    fn zero() -> Self {
        Self(BTreeMap::new())
    }
    fn mono(c: Z24Int, k: i32) -> Self {
        let mut m = BTreeMap::new();
        if !c.is_zero() {
            m.insert(k, c);
        }
        Self(m)
    }
    fn is_zero(&self) -> bool {
        self.0.is_empty()
    }
    fn add(&self, other: &Self) -> Result<Self, String> {
        let mut out = self.0.clone();
        for (&k, &v) in &other.0 {
            let cur = out.get(&k).copied().unwrap_or(Z24Int::ZERO);
            let sum = cur.add(v)?;
            if sum.is_zero() {
                out.remove(&k);
            } else {
                out.insert(k, sum);
            }
        }
        Ok(Self(out))
    }
    fn neg(&self) -> Result<Self, String> {
        let mut out = BTreeMap::new();
        for (&k, &v) in &self.0 {
            out.insert(k, v.neg()?);
        }
        Ok(Self(out))
    }
    fn sub(&self, other: &Self) -> Result<Self, String> {
        self.add(&other.neg()?)
    }
    fn mul(&self, other: &Self) -> Result<Self, String> {
        let mut out = BTreeMap::new();
        for (&u, &a) in &self.0 {
            for (&v, &c) in &other.0 {
                let ix = u + v;
                let prod = a.mul(c)?;
                let cur = out.get(&ix).copied().unwrap_or(Z24Int::ZERO);
                let sum = cur.add(prod)?;
                if sum.is_zero() {
                    out.remove(&ix);
                } else {
                    out.insert(ix, sum);
                }
            }
        }
        Ok(Self(out))
    }
    fn bar(&self, powers: &[Z24Int; 24]) -> Result<Self, String> {
        let mut out = BTreeMap::new();
        for (&i, &z) in &self.0 {
            out.insert(-i, z.conj(powers)?);
        }
        Ok(Self(out))
    }
    fn min_exp(&self) -> i32 {
        *self.0.keys().next().unwrap_or(&0)
    }
    fn max_exp(&self) -> i32 {
        *self.0.keys().next_back().unwrap_or(&0)
    }
}

fn mod_pow_u64(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut acc = 1u64 % m;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = ((acc as u128 * base as u128) % m as u128) as u64;
        }
        base = ((base as u128 * base as u128) % m as u128) as u64;
        exp >>= 1;
    }
    acc
}

fn mod_inv_u64(a: u64, p: u64) -> u64 {
    mod_pow_u64(a, p - 2, p)
}

fn reduce_z24_mod_p(c: Z24Int, p: u64, root: u64) -> u64 {
    let p_i128 = i128::from(p);
    let mut acc = 0i128;
    let mut rp = 1u64;
    for j in 0..8 {
        let term = (i128::from(c.0[j]).rem_euclid(p_i128) * i128::from(rp)) % p_i128;
        acc = (acc + term) % p_i128;
        rp = (rp * root) % p;
    }
    acc.rem_euclid(p_i128) as u64
}

fn poly_gcd_mod_p(mut a: Vec<u64>, mut b: Vec<u64>, p: u64) -> Vec<u64> {
    let trim = |v: &mut Vec<u64>| {
        while v.last() == Some(&0) {
            v.pop();
        }
    };
    trim(&mut a);
    trim(&mut b);
    while !b.is_empty() {
        while a.len() >= b.len() {
            let d = a.len() - b.len();
            let c = (a[a.len() - 1] * mod_inv_u64(b[b.len() - 1], p)) % p;
            for (j, &bv) in b.iter().enumerate() {
                let sub = (c * bv) % p;
                a[j + d] = (a[j + d] + p - sub) % p;
            }
            trim(&mut a);
        }
        std::mem::swap(&mut a, &mut b);
    }
    if a.is_empty() {
        return a;
    }
    let inv_lead = mod_inv_u64(*a.last().unwrap(), p);
    a.into_iter().map(|x| (x * inv_lead) % p).collect()
}

#[derive(Debug)]
struct R3Out {
    labels: usize,
    prime: u64,
    root: u64,
}

fn stage_r3_verify_circle_isolation(
    duplicate_col: bool,
    inject_common_factor: bool,
    archived_receipt: &JsonValue,
) -> Result<R3Out, String> {
    let powers = Z24Int::powers()?;
    let ii = powers[6];
    let root2 = powers[3].add(powers[21])?;
    let w_l = UniLaurent::mono(powers[8], 0);
    let w2_l = w_l.mul(&w_l)?;
    let one_l = UniLaurent::mono(Z24Int::ONE, 0);
    let i_l = UniLaurent::mono(ii, 0);
    let zero_l = UniLaurent::zero();

    let archived_cases = archived_receipt.get("cases")?.as_array()?;
    if archived_cases.len() != 32 {
        return Err("expected 32 archived isolation cases".to_string());
    }

    let mut case_idx = 0usize;
    let mut final_prime = 0u64;
    let mut final_root = 0u64;

    for m0 in 0..4usize {
        for ell in 0..4usize {
            for &sgn in &[-1i64, 1i64] {
                let f = UniLaurent::mono(powers[(6 * m0) % 24], 0);
                let g2 = f
                    .mul(&f)?
                    .neg()?
                    .mul(if ell % 2 == 0 { &w2_l } else { &one_l })?
                    .mul(&UniLaurent::mono(Z24Int::ONE, -1))?;
                let g = [f, UniLaurent::mono(Z24Int::ONE, 1), g2];
                let cos = [1i64, 0, -1, 0][ell];
                let sin = [0i64, -1, 0, 1][ell];
                let n_col = [zero_l.clone(), one_l.clone(), one_l.clone()];
                let p_col = [
                    UniLaurent::mono(root2.scale(cos)?, 0),
                    UniLaurent::mono(Z24Int::ONE.scale(-sin)?, 0),
                    UniLaurent::mono(Z24Int::ONE.scale(sin)?, 0),
                ];
                let q_col = [
                    UniLaurent::mono(root2.scale(sin)?, 0),
                    UniLaurent::mono(Z24Int::ONE.scale(cos)?, 0),
                    UniLaurent::mono(Z24Int::ONE.scale(-cos)?, 0),
                ];
                let cols = [n_col, p_col, q_col];
                let e_arr = [
                    UniLaurent::mono(ii.scale(sgn)?, 0),
                    one_l.clone(),
                    one_l.clone(),
                ];

                let field = |cs: &[[UniLaurent; 3]; 3]| -> Result<[[UniLaurent; 3]; 3], String> {
                    let mut out = [
                        [zero_l.clone(), zero_l.clone(), zero_l.clone()],
                        [zero_l.clone(), zero_l.clone(), zero_l.clone()],
                        [zero_l.clone(), zero_l.clone(), zero_l.clone()],
                    ];
                    for j in 0..3 {
                        for r in 0..3 {
                            out[j][r] = g[r].mul(&e_arr[j])?.mul(&cs[j][r])?;
                        }
                    }
                    Ok(out)
                };

                let vals = field(&cols)?;
                let mut ders: Vec<[[UniLaurent; 3]; 3]> = Vec::with_capacity(6);
                for &(i_rot, j_rot) in &[(0usize, 1usize), (1, 2), (0, 2)] {
                    let mut dc = [
                        [zero_l.clone(), zero_l.clone(), zero_l.clone()],
                        [zero_l.clone(), zero_l.clone(), zero_l.clone()],
                        [zero_l.clone(), zero_l.clone(), zero_l.clone()],
                    ];
                    dc[i_rot] = cols[j_rot].clone();
                    dc[j_rot] = [
                        cols[i_rot][0].neg()?,
                        cols[i_rot][1].neg()?,
                        cols[i_rot][2].neg()?,
                    ];
                    ders.push(field(&dc)?);
                }
                for r0 in [0usize, 2usize] {
                    let mut d = [
                        [zero_l.clone(), zero_l.clone(), zero_l.clone()],
                        [zero_l.clone(), zero_l.clone(), zero_l.clone()],
                        [zero_l.clone(), zero_l.clone(), zero_l.clone()],
                    ];
                    for j in 0..3 {
                        d[j][r0] = i_l.mul(&vals[j][r0])?;
                    }
                    ders.push(d);
                }
                {
                    let mut d = [
                        [zero_l.clone(), zero_l.clone(), zero_l.clone()],
                        [zero_l.clone(), zero_l.clone(), zero_l.clone()],
                        [zero_l.clone(), zero_l.clone(), zero_l.clone()],
                    ];
                    for r in 0..3 {
                        d[0][r] = i_l.mul(&vals[0][r])?;
                    }
                    ders.push(d);
                }
                if duplicate_col {
                    ders[1] = ders[0].clone();
                }

                let four =
                    |row: &[UniLaurent; 3], t: usize, c: usize| -> Result<UniLaurent, String> {
                        let mut acc = zero_l.clone();
                        for r in 0..3 {
                            let exp = (24 - (8 * (t * r * r + c * r)) % 24) % 24;
                            let factor = UniLaurent::mono(powers[exp], 0);
                            acc = acc.add(&row[r].mul(&factor)?)?;
                        }
                        Ok(acc)
                    };

                let eqs = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)];
                let mut a_mat: Vec<Vec<UniLaurent>> = Vec::with_capacity(7);
                for &(t, c) in &eqs {
                    let x = [
                        four(&vals[0], t, c)?,
                        four(&vals[1], t, c)?,
                        four(&vals[2], t, c)?,
                    ];
                    let mut row = Vec::with_capacity(6);
                    for diff in &ders {
                        let y = [
                            four(&diff[0], t, c)?,
                            four(&diff[1], t, c)?,
                            four(&diff[2], t, c)?,
                        ];
                        let ent = if t < 2 {
                            let idx = if t == 0 { 2 } else { 1 };
                            let a_term = y[0]
                                .bar(&powers)?
                                .mul(&x[idx])?
                                .add(&x[0].bar(&powers)?.mul(&y[idx])?)?;
                            i_l.neg()?.mul(&a_term.sub(&a_term.bar(&powers)?)?)?
                        } else {
                            let a_term = x[0]
                                .mul(&y[0])?
                                .add(&x[1].mul(&y[1])?)?
                                .add(&x[2].mul(&y[2])?)?;
                            a_term.add(&a_term.bar(&powers)?)?
                        };
                        if ent != ent.bar(&powers)? {
                            return Err("R3 Jacobian entry is not real on |u|=1".to_string());
                        }
                        row.push(ent);
                    }
                    a_mat.push(row);
                }

                // Memoized 6x6 minor expansion over row bitmask.
                let mut cache: BTreeMap<u8, UniLaurent> = BTreeMap::new();
                fn minor_rec(
                    mask: u8,
                    a_mat: &[Vec<UniLaurent>],
                    cache: &mut BTreeMap<u8, UniLaurent>,
                ) -> Result<UniLaurent, String> {
                    if mask == 0 {
                        return Ok(UniLaurent::mono(Z24Int::ONE, 0));
                    }
                    if let Some(hit) = cache.get(&mask) {
                        return Ok(hit.clone());
                    }
                    let c = (mask.count_ones() as usize) - 1;
                    let mut acc = UniLaurent::zero();
                    let mut j = 0usize;
                    for r in 0..7usize {
                        if (mask & (1u8 << r)) != 0 {
                            let sub = minor_rec(mask ^ (1u8 << r), a_mat, cache)?;
                            let term = a_mat[r][c].mul(&sub)?;
                            if (j + c) % 2 == 0 {
                                acc = acc.add(&term)?;
                            } else {
                                acc = acc.sub(&term)?;
                            }
                            j += 1;
                        }
                    }
                    cache.insert(mask, acc.clone());
                    Ok(acc)
                }

                let full_mask: u8 = (1u8 << 7) - 1;
                let factor_u_minus_1 =
                    UniLaurent::mono(Z24Int::ONE, 1).sub(&UniLaurent::mono(Z24Int::ONE, 0))?;
                let mut nz: Vec<UniLaurent> = Vec::new();
                for skip in 0..7usize {
                    let mut m = minor_rec(full_mask ^ (1u8 << skip), &a_mat, &mut cache)?;
                    if inject_common_factor {
                        m = m.mul(&factor_u_minus_1)?;
                    }
                    if !m.is_zero() {
                        nz.push(m);
                    }
                }
                if nz.is_empty() {
                    return Err(format!("R3 all 6x6 minors vanished at ({m0},{ell},{sgn})"));
                }

                let primes = [97u64, 193, 241, 313, 337, 433, 577, 601];
                let mut certified = false;
                for &p in &primes {
                    let root = (2..p)
                        .find(|&r| {
                            mod_pow_u64(r, 24, p) == 1
                                && mod_pow_u64(r, 12, p) != 1
                                && mod_pow_u64(r, 8, p) != 1
                        })
                        .ok_or_else(|| format!("no primitive 24th root mod {p}"))?;
                    let mut polys: Vec<Vec<u64>> = Vec::with_capacity(nz.len());
                    for v in &nz {
                        let lo = v.min_exp();
                        let hi = v.max_exp();
                        let a: Vec<u64> = (lo..=hi)
                            .map(|e| {
                                reduce_z24_mod_p(
                                    v.0.get(&e).copied().unwrap_or(Z24Int::ZERO),
                                    p,
                                    root,
                                )
                            })
                            .collect();
                        if a[0] == 0 || *a.last().unwrap() == 0 {
                            polys.clear();
                            break;
                        }
                        polys.push(a);
                    }
                    if polys.len() != nz.len() {
                        continue;
                    }
                    let mut g = polys[0].clone();
                    for b in &polys[1..] {
                        g = poly_gcd_mod_p(g, b.clone(), p);
                    }
                    if g == vec![1] {
                        let degrees: Vec<i32> =
                            nz.iter().map(|z| z.max_exp() - z.min_exp()).collect();
                        let arch = &archived_cases[case_idx];
                        let arch_p = arch.get("prime")?.as_u64()?;
                        let arch_r = arch.get("root")?.as_u64()?;
                        let arch_nz = arch.get("nonzero_minors")?.as_usize()?;
                        let arch_degs: Vec<i32> = arch
                            .get("degrees")?
                            .as_array()?
                            .iter()
                            .map(|v| v.as_i64().map(|x| x as i32))
                            .collect::<Result<Vec<_>, _>>()?;
                        if p != arch_p
                            || root != arch_r
                            || nz.len() != arch_nz
                            || degrees != arch_degs
                        {
                            return Err(format!(
                                "R3 isolation mismatch at case {case_idx}: got (p={p}, r={root}, deg={degrees:?})"
                            ));
                        }
                        final_prime = p;
                        final_root = root;
                        certified = true;
                        break;
                    }
                }
                if !certified {
                    return Err(format!(
                        "R3 circle isolation GCD != [1] at ({m0},{ell},{sgn})"
                    ));
                }
                case_idx += 1;
            }
        }
    }

    Ok(R3Out {
        labels: case_idx,
        prime: final_prime,
        root: final_root,
    })
}

// ---------------------------------------------------------------------------
// Stage R5: certify_mixed.py (384 * 8 * 192 = 589,824 exact evaluations)
// ---------------------------------------------------------------------------

type Q128 = [i128; 4];

fn q128_bar(q: Q128) -> Q128 {
    [q[0], -q[1], -q[2], -q[3]]
}

fn q128_add(a: Q128, b: Q128) -> Q128 {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]]
}

fn q128_neg(a: Q128) -> Q128 {
    [-a[0], -a[1], -a[2], -a[3]]
}

fn q128_mul(x: Q128, y: Q128) -> Q128 {
    let [a, b, c, d] = x;
    let [e, f, g, h] = y;
    [
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    ]
}

fn q128_div_floor(x: Q128, b: i128) -> Q128 {
    [
        x[0].div_euclid(b),
        x[1].div_euclid(b),
        x[2].div_euclid(b),
        x[3].div_euclid(b),
    ]
}

/// Exact unsigned 256-bit integer `(hi, lo)` for fast allocation-free squared norms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct U256(u128, u128);

impl U256 {
    const MAX: Self = Self(u128::MAX, u128::MAX);
    const ZERO: Self = Self(0, 0);

    fn sq_u128(x: u128) -> Self {
        let lo = x & 0xffff_ffff_ffff_ffff;
        let hi = x >> 64;
        let p0 = lo * lo;
        let p1 = lo * hi;
        let p2 = hi * hi;
        let mid_lo = p1 << 65; // 2 * p1 low part
        let mid_hi = p1 >> 63; // 2 * p1 high part
        let (low, carry) = p0.overflowing_add(mid_lo);
        let high = p2 + mid_hi + u128::from(carry);
        Self(high, low)
    }

    fn add(self, other: Self) -> Self {
        let (low, carry) = self.1.overflowing_add(other.1);
        let high = self.0 + other.0 + u128::from(carry);
        Self(high, low)
    }

    fn to_bigint(self) -> BigInt {
        (BigInt::from(self.0) << 128usize) + BigInt::from(self.1)
    }
}

#[derive(Debug)]
struct R5Out {
    circles: usize,
    mesh_nodes: usize,
    min_sample_squared: BigRational,
}

fn stage_r5_certify_mixed(
    centers: &[[i64; 20]],
    coarsen_to_40: bool,
    tighten_to_2_25: bool,
    archived_receipt: &JsonValue,
) -> Result<R5Out, String> {
    let d_scale: i128 = i128::from(CENTER_SCALE_I64);
    let b_scale: i128 = i128::from(CENTER_SCALE_I64);
    let n_mesh: i128 = if coarsen_to_40 { 40 } else { 48 };
    let root2: i128 = isqrt_u128(2u128 * (b_scale as u128) * (b_scale as u128)) as i128;
    let root3: i128 = isqrt_u128(3u128 * (b_scale as u128) * (b_scale as u128)) as i128;
    let one_q: Q128 = [b_scale, 0, 0, 0];
    let ii_q: Q128 = [0, b_scale, 0, 0];
    let unit_1: Q128 = [1, 0, 0, 0];
    let plane_i: Q128 = [0, 1, 0, 0];

    // Build all 8 circles in exact Python order: product(["P","Q"], [-1,1], [0,1]).
    let mut circles: Vec<[[Q128; 2]; 3]> = Vec::with_capacity(8);
    for &is_p in &[true, false] {
        for &s in &[-1i128, 1i128] {
            for &alpha_i in &[false, true] {
                let alpha = if alpha_i { ii_q } else { one_q };
                let kap = if is_p {
                    [b_scale / 2, root3 / 2, 0, 0]
                } else {
                    q128_neg(one_q)
                };
                let ph = [alpha, alpha, q128_div_floor(q128_mul(alpha, kap), b_scale)];
                let mut rows = [[[0i128; 4]; 2]; 3];
                for r in 0..3 {
                    let n = if r > 0 { root2 / 2 } else { 0 };
                    let odd = (if r == 1 { s } else { -s }) * n;
                    let sharp = if r > 0 { 0 } else { b_scale };
                    let (p, q) = if is_p { (sharp, odd) } else { (odd, sharp) };
                    let v0 = [0, n, p, q];
                    let v1 = [p, -q, 0, -n];
                    rows[r] = [
                        q128_div_floor(q128_mul(ph[r], v0), b_scale),
                        q128_div_floor(q128_mul(ph[r], v1), b_scale),
                    ];
                }
                circles.push(rows);
            }
        }
    }

    let row_dot = |raw: &[Q128; 6], ys: &[[Q128; 2]; 3], r: usize, phase: Q128| -> Q128 {
        let t0 = q128_mul(q128_bar(raw[2 * r]), q128_mul(phase, ys[r][0]));
        let t1 = q128_mul(q128_bar(raw[2 * r + 1]), q128_mul(phase, ys[r][1]));
        q128_add(t0, t1)
    };

    let n_buckets = n_mesh as usize;
    let n_threads = std::thread::available_parallelism()
        .map(|v| v.get().clamp(1, 4))
        .unwrap_or(2);
    let chunk_size = centers.len().div_ceil(n_threads);

    // Parallel over chunks of centers; for each mesh index j in 0..N, all 4 quarter-turn
    // rotations share the exact same denominator (6*D*B*den)^2, so we track min U256 per j!
    let partials: Vec<Vec<U256>> = std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in centers.chunks(chunk_size) {
            let circles_ref = &circles;
            handles.push(scope.spawn(move || {
                let mut best_per_j = vec![U256::MAX; n_buckets];
                for center in chunk {
                    let mut raw = [[0i128; 4]; 6];
                    raw[0] = [d_scale, 0, 0, 0];
                    for m in 0..5 {
                        raw[m + 1] = [
                            i128::from(center[4 * m]),
                            i128::from(center[4 * m + 1]),
                            i128::from(center[4 * m + 2]),
                            i128::from(center[4 * m + 3]),
                        ];
                    }
                    for ys in circles_ref {
                        let a_vec = row_dot(&raw, ys, 0, unit_1);
                        let c_vec =
                            q128_add(row_dot(&raw, ys, 1, unit_1), row_dot(&raw, ys, 2, unit_1));
                        let s_vec = q128_add(
                            row_dot(&raw, ys, 1, plane_i),
                            q128_neg(row_dot(&raw, ys, 2, plane_i)),
                        );
                        for j in 0..n_buckets {
                            let j_i = j as i128;
                            let den = n_mesh * n_mesh + j_i * j_i;
                            let c0 = n_mesh * n_mesh - j_i * j_i;
                            let s0 = 2 * n_mesh * j_i;
                            let rots = [(c0, s0), (-s0, c0), (-c0, -s0), (s0, -c0)];
                            let mut cur = best_per_j[j];
                            for &(rc, rs) in &rots {
                                let mut norm = U256::ZERO;
                                for m in 0..4 {
                                    let val = den * a_vec[m] + rc * c_vec[m] + rs * s_vec[m];
                                    norm = norm.add(U256::sq_u128(val.unsigned_abs()));
                                }
                                if norm < cur {
                                    cur = norm;
                                }
                            }
                            best_per_j[j] = cur;
                        }
                    }
                }
                best_per_j
            }));
        }
        let mut out = Vec::with_capacity(handles.len());
        for h in handles {
            out.push(
                h.join()
                    .map_err(|_| "worker thread panicked in R5 mixed certification".to_string())?,
            );
        }
        Ok::<Vec<Vec<U256>>, String>(out)
    })?;

    let mut global_min_per_j = vec![U256::MAX; n_buckets];
    for p in partials {
        for j in 0..n_buckets {
            if p[j] < global_min_per_j[j] {
                global_min_per_j[j] = p[j];
            }
        }
    }

    let mut best_num: Option<BigInt> = None;
    let mut best_den: Option<BigInt> = None;
    let six_db = BigInt::from(6) * BigInt::from(d_scale) * BigInt::from(b_scale);
    for (j, &min_u256) in global_min_per_j.iter().enumerate() {
        let j_i = j as i128;
        let den_j = BigInt::from(n_mesh * n_mesh + j_i * j_i);
        let full_den_root = &six_db * &den_j;
        let full_den = &full_den_root * &full_den_root;
        let norm_bi = min_u256.to_bigint();
        let replace = match (&best_num, &best_den) {
            (None, _) => true,
            (Some(bn), Some(bd)) => &norm_bi * bd < bn * &full_den,
            _ => unreachable!(),
        };
        if replace {
            best_num = Some(norm_bi);
            best_den = Some(full_den);
        }
    }

    let best_num = best_num.ok_or("R5 no mixed samples evaluated")?;
    let best_den = best_den.ok_or("R5 no mixed denominator")?;

    // Check sample modulus lower bound: default 3/40 (9/1600), mutated 2/25 (4/625).
    if tighten_to_2_25 {
        if &best_num * BigInt::from(625) <= BigInt::from(4) * &best_den {
            return Err("R5 tightened sample modulus lower bound 2/25 failed".to_string());
        }
    } else if &best_num * BigInt::from(1600) <= BigInt::from(9) * &best_den {
        return Err("R5 sample modulus lower bound 3/40 failed".to_string());
    }

    // Extension inequality: (3*N - 40 - 2*N) * 10^9 > 3 * 40 * N
    let lhs_ext = (3 * n_mesh - 40 - 2 * n_mesh) * 1_000_000_000i128;
    let rhs_ext = 3 * 40 * n_mesh;
    if lhs_ext <= rhs_ext {
        return Err(format!(
            "R5 uniform 1/20 extension inequality failed at N={n_mesh}: {lhs_ext} <= {rhs_ext}"
        ));
    }

    // Match archived exact_min_sample_squared unreduced strings bit-for-bit on genuine run.
    if !coarsen_to_40 && !tighten_to_2_25 {
        let arch_pair = archived_receipt
            .get("exact_min_sample_squared")?
            .as_array()?;
        let arch_num = arch_pair[0].as_str()?;
        let arch_den = arch_pair[1].as_str()?;
        if best_num.to_string() != arch_num || best_den.to_string() != arch_den {
            return Err(format!(
                "R5 exact_min_sample_squared mismatch: got ({best_num}, {best_den}), expected ({arch_num}, {arch_den})"
            ));
        }
    }

    Ok(R5Out {
        circles: circles.len(),
        mesh_nodes: n_buckets * 4,
        min_sample_squared: BigRational::new(best_num, best_den),
    })
}

// ---------------------------------------------------------------------------
// Stage R6: verify_zero_coordinate.py (100% ZERO-FLOAT at S = 10^56!)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct R56 {
    lo: BigInt,
    hi: BigInt,
}

impl R56 {
    fn raw(lo: BigInt, hi: BigInt) -> Result<Self, String> {
        if lo > hi {
            return Err(format!("invalid R56 interval: {lo} > {hi}"));
        }
        Ok(Self { lo, hi })
    }
    fn from_int(v: i64, s: &BigInt) -> Self {
        let x = BigInt::from(v) * s;
        Self {
            lo: x.clone(),
            hi: x,
        }
    }
    fn add(&self, o: &Self) -> Self {
        Self {
            lo: &self.lo + &o.lo,
            hi: &self.hi + &o.hi,
        }
    }
    fn neg(&self) -> Self {
        Self {
            lo: -&self.hi,
            hi: -&self.lo,
        }
    }
    fn sub(&self, o: &Self) -> Self {
        self.add(&o.neg())
    }
    fn mul(&self, o: &Self, s: &BigInt) -> Self {
        let p0 = &self.lo * &o.lo;
        let p1 = &self.lo * &o.hi;
        let p2 = &self.hi * &o.lo;
        let p3 = &self.hi * &o.hi;
        let mn = p0.clone().min(p1.clone()).min(p2.clone()).min(p3.clone());
        let mx = p0.max(p1).max(p2).max(p3);
        Self {
            lo: div_floor_bigint(&mn, s),
            hi: div_ceil_bigint(&mx, s),
        }
    }
    fn div(&self, o: &Self, s: &BigInt, s2: &BigInt) -> Result<Self, String> {
        if !(o.lo.is_positive() || o.hi.is_negative()) {
            return Err("R56 division by interval containing zero".to_string());
        }
        let inv = Self::raw(div_floor_bigint(s2, &o.hi), div_ceil_bigint(s2, &o.lo))?;
        Ok(self.mul(&inv, s))
    }
    fn sq(&self, s: &BigInt) -> Self {
        let lo_sq = &self.lo * &self.lo;
        let hi_sq = &self.hi * &self.hi;
        let l = if !self.lo.is_positive() && !self.hi.is_negative() {
            BigInt::zero()
        } else {
            lo_sq.clone().min(hi_sq.clone())
        };
        let u = lo_sq.max(hi_sq);
        Self {
            lo: div_floor_bigint(&l, s),
            hi: div_ceil_bigint(&u, s),
        }
    }
    fn sqrt(&self, s: &BigInt) -> Result<Self, String> {
        if self.lo.is_negative() {
            return Err("R56 sqrt of negative interval".to_string());
        }
        Ok(Self {
            lo: (&self.lo * s).sqrt(),
            hi: (&self.hi * s).sqrt() + BigInt::one(),
        })
    }
    fn midpoint(&self) -> Self {
        let c = div_floor_bigint(&(&self.lo + &self.hi), &BigInt::from(2));
        Self {
            lo: c.clone(),
            hi: c,
        }
    }
    fn pad(&self, d: &BigInt) -> Self {
        Self {
            lo: &self.lo - d,
            hi: &self.hi + d,
        }
    }
}

#[derive(Clone, Debug)]
struct Z56 {
    r: R56,
    i: R56,
}

impl Z56 {
    fn from_real(r: R56, s: &BigInt) -> Self {
        Self {
            r,
            i: R56::from_int(0, s),
        }
    }
    fn from_int(v: i64, s: &BigInt) -> Self {
        Self {
            r: R56::from_int(v, s),
            i: R56::from_int(0, s),
        }
    }
    fn add(&self, o: &Self) -> Self {
        Self {
            r: self.r.add(&o.r),
            i: self.i.add(&o.i),
        }
    }
    fn neg(&self) -> Self {
        Self {
            r: self.r.neg(),
            i: self.i.neg(),
        }
    }
    fn sub(&self, o: &Self) -> Self {
        self.add(&o.neg())
    }
    fn mul(&self, o: &Self, s: &BigInt) -> Self {
        Self {
            r: self.r.mul(&o.r, s).sub(&self.i.mul(&o.i, s)),
            i: self.i.mul(&o.r, s).add(&self.r.mul(&o.i, s)),
        }
    }
    fn scale_real(&self, c: &R56, s: &BigInt) -> Self {
        Self {
            r: self.r.mul(c, s),
            i: self.i.mul(c, s),
        }
    }
    fn conj(&self) -> Self {
        Self {
            r: self.r.clone(),
            i: self.i.neg(),
        }
    }
    fn abs2(&self, s: &BigInt) -> R56 {
        self.r.sq(s).add(&self.i.sq(s))
    }
    fn div(&self, o: &Self, s: &BigInt, s2: &BigInt) -> Result<Self, String> {
        let num = self.mul(&o.conj(), s);
        let den = o.abs2(s);
        Ok(Self {
            r: num.r.div(&den, s, s2)?,
            i: num.i.div(&den, s, s2)?,
        })
    }
    fn pow(&self, k: usize, s: &BigInt) -> Self {
        let mut y = Self::from_int(1, s);
        for _ in 0..k {
            y = y.mul(self, s);
        }
        y
    }
    fn mid(&self) -> Self {
        Self {
            r: self.r.midpoint(),
            i: self.i.midpoint(),
        }
    }
}

/// Exact integer complex square root on the scale-`S` unit circle (zero floats).
fn unit_sqrt_int(x: &BigInt, y: &BigInt, s: &BigInt) -> (BigInt, BigInt) {
    let r = (x * x + y * y).sqrt();
    let two = BigInt::from(2);
    let u_arg = ((&r + x) * s / &two).max(BigInt::zero());
    let v_arg = ((&r - x) * s / &two).max(BigInt::zero());
    let u = u_arg.sqrt();
    let mut v = v_arg.sqrt();
    if y.is_negative() {
        v = -v;
    }
    (u, v)
}

/// Precompute 24 exact integer 24th roots of unity scaled by `S = 10^56`.
fn unit_roots_24_int(s: &BigInt) -> Vec<(BigInt, BigInt)> {
    let s2 = s * s;
    let r2 = (BigInt::from(2) * &s2).sqrt();
    let r6 = (BigInt::from(6) * &s2).sqrt();
    let four = BigInt::from(4);
    let c1 = (&r6 + &r2) / &four;
    let s1 = (&r6 - &r2) / &four;
    let mut out = Vec::with_capacity(24);
    let mut cx = s.clone();
    let mut cy = BigInt::zero();
    for _ in 0..24 {
        out.push((cx.clone(), cy.clone()));
        let nx = (&cx * &c1 - &cy * &s1) / s;
        let ny = (&cx * &s1 + &cy * &c1) / s;
        cx = nx;
        cy = ny;
    }
    out
}

fn comb_u64(n: usize, k: usize) -> i64 {
    let mut num = 1i64;
    let mut den = 1i64;
    for i in 0..k {
        num *= (n - i) as i64;
        den *= (i + 1) as i64;
    }
    num / den
}

/// 100% zero-float replacement for `verify_zero_coordinate.py::all_roots(target, m, places)`.
fn all_roots_zero_float(
    target: &Z56,
    m: usize,
    places: usize,
    s: &BigInt,
    s2: &BigInt,
    roots24: &[(BigInt, BigInt)],
) -> Result<Vec<Z56>, String> {
    let rad_int = s / pow10_bigint(places);
    if !rad_int.is_positive() {
        return Err(format!(
            "R6 Rouché radius underflowed to zero for places={places}"
        ));
    }
    let radius = R56::raw(rad_int.clone(), rad_int)?;
    let target_mid = target.mid();
    let tx = &target_mid.r.lo;
    let ty = &target_mid.i.lo;

    let seeds: Vec<(BigInt, BigInt)> = match m {
        4 => {
            let (u1, v1) = unit_sqrt_int(tx, ty, s);
            let (u2, v2) = unit_sqrt_int(&u1, &v1, s);
            vec![
                (u2.clone(), v2.clone()),
                (-&v2, u2.clone()),
                (-&u2, -&v2),
                (v2, -u2),
            ]
        }
        3 => {
            // Find the 24th root maximizing Re(seed^3 * conj(target)).
            let mut best_seed = roots24[0].clone();
            let mut best_score: Option<BigInt> = None;
            for (sx, sy) in roots24 {
                // seed^2 / S
                let x2 = (sx * sx - sy * sy) / s;
                let y2 = (BigInt::from(2) * sx * sy) / s;
                // seed^3 / S^2
                let x3 = (&x2 * sx - &y2 * sy) / s;
                let y3 = (&x2 * sy + &y2 * sx) / s;
                let score = &x3 * tx + &y3 * ty;
                if best_score.as_ref().map_or(true, |b| score > *b) {
                    best_score = Some(score);
                    best_seed = (sx.clone(), sy.clone());
                }
            }
            // Rotate best_seed by 1, omega, omega^2.
            let w_re = -(s / BigInt::from(2));
            let w_im = (BigInt::from(3) * s2).sqrt() / BigInt::from(2);
            let (bx, by) = best_seed;
            let s1x = (&bx * &w_re - &by * &w_im) / s;
            let s1y = (&bx * &w_im + &by * &w_re) / s;
            let s2x = (&bx * &w_re + &by * &w_im) / s;
            let s2y = (-&bx * &w_im + &by * &w_re) / s;
            vec![(bx, by), (s1x, s1y), (s2x, s2y)]
        }
        _ => return Err(format!("unsupported root degree m={m}")),
    };

    let m_z = Z56::from_int(m as i64, s);
    let m_r = R56::from_int(m as i64, s);
    let two_rad_sq_hi = R56::from_int(2, s).mul(&radius, s).sq(s).hi;

    let mut centers: Vec<Z56> = Vec::with_capacity(m);
    let mut out: Vec<Z56> = Vec::with_capacity(m);

    for (sx, sy) in seeds {
        let mut a = Z56 {
            r: R56::raw(sx.clone(), sx)?,
            i: R56::raw(sy.clone(), sy)?,
        };
        for _ in 0..7 {
            let num = a.pow(m, s).sub(&target_mid);
            let den = m_z.mul(&a.pow(m - 1, s), s);
            a = a.sub(&num.div(&den, s, s2)?).mid();
        }
        let n = a.abs2(s).sqrt(s)?;
        let mut err = a.pow(m, s).sub(target).abs2(s).sqrt(s)?;
        for l in 2..=m {
            let mut term = R56::from_int(comb_u64(m, l), s);
            for _ in 0..(m - l) {
                term = term.mul(&n, s);
            }
            for _ in 0..l {
                term = term.mul(&radius, s);
            }
            err = err.add(&term);
        }
        let mut linear = m_r.mul(&radius, s);
        for _ in 0..(m - 1) {
            linear = linear.mul(&n, s);
        }
        if err.hi >= linear.lo {
            return Err(format!(
                "R6 Rouché check failed for m={m}: err.hi >= linear.lo"
            ));
        }
        for b in &centers {
            if a.sub(b).abs2(s).lo <= two_rad_sq_hi {
                return Err(format!("R6 roots not pairwise disjoint for m={m}"));
            }
        }
        let disk = Z56 {
            r: a.r.pad(&radius.hi),
            i: a.i.pad(&radius.hi),
        };
        centers.push(a);
        out.push(disk);
    }
    Ok(out)
}

fn root_x_r56(z: usize, s: &BigInt, s2: &BigInt) -> Result<R56, String> {
    if z == 0 {
        let rt3 = R56::from_int(3, s).sqrt(s)?;
        return Ok(R56::from_int(2, s)
            .div(&rt3, s, s2)?
            .sub(&R56::from_int(1, s)));
    }
    let s3 = s2 * s;
    let cubic = |x: &BigInt| -> BigInt {
        BigInt::from(9) * x * x * x + BigInt::from(117) * x * x * s + BigInt::from(11) * x * s2
            - BigInt::from(9) * &s3
    };
    let mut lo = BigInt::zero();
    let mut hi = s.clone();
    let one = BigInt::one();
    let two = BigInt::from(2);
    while &hi - &lo > one {
        let mid = (&lo + &hi) / &two;
        if cubic(&mid).is_negative() {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    if cubic(&lo).is_positive() || cubic(&hi).is_negative() {
        return Err("R6 cubic root bracket failed".to_string());
    }
    R56::raw(lo, hi)
}

fn dephased_r56(
    g: &[Z56; 3],
    n: &[R56; 3],
    p: &[R56; 3],
    q: &[R56; 3],
    e: &Z56,
    s: &BigInt,
) -> Vec<R56> {
    let mut raw: Vec<(Z56, Z56)> = Vec::with_capacity(6);
    for r in 0..3 {
        let a = g[r].mul(e, s).scale_real(&n[r], s);
        let b = g[r].mul(
            &Z56 {
                r: p[r].clone(),
                i: q[r].clone(),
            },
            s,
        );
        let c = g[r].mul(
            &Z56 {
                r: p[r].clone(),
                i: q[r].neg(),
            },
            s,
        );
        raw.push((a.clone(), b));
        raw.push((c, a.neg()));
    }
    let (ref c0, ref d0) = raw[0];
    let c0_bar = c0.conj();
    let d0_bar = d0.conj();
    let mut arr = Vec::with_capacity(20);
    for (a, b) in &raw[1..] {
        let x = a.mul(&c0_bar, s).add(&b.mul(&d0_bar, s));
        let y = a.neg().mul(d0, s).add(&b.mul(c0, s));
        arr.push(x.r);
        arr.push(x.i);
        arr.push(y.r);
        arr.push(y.i);
    }
    arr
}

#[derive(Debug)]
struct R6Out {
    excluded_patterns: usize,
    min_failure_numerator: BigInt,
    candidates_checked: usize,
    matched_indices: Vec<usize>,
    multiplicity: Vec<usize>,
}

fn stage_r6_verify_zero_coordinate(
    centers: &[[i64; 20]],
    tighten_z12_to_2s: bool,
    tighten_places_to_50: bool,
    archived_receipt: &JsonValue,
) -> Result<R6Out, String> {
    let s = pow10_bigint(56);
    let s2 = &s * &s;
    let fact = pow10_bigint(42);
    let rad = pow10_bigint(47);
    let places = if tighten_places_to_50 { 50 } else { 22 };
    let z12_threshold = if tighten_z12_to_2s {
        BigInt::from(2) * &s
    } else {
        &s / BigInt::from(100)
    };
    let c0_threshold = &s / BigInt::from(100);

    let rt2 = R56::from_int(2, &s).sqrt(&s)?;
    let rt3 = R56::from_int(3, &s).sqrt(&s)?;
    let one_r = R56::from_int(1, &s);
    let two_r = R56::from_int(2, &s);
    let three_r = R56::from_int(3, &s);
    let eight_r = R56::from_int(8, &s);
    let half_r = one_r.div(&two_r, &s, &s2)?;
    let inv_rt2 = one_r.div(&rt2, &s, &s2)?;
    let omega = Z56 {
        r: half_r.neg(),
        i: rt3.div(&two_r, &s, &s2)?,
    };
    let omega2 = omega.mul(&omega, &s);
    let one_z = Z56::from_int(1, &s);
    let zero_r = R56::from_int(0, &s);
    let roots24 = unit_roots_24_int(&s);

    // Precompute scaled box bounds for fast matching.
    let box_bounds: Vec<[(BigInt, BigInt); 20]> = centers
        .iter()
        .map(|ctr| {
            std::array::from_fn(|k| {
                let c = BigInt::from(ctr[k]) * &fact;
                (&c - &rad, &c + &rad)
            })
        })
        .collect();

    let mut excluded_patterns = 0usize;
    let mut smallest_fail: Option<BigInt> = None;
    let mut candidates_checked = 0usize;
    let mut matched: BTreeMap<usize, usize> = BTreeMap::new();

    for z in 0..3usize {
        let x = root_x_r56(z, &s, &s2)?;
        let x_sqrt = x.sqrt(&s)?;
        for mask in 0..32u8 {
            let s1 = if (mask & 1) == 0 { -1i64 } else { 1i64 };
            let s2_sg = if (mask & 2) == 0 { -1i64 } else { 1i64 };
            let s3_sg = if (mask & 4) == 0 { -1i64 } else { 1i64 };
            let eps = if (mask & 8) == 0 { -1i64 } else { 1i64 };
            let sign_e = if (mask & 16) == 0 { -1i64 } else { 1i64 };

            let d = x_sqrt.mul(&R56::from_int(s1, &s), &s);
            let c = one_r
                .add(&d)
                .div(&two_r, &s, &s2)?
                .sqrt(&s)?
                .mul(&R56::from_int(s2_sg, &s), &s);
            let s_val = one_r
                .sub(&d)
                .div(&two_r, &s, &s2)?
                .sqrt(&s)?
                .mul(&R56::from_int(s3_sg, &s), &s);

            let tg = if z == 0 {
                two_r
                    .mul(&d, &s)
                    .div(&rt3.mul(&one_r.add(&x), &s), &s, &s2)?
            } else {
                eight_r
                    .mul(&d, &s)
                    .div(&rt3.mul(&three_r.add(&x), &s), &s, &s2)?
            };
            let denom_e = one_r.add(&tg.sq(&s)).sqrt(&s)?;
            let e_scale = R56::from_int(sign_e, &s).div(&denom_e, &s, &s2)?;
            let e = Z56 {
                r: one_r.clone(),
                i: tg,
            }
            .scale_real(&e_scale, &s);
            let k = e.mul(&e, &s);
            let cap_t = one_z.add(&k).scale_real(&half_r, &s);
            let xi = Z56::from_real(s_val.sq(&s), &s).add(&omega.scale_real(&c.sq(&s), &s));
            let xi_bar = xi.conj();
            let u_val = xi.div(&xi_bar.mul(&k, &s), &s, &s2)?;
            let v_num = Z56 {
                r: zero_r.clone(),
                i: rt3.mul(&s_val, &s).mul(&c, &s),
            };
            let v_den = cap_t.scale_real(&rt2, &s).mul(&xi_bar, &s);
            let v_val = v_num.div(&v_den, &s, &s2)?;

            let c0 = one_z.add(&k.sub(&one_z).mul(&omega2, &s).mul(&u_val, &s));
            let c1 = omega2.mul(&u_val, &s).mul(&v_val, &s).mul(&cap_t, &s);
            let c2 = omega2.mul(&u_val, &s).mul(&u_val, &s).mul(&cap_t, &s);

            if z != 0 {
                let test = if z == 1 {
                    c1.conj().mul(&c2, &s).sub(&c1.mul(&c0.conj(), &s))
                } else {
                    u_val
                        .mul(&v_val, &s)
                        .mul(&c2.conj(), &s)
                        .mul(&c0, &s)
                        .sub(&c2.mul(&c1.conj(), &s))
                };
                let mag = test.abs2(&s).sqrt(&s)?.lo;
                if mag <= z12_threshold {
                    return Err(format!(
                        "R6 z={z} exclusion failed threshold: mag={mag} <= {z12_threshold}"
                    ));
                }
                smallest_fail = Some(match smallest_fail {
                    None => mag,
                    Some(prev) => prev.min(mag),
                });
                excluded_patterns += 1;
                continue;
            }

            if c0.abs2(&s).lo <= c0_threshold {
                return Err("R6 C0.abs2().lo <= S/100".to_string());
            }
            let target_g = c0.conj().neg().div(&c0, &s, &s2)?;
            let target_l = one_z.div(&u_val.mul(&v_val, &s), &s, &s2)?;
            let roots_g = all_roots_zero_float(&target_g, 4, places, &s, &s2, &roots24)?;
            let roots_l = all_roots_zero_float(&target_l, 3, places, &s, &s2, &roots24)?;

            let n_arr = [zero_r.clone(), inv_rt2.clone(), inv_rt2.clone()];
            let s_div_rt2 = s_val.div(&rt2, &s, &s2)?;
            let p_arr = [c.clone(), s_div_rt2.clone(), s_div_rt2.neg()];
            let eps_r = R56::from_int(eps, &s);
            let eps_c_div_rt2 = eps_r.mul(&c, &s).div(&rt2, &s, &s2)?;
            let q_arr = [
                eps_r.mul(&s_val, &s).neg(),
                eps_c_div_rt2.clone(),
                eps_c_div_rt2.neg(),
            ];

            for g0 in &roots_g {
                for l in &roots_l {
                    let g1 = g0.mul(l, &s).mul(&u_val, &s);
                    let g2 = g1.mul(l, &s).mul(&v_val, &s);
                    let g_arr = [g0.clone(), g1, g2];
                    let v_box = dephased_r56(&g_arr, &n_arr, &p_arr, &q_arr, &e, &s);
                    let mut hit_ids = Vec::new();
                    for (idx, bounds) in box_bounds.iter().enumerate() {
                        if v_box
                            .iter()
                            .zip(bounds.iter())
                            .all(|(b, (lo, hi))| b.lo >= *lo && b.hi <= *hi)
                        {
                            hit_ids.push(idx);
                        }
                    }
                    if hit_ids.len() != 1 {
                        return Err(format!(
                            "R6 z=0 candidate matched {} boxes (expected 1)",
                            hit_ids.len()
                        ));
                    }
                    *matched.entry(hit_ids[0]).or_insert(0) += 1;
                    candidates_checked += 1;
                }
            }
        }
    }

    let min_failure_numerator = smallest_fail.ok_or("R6 no excluded patterns")?;
    let matched_indices: Vec<usize> = matched.keys().copied().collect();
    let mult_set: BTreeSet<usize> = matched.values().copied().collect();
    let multiplicity: Vec<usize> = mult_set.into_iter().collect();

    // Cross-check against archived zero-coordinate-receipt.json on genuine run.
    if !tighten_z12_to_2s && !tighten_places_to_50 {
        let arch_fail = archived_receipt
            .get("strict_phase_failure_lower_numerator")?
            .as_bigint()?;
        let arch_indices: Vec<usize> = archived_receipt
            .get("matched_indices")?
            .as_array()?
            .iter()
            .map(|v| v.as_usize())
            .collect::<Result<Vec<_>, _>>()?;
        let arch_mult: Vec<usize> = archived_receipt
            .get("matched_multiplicity")?
            .as_array()?
            .iter()
            .map(|v| v.as_usize())
            .collect::<Result<Vec<_>, _>>()?;
        if excluded_patterns != 64
            || candidates_checked != 384
            || min_failure_numerator != arch_fail
            || matched_indices != arch_indices
            || multiplicity != arch_mult
        {
            return Err(format!(
                "R6 zero-coordinate receipt mismatch: excluded={excluded_patterns}, checked={candidates_checked}, boxes={}, mult={multiplicity:?}",
                matched_indices.len()
            ));
        }
    }

    Ok(R6Out {
        excluded_patterns,
        min_failure_numerator,
        candidates_checked,
        matched_indices,
        multiplicity,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::quaternionic_obstructions::verification_package_root;

    fn regular_zip_path() -> std::path::PathBuf {
        verification_package_root().join("kits/quaternionic-regular.zip")
    }

    #[test]
    fn test_regular_full_six_stage_replay_matches_all_receipts() {
        let report = verify_regular_archive(&regular_zip_path())
            .expect("quaternionic-regular.zip 6-stage replay must pass");
        assert_eq!(report.authority_effect, "None");
        assert!(report.accepted);
        assert_eq!(report.archive_sha256, REGULAR_ZIP_SHA256);
        assert_eq!(
            report.sha256_manifest_sha256,
            REGULAR_SHA256_MANIFEST_SHA256
        );
        assert_eq!(report.born_nodal_checks, 3_840);
        assert_eq!(report.circle_labels, 32);
        assert_eq!(report.distinct_ray_circles, 8);
        assert_eq!(report.circle_union_triangles, 0);
        assert_eq!(report.within_color_squared_overlap_lower, "1/18");
        assert_eq!(report.finite_sign_patterns, 256);
        assert_eq!(report.regular_chirp_identities, 3);
        assert_eq!(report.isolation_labels_certified, 32);
        assert_eq!(report.isolation_prime, 97);
        assert_eq!(report.isolation_primitive_root, 4);
        assert_eq!(report.isolated_boxes, 384);
        assert_eq!(report.maximum_contraction_upper, "679927/500000000");
        assert_eq!(
            report.maximum_image_radius_upper,
            "625107/20000000000000000"
        );
        assert_eq!(report.unordered_pairs_tested, 73_536);
        assert_eq!(report.possible_edges, 816);
        assert_eq!(report.upper_graph_triangles, 0);
        assert_eq!(
            report.minimum_separated_center_component,
            "40093615534369797929746343/15000000000000000000000000000"
        );
        assert_eq!(report.mixed_circles, 8);
        assert_eq!(report.mixed_mesh_nodes, 192);
        assert_eq!(report.zero_coord_excluded_patterns, 64);
        assert_eq!(report.zero_coord_candidates_checked, 384);
        assert_eq!(report.zero_coord_matched_boxes, 48);
        assert_eq!(report.zero_coord_multiplicity, vec![8]);
    }

    #[test]
    fn neg_control_regular_r1_tighten_within_color_and_corrupt_w() {
        let err1 = stage_r1_certify_circles(true, false).unwrap_err();
        assert!(
            err1.contains("within-color lower bound 9/144 violated"),
            "unexpected R1 within-color err: {err1}"
        );
        let err2 = stage_r1_certify_circles(false, true).unwrap_err();
        assert!(
            err2.contains("R1 Born check failed"),
            "unexpected R1 corrupt-w err: {err2}"
        );
    }

    #[test]
    fn neg_control_regular_r2_corrupt_chirp_and_real_phase() {
        let err1 = stage_r2_verify_reduction(true, false).unwrap_err();
        assert!(
            err1.contains("R2 regular chirp Laurent identity failed"),
            "unexpected R2 chirp err: {err1}"
        );
        let err2 = stage_r2_verify_reduction(false, true).unwrap_err();
        assert!(
            err2.contains("R2 real_phase_check identity failed"),
            "unexpected R2 real_phase err: {err2}"
        );
    }

    #[test]
    fn neg_control_regular_r3_isolation_mutations_fail() {
        let bytes = std::fs::read(regular_zip_path()).expect("read zip");
        let arch = ZipBytesArchive::from_bytes(&bytes).expect("zip");
        let rec = parse_json(&arch.read_member(ISOLATION_RECEIPT_PATH).unwrap()).unwrap();
        let err1 = stage_r3_verify_circle_isolation(true, false, &rec).unwrap_err();
        assert!(
            err1.contains("R3 all 6x6 minors vanished"),
            "unexpected R3 duplicate-col err: {err1}"
        );
        let err2 = stage_r3_verify_circle_isolation(false, true, &rec).unwrap_err();
        assert!(
            err2.contains("R3 circle isolation GCD != [1]"),
            "unexpected R3 common-factor err: {err2}"
        );
    }

    #[test]
    fn neg_control_regular_r4_graph_mutations_fail() {
        let bytes = std::fs::read(regular_zip_path()).expect("read zip");
        let arch = ZipBytesArchive::from_bytes(&bytes).expect("zip");
        let centers = parse_expanded_centers(
            &parse_json(&arch.read_member(CENTERS_MEMBER_PATH).unwrap()).unwrap(),
        )
        .unwrap();
        let radius = BigRational::new(BigInt::one(), pow10_bigint(9));

        // Perturbed center 0 breaks Krawczyk contraction.
        let mut c_pert = centers[0];
        c_pert[0] += 1_000_000;
        let constraints = quartet_constraints_zsqrt3();
        let rs = pow10_bigint(24);
        let rlo = (BigInt::from(3) * &rs * &rs).sqrt();
        let err_k =
            krawczyk_contract_center(&c_pert, CENTER_SCALE_I64, &radius, &constraints, &rs, &rlo)
                .unwrap_err();
        assert!(
            err_k.contains("Krawczyk contraction failed"),
            "unexpected R4 Krawczyk err: {err_k}"
        );

        // Duplicated box breaks disjointness.
        let mut dup = centers.clone();
        dup[1] = dup[0];
        let err_d = screen_upper_graph(&dup, CENTER_SCALE_I64, &radius, 100_000_000).unwrap_err();
        assert!(
            err_d.contains("not strictly disjoint"),
            "unexpected R4 disjointness err: {err_d}"
        );

        // Relaxed overlap threshold produces triangles (fails triangle-free).
        let relaxed = screen_upper_graph(&centers, CENTER_SCALE_I64, &radius, 5).unwrap();
        assert!(relaxed.triangles > 0);
    }

    #[test]
    fn neg_control_regular_r5_mixed_mutations_fail() {
        let bytes = std::fs::read(regular_zip_path()).expect("read zip");
        let arch = ZipBytesArchive::from_bytes(&bytes).expect("zip");
        let centers = parse_expanded_centers(
            &parse_json(&arch.read_member(CENTERS_MEMBER_PATH).unwrap()).unwrap(),
        )
        .unwrap();
        let rec = parse_json(&arch.read_member(MIXED_RECEIPT_PATH).unwrap()).unwrap();
        let err1 = stage_r5_certify_mixed(&centers, true, false, &rec).unwrap_err();
        assert!(
            err1.contains("R5 uniform 1/20 extension inequality failed"),
            "unexpected R5 coarsen err: {err1}"
        );
        let err2 = stage_r5_certify_mixed(&centers, false, true, &rec).unwrap_err();
        assert!(
            err2.contains("R5 tightened sample modulus lower bound 2/25 failed"),
            "unexpected R5 sample-bound err: {err2}"
        );
    }

    #[test]
    fn neg_control_regular_r6_zero_coord_mutations_fail() {
        let bytes = std::fs::read(regular_zip_path()).expect("read zip");
        let arch = ZipBytesArchive::from_bytes(&bytes).expect("zip");
        let centers = parse_expanded_centers(
            &parse_json(&arch.read_member(CENTERS_MEMBER_PATH).unwrap()).unwrap(),
        )
        .unwrap();
        let rec = parse_json(&arch.read_member(ZERO_COORD_RECEIPT_PATH).unwrap()).unwrap();
        let err1 = stage_r6_verify_zero_coordinate(&centers, true, false, &rec).unwrap_err();
        assert!(
            err1.contains("exclusion failed threshold"),
            "unexpected R6 z12 threshold err: {err1}"
        );
        // Genuine positive radius (places = 50 => rad_int = 10^6 > 0) failing Rouché inequality.
        let err2 = stage_r6_verify_zero_coordinate(&centers, false, true, &rec).unwrap_err();
        assert!(
            err2.contains("R6 Rouché check failed"),
            "unexpected R6 Rouché err: {err2}"
        );
        // Direct guard test: places = 60 underflows rad_int = 10^56 / 10^60 to 0 and fails closed.
        let s = pow10_bigint(56);
        let s2 = &s * &s;
        let roots24 = unit_roots_24_int(&s);
        let target = Z56::from_int(1, &s);
        let err_zero = all_roots_zero_float(&target, 4, 60, &s, &s2, &roots24).unwrap_err();
        assert!(
            err_zero.contains("radius underflowed to zero"),
            "unexpected R6 zero-radius guard err: {err_zero}"
        );

        let mut dropped = centers;
        dropped.remove(4);
        let err3 = stage_r6_verify_zero_coordinate(&dropped, false, false, &rec).unwrap_err();
        assert!(
            err3.contains("matched 0 boxes"),
            "unexpected R6 dropped-box err: {err3}"
        );
    }

    #[test]
    fn neg_control_regular_tampered_archive_fails() {
        let mut bytes = std::fs::read(regular_zip_path()).expect("read zip");
        let mid = bytes.len() / 2;
        bytes[mid] ^= 0x55;
        let err = verify_regular_bytes(&bytes, RegularOptions::default()).unwrap_err();
        assert!(
            err.contains("quaternionic-regular.zip SHA-256 mismatch"),
            "unexpected tampered archive err: {err}"
        );
    }
}
