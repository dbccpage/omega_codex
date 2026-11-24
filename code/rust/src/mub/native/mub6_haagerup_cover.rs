
use num_rational::BigRational;
use num_traits::{ToPrimitive, Zero};
use serde::{Deserialize, Serialize};

use crate::native::exact::d6_exact_curvature_cochain::{ExactVec, D};
use crate::native::exact::mub6_basis_cover::BasisBox;
use crate::native::exact::mub6_cover::EnclosedTriple;
use crate::native::exact::mub6_cover_run::{
    cover_region_prefiltered, gauge_fixed_torus_region, presplit_region, run_cover_parallel_with,
    CoverCertificate, EnclosedTripleF64,
};
use crate::native::campaign::mub6_dita_seed_cover::{narrow_torus_cell, wide_torus_cell};
use crate::native::exact::mub6_f6_chart::f6_family_columns;
use crate::native::campaign::mub6_f6_external_b3::basis_is_exact_chm;
use crate::native::exact::mub6_interval_cover::VectorBox;
use crate::native::exact::mub6_matrix6::Matrix6;
use crate::native::exact::mub6_orbit_exhaustiveness::standard_fourier_f6;
use crate::native::exact::szollosi_triad_solver::{szollosi_dephased_b6, verify_chm};
use engine_kernel::interval::Interval;
use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::rational::ri;

pub use crate::native::exact::mub6_field::inv_sqrt6;
pub use crate::native::exact::mub6_zerorel_variety::{
    verify_triple_pairwise_mu, verify_unnormalized_chm_pair_mu, PairwiseMuPrecheckError,
};

pub fn haagerup_h6_basepoint_point0() -> Matrix6 {
    let b = Cyc24::zeta24(0);
    let c = Cyc24::zeta24(6);
    let e = Cyc24::zeta24(0);
    let f = Cyc24::zeta24(12);
    szollosi_dephased_b6(&b, &c, &e, &f)
        .expect("Szollosi deltoid condition z1 + z2 == 0 holds for point 0")
}

pub fn haagerup_h6_basepoint_point3() -> Matrix6 {
    let b = Cyc24::zeta24(0);
    let c = Cyc24::zeta24(8);
    let e = Cyc24::zeta24(0);
    let f = Cyc24::zeta24(16);
    szollosi_dephased_b6(&b, &c, &e, &f)
        .expect("Szollosi deltoid condition z1 + z2 == 0 holds for point 3")
}

pub fn haagerup_h6_matrix() -> Matrix6 {
    haagerup_h6_basepoint_point0()
}

pub fn haagerup_columns_from_matrix(m: &Matrix6) -> [ExactVec; D] {
    let s = inv_sqrt6();
    std::array::from_fn(|col| {
        let mut v: ExactVec = std::array::from_fn(|_| Cyc24::zero());
        for row in 0..D {
            v[row] = m[row][col].mul(&s);
        }
        v
    })
}

pub fn haagerup_h6_columns() -> [ExactVec; D] {
    haagerup_columns_from_matrix(&haagerup_h6_matrix())
}

pub fn haagerup_h6_is_exact_chm() -> bool {
    let m = haagerup_h6_matrix();
    let rep = verify_chm(&m);
    if !rep.is_chm {
        return false;
    }
    let cols = haagerup_h6_columns();
    basis_is_exact_chm(&cols)
}

pub fn standard_basis_columns() -> [ExactVec; D] {
    std::array::from_fn(|idx| {
        let mut v: ExactVec = std::array::from_fn(|_| Cyc24::zero());
        v[idx] = Cyc24::rat(ri(1));
        v
    })
}

pub fn haagerup_seed_triple_columns() -> Vec<ExactVec> {
    let mut cols = Vec::with_capacity(3 * D);
    cols.extend_from_slice(&standard_basis_columns());
    cols.extend_from_slice(&f6_family_columns(0, 0));
    cols.extend_from_slice(&haagerup_h6_columns());
    cols
}

pub fn haagerup_seed_triple_columns_with_matrix(h: &Matrix6) -> Vec<ExactVec> {
    let mut cols = Vec::with_capacity(3 * D);
    cols.extend_from_slice(&standard_basis_columns());
    cols.extend_from_slice(&f6_family_columns(0, 0));
    cols.extend_from_slice(&haagerup_columns_from_matrix(h));
    cols
}

pub fn haagerup_seed_triple_bases_are_chm() -> bool {
    let cols = haagerup_seed_triple_columns();
    let _b1: [ExactVec; D] = std::array::from_fn(|i| cols[i].clone());
    let b2: [ExactVec; D] = std::array::from_fn(|i| cols[D + i].clone());
    let b3: [ExactVec; D] = std::array::from_fn(|i| cols[2 * D + i].clone());
    basis_is_exact_chm(&b2) && basis_is_exact_chm(&b3)
}

fn refused_haagerup_cover_certificate(label: &str) -> CoverCertificate {
    CoverCertificate {
        region_label: format!("{label}:REFUSED_NON_PAIRWISE_MU_SEED_TRIPLE"),
        certified: 0,
        off_torus: 0,
        uncertified: 1,
        complete: false,
        min_gap: None,
        max_depth_used: 0,
    }
}

pub fn verify_haagerup_seed_triple_pairwise_mu() -> Result<(), PairwiseMuPrecheckError> {
    verify_triple_pairwise_mu(&haagerup_seed_triple_columns())
}

pub fn haagerup_seed_triple_is_pairwise_mu() -> bool {
    verify_haagerup_seed_triple_pairwise_mu().is_ok()
}

pub fn verify_f6_haagerup_transition_mu(h: &Matrix6) -> Result<(), PairwiseMuPrecheckError> {
    verify_unnormalized_chm_pair_mu(&standard_fourier_f6(), h)
}

pub fn try_haagerup_seed_enclosed(
) -> Result<(EnclosedTriple, EnclosedTripleF64), PairwiseMuPrecheckError> {
    let cols = haagerup_seed_triple_columns();
    verify_triple_pairwise_mu(&cols)?;
    Ok((
        EnclosedTriple::from_exact_columns(&cols),
        EnclosedTripleF64::from_exact_columns(&cols),
    ))
}

pub fn haagerup_seed_enclosed() -> (EnclosedTriple, EnclosedTripleF64) {
    let cols = haagerup_seed_triple_columns();
    (
        EnclosedTriple::from_exact_columns(&cols),
        EnclosedTripleF64::from_exact_columns(&cols),
    )
}

pub fn haagerup_seed_neighborhood_enclosed(
    delta: &BigRational,
) -> (EnclosedTriple, EnclosedTripleF64) {
    let cols = haagerup_seed_triple_columns();
    let delta_f = delta.to_f64().unwrap_or(0.0);
    (
        EnclosedTriple::widened_from_exact_columns(&cols, delta),
        EnclosedTripleF64::widened_from_exact_columns(&cols, delta_f),
    )
}

pub fn neighborhood_delta_1_1000() -> BigRational {
    ri(1) / ri(1000)
}

pub fn try_cover_haagerup_region(
    region: VectorBox,
    max_depth: u32,
) -> Result<CoverCertificate, PairwiseMuPrecheckError> {
    let (exact, fast) = try_haagerup_seed_enclosed()?;
    let report = cover_region_prefiltered(&exact, &fast, region, max_depth);
    Ok(report.certificate("haagerup_h6_seed_prefiltered_region"))
}

pub fn cover_haagerup_region(region: VectorBox, max_depth: u32) -> CoverCertificate {
    let label = "haagerup_h6_seed_prefiltered_region";
    let Ok((exact, fast)) = try_haagerup_seed_enclosed() else {
        return refused_haagerup_cover_certificate(label);
    };
    let report = cover_region_prefiltered(&exact, &fast, region, max_depth);
    report.certificate(label)
}

pub fn cover_haagerup_neighborhood_region(
    delta: &BigRational,
    region: VectorBox,
    max_depth: u32,
) -> CoverCertificate {
    let label = format!("haagerup_h6_neigh_delta_{delta}_prefiltered_region");
    if verify_haagerup_seed_triple_pairwise_mu().is_err() {
        return refused_haagerup_cover_certificate(&label);
    }
    let (exact, fast) = haagerup_seed_neighborhood_enclosed(delta);
    let report = cover_region_prefiltered(&exact, &fast, region, max_depth);
    report.certificate(&label)
}

pub fn cover_haagerup_narrow_cell() -> CoverCertificate {
    cover_haagerup_region(narrow_torus_cell(), 24)
}

pub fn cover_haagerup_wide_cell() -> CoverCertificate {
    cover_haagerup_region(wide_torus_cell(), 30)
}

pub fn cover_haagerup_gauge_fixed_chunk(
    presplit_depth: u32,
    chunk_index: usize,
    max_depth: u32,
) -> CoverCertificate {
    let label = format!(
        "haagerup_h6_presplit{presplit_depth}_chunk{chunk_index}_depth{max_depth}"
    );
    let Ok((exact, fast)) = try_haagerup_seed_enclosed() else {
        return refused_haagerup_cover_certificate(&label);
    };
    let chunks = presplit_region(gauge_fixed_torus_region(), presplit_depth);
    let Some(chunk) = chunks.get(chunk_index).cloned() else {
        return CoverCertificate {
            region_label: format!("{label}:CHUNK_INDEX_OUT_OF_RANGE"),
            certified: 0,
            off_torus: 0,
            uncertified: 1,
            complete: false,
            min_gap: None,
            max_depth_used: 0,
        };
    };
    let report = cover_region_prefiltered(&exact, &fast, chunk, max_depth);
    report.certificate(&label)
}

pub fn cover_haagerup_gauge_fixed_cover_parallel(
    presplit_depth: u32,
    max_depth: u32,
    n_threads: usize,
) -> CoverCertificate {
    let label = "haagerup_h6_gauge_fixed_5_torus".to_string();
    let Ok((exact, fast)) = try_haagerup_seed_enclosed() else {
        return refused_haagerup_cover_certificate(&label);
    };
    let report = run_cover_parallel_with(
        &exact,
        &fast,
        gauge_fixed_torus_region(),
        presplit_depth,
        max_depth,
        &label,
        n_threads,
    );
    report.certificate(&label)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ScaledBoxRecord {
    pub index: usize,
    pub num: String,
    pub den: String,
    pub gap: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ScaledComplexMeta {
    pub region_label: String,
    pub box_count: usize,
    pub contiguous: bool,
    pub partition_of: String,
    pub presplit_depth: u32,
    pub certified: usize,
    pub off_torus: usize,
    pub uncertified: usize,
    pub complete: bool,
    pub min_gap: String,
    pub max_depth_used: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ScaledBoxComplexArtifact {
    pub schema_version: String,
    pub authority_effect: String,
    pub firewall: String,
    pub seed_triple_pairwise_mu: bool,
    pub mub_nonexistence_established: bool,
    pub seed: Vec<usize>,
    pub seed_label: String,
    pub region: String,
    pub complex: ScaledComplexMeta,
    pub boxes: Vec<ScaledBoxRecord>,
}

pub fn generate_haagerup_scaled_box_complex(presplit_depth: u32) -> ScaledBoxComplexArtifact {
    let boxes_regions = presplit_region(narrow_torus_cell(), presplit_depth);
    let box_count = boxes_regions.len();

    let Ok((enclosed, _)) = try_haagerup_seed_enclosed() else {
        return ScaledBoxComplexArtifact {
            schema_version: "omega.mub.kernel-reflection-scaled.v1".to_string(),
            authority_effect: "None".to_string(),
            firewall: "seed triple fails pairwise MU; mints no authority".to_string(),
            seed_triple_pairwise_mu: false,
            mub_nonexistence_established: false,
            seed: vec![0, 6, 0, 12],
            seed_label: "haagerup_h6_szollosi_b6_point0".to_string(),
            region: format!("narrow_torus_cell_{box_count}_box_presplit{presplit_depth}_complex (refused: seed triple {{I_6, F_6, H_6}} is not pairwise MU)"),
            complex: ScaledComplexMeta {
                region_label: "haagerup_h6_narrow_cell_presplit6_complex:REFUSED_NON_PAIRWISE_MU_SEED_TRIPLE".to_string(),
                box_count,
                contiguous: true,
                partition_of: "narrow_torus_cell".to_string(),
                presplit_depth,
                certified: 0,
                off_torus: 0,
                uncertified: box_count,
                complete: false,
                min_gap: "0/1".to_string(),
                max_depth_used: 0,
            },
            boxes: Vec::new(),
        };
    };

    let mut records = Vec::with_capacity(box_count);
    let mut min_gap_opt: Option<BigRational> = None;
    let mut uncertified_count = 0usize;

    for (idx, vbox) in boxes_regions.into_iter().enumerate() {
        let gap = enclosed.residual_sq_lower(&vbox);
        if gap <= BigRational::zero() {
            uncertified_count += 1;
            continue;
        }
        if min_gap_opt.as_ref().is_none_or(|cur| &gap < cur) {
            min_gap_opt = Some(gap.clone());
        }

        let num = gap.numer().to_string();
        let den = gap.denom().to_string();
        let gap_str = format!("{num}/{den}");
        records.push(ScaledBoxRecord {
            index: idx,
            num,
            den,
            gap: gap_str,
        });
    }

    let certified_count = records.len();
    let complete =
        uncertified_count == 0 && certified_count == box_count && min_gap_opt.is_some();
    let min_gap_str = match min_gap_opt {
        Some(ref r) => format!("{}/{}", r.numer(), r.denom()),
        None => "0/1".to_string(),
    };

    ScaledBoxComplexArtifact {
        schema_version: "omega.mub.kernel-reflection-scaled.v1".to_string(),
        authority_effect: "None".to_string(),
        firewall: "stated region only; mints no authority".to_string(),
        seed_triple_pairwise_mu: true,
        mub_nonexistence_established: false,
        seed: vec![0, 6, 0, 12],
        seed_label: "haagerup_h6_szollosi_b6_point0".to_string(),
        region: "narrow_torus_cell_64_box_presplit6_complex (stated region; not full 5-torus)"
            .to_string(),
        complex: ScaledComplexMeta {
            region_label: "haagerup_h6_narrow_cell_presplit6_complex".to_string(),
            box_count,
            contiguous: true,
            partition_of: "narrow_torus_cell".to_string(),
            presplit_depth,
            certified: certified_count,
            off_torus: 0,
            uncertified: uncertified_count,
            complete,
            min_gap: min_gap_str,
            max_depth_used: 0,
        },
        boxes: records,
    }
}

pub fn write_haagerup_reflection_artifact(path: &std::path::Path) -> Result<(), String> {
    let artifact = generate_haagerup_scaled_box_complex(6);
    if !artifact.seed_triple_pairwise_mu
        || !artifact.complex.complete
        || artifact.complex.uncertified != 0
    {
        return Err(format!(
            "Refusing to write incomplete or non-pairwise-MU Haagerup artifact: seed_triple_pairwise_mu={} complete={} uncertified={}",
            artifact.seed_triple_pairwise_mu, artifact.complex.complete, artifact.complex.uncertified
        ));
    }
    let json = serde_json::to_string_pretty(&artifact)
        .map_err(|e| format!("Failed to serialize artifact: {e}"))?;
    std::fs::write(path, json).map_err(|e| format!("Failed to write artifact to {path:?}: {e}"))
}

fn smoke_basis_box_col0_near_e0() -> BasisBox {
    let small = Interval::new(ri(-1) / ri(20), ri(1) / ri(20));
    let mut near_e0: VectorBox = std::array::from_fn(|_| small.clone());
    near_e0[0] = Interval::new(ri(9) / ri(10), ri(1) / ri(1));
    near_e0[1] = small;
    let wide = Interval::new(ri(-1) / ri(1), ri(1) / ri(1));
    let wide_col: VectorBox = std::array::from_fn(|_| wide.clone());
    let mut bbox: BasisBox = std::array::from_fn(|_| wide_col.clone());
    bbox[0] = near_e0;
    bbox
}

pub fn haagerup_seed_smoke_vector_gap() -> BigRational {
    let cols = haagerup_seed_triple_columns();
    let enclosed = EnclosedTriple::from_exact_columns(&cols);
    let bbox = smoke_basis_box_col0_near_e0();
    enclosed.residual_sq_lower(&bbox[0])
}

#[derive(Debug, Clone, Serialize)]
pub struct HaagerupCoverStatus {
    pub matrix_name: &'static str,
    pub basepoint_indices: (usize, usize, usize, usize),
    pub is_exact_chm: bool,
    pub individual_bases_are_chm: bool,
    pub triple_is_pairwise_chm: bool,
    pub triple_is_pairwise_mu: bool,
    pub mub_nonexistence_established: bool,
    pub precheck_error: Option<String>,
    pub column_count: usize,
    pub smoke_vector_excluded: bool,
    pub smoke_vector_gap: String,
    pub firewall: &'static str,
}

pub fn haagerup_cover_status() -> HaagerupCoverStatus {
    let is_exact_chm = haagerup_h6_is_exact_chm();
    let individual_bases_are_chm = haagerup_seed_triple_bases_are_chm();
    let precheck = verify_haagerup_seed_triple_pairwise_mu();
    let pairwise_mu = precheck.is_ok();
    let vgap = haagerup_seed_smoke_vector_gap();
    let smoke_vector_excluded = pairwise_mu && (vgap > BigRational::zero());

    HaagerupCoverStatus {
        matrix_name: "Haagerup_H6_Szollosi_Point0",
        basepoint_indices: (0, 6, 0, 12),
        is_exact_chm,
        individual_bases_are_chm,
        triple_is_pairwise_chm: pairwise_mu,
        triple_is_pairwise_mu: pairwise_mu,
        mub_nonexistence_established: false,
        precheck_error: precheck.err().map(|e| e.to_string()),
        column_count: 3 * D,
        smoke_vector_excluded,
        smoke_vector_gap: vgap.to_string(),
        firewall: "exact cyclotomic Cyc24 arithmetic; stated region only; mints no authority",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::campaign::mub6_dita_seed_cover::dita_seed_triple_columns_qa;
    use crate::native::exact::d6_exact_curvature_cochain::canonical_triple_exact;
    use engine_number_theory::rational::rq;

    #[test]
    fn test_haagerup_point0_and_point3_fail_pairwise_mu_with_f6() {
        assert!(haagerup_h6_is_exact_chm());
        assert!(haagerup_seed_triple_bases_are_chm());
        assert!(!haagerup_seed_triple_is_pairwise_mu());

        assert_eq!(
            verify_haagerup_seed_triple_pairwise_mu(),
            Err(PairwiseMuPrecheckError::PairNotMutuallyUnbiased {
                basis_a: 1,
                basis_b: 2,
                col_i: 0,
                col_j: 0,
                observed_overlap_sq: Cyc24::rat(rq(5, 18)),
            })
        );
        assert_eq!(
            verify_f6_haagerup_transition_mu(&haagerup_h6_basepoint_point0()),
            Err(PairwiseMuPrecheckError::UnnormalizedTransitionNotUnbiased {
                row: 0,
                col: 0,
                observed_mod_sq: Cyc24::rat(ri(10)),
            })
        );
        assert_eq!(
            verify_f6_haagerup_transition_mu(&haagerup_h6_basepoint_point3()),
            Err(PairwiseMuPrecheckError::UnnormalizedTransitionNotUnbiased {
                row: 0,
                col: 0,
                observed_mod_sq: Cyc24::rat(ri(12)),
            })
        );
    }

    #[test]
    fn test_haagerup_status_and_cover_fail_closed_while_genuine_triples_pass() {
        let status = haagerup_cover_status();
        assert!(status.is_exact_chm);
        assert!(status.individual_bases_are_chm);
        assert!(!status.triple_is_pairwise_chm);
        assert!(!status.triple_is_pairwise_mu);
        assert!(!status.smoke_vector_excluded);
        assert!(!status.mub_nonexistence_established);
        assert!(status.precheck_error.is_some());

        let cert = cover_haagerup_narrow_cell();
        assert!(!cert.complete);
        assert_eq!(cert.certified, 0);
        assert!(cert.uncertified > 0);

        let complex = generate_haagerup_scaled_box_complex(6);
        assert!(!complex.seed_triple_pairwise_mu);
        assert!(!complex.mub_nonexistence_established);
        assert!(!complex.complex.complete);
        assert!(complex.boxes.is_empty());

        let tmp_path = std::env::temp_dir().join("omega_mub_refused_haagerup_artifact.json");
        assert!(write_haagerup_reflection_artifact(&tmp_path).is_err());

        // Positive controls: T_0 and Dita seed (0, 8) pass verify_triple_pairwise_mu.
        assert!(verify_triple_pairwise_mu(&canonical_triple_exact()).is_ok());
        assert!(verify_triple_pairwise_mu(&dita_seed_triple_columns_qa(0, 8, 1)).is_ok());
    }
}
