//! Comprehensive falsifying regression and exact-invariant suite for `omega_mub`
//! audit remediations (Milestone M3, Features F6 & F7).
//!
//! AuthorityEffect: None.
//! Verifies on terms of exact `Q(zeta_24)` and `BigRational` arithmetic that:
//! 1. `verify_mub_crate_invariants()` and its 6 exact helpers hold without tautologies,
//!    and `code/rust/src/mub/mod.rs` remains a distinct non-root mirror of `lib.rs`.
//! 2. `mub6_fourier_landing_verifier` evaluates genuine `6x6` `Cyc24` matrices and rejects
//!    scaled entries, unimodular non-Hadamard matrices, and Hadamard matrices outside the
//!    sixth-root cross-ratio locus.
//! 3. Pure-irrational nonzero `Cyc24` witnesses with `.a[0] == 0` (`sqrt(2)`, `sqrt(3)`,
//!    `sqrt(6)`, `zeta_24 - zeta_24^11`, `i*sqrt(2)`, Pell convergent `577 - 408*sqrt(2)`)
//!    and zero-`a[0]` MUB/Conjecture-2/transition defects are separated strictly from `0`
//!    in `mub6_zerorel_variety`, `mub6_smale_sentry`, `mub6_g1_variety`, and `szollosi_triad_solver`.
//! 4. Pairwise-MU prechecks reject non-MU triples (`{I_6, F_6, S_6}` and `{I_6, F_6, H_6}`)
//!    and accept `T_0` and all 6 genuine Diţă seed triples.
//! 5. `mub6_rectangular_exclusion_solver`, `mub6_orbit_exhaustiveness`, `mub6_grand_synthesis`,
//!    `mub6_sporadic_chm_solver`, `mub6_tao_obstruction_solver`, and all `mub6_constants`
//!    (`37249/90000`, `85/9`) consumers enforce `unverified_fixture_premise == true` and
//!    `mub_nonexistence_established == false`, never certifying `triad_gap == 0` boxes via
//!    `37249/90000` and never emitting `f64` `atan2` strings.

use std::path::PathBuf;

use engine_number_theory::cyclotomic::Cyc24;
use engine_number_theory::rational::{ri, rq};
use num_rational::BigRational;
use num_traits::Zero;

use omega_mub::native::campaign::mub6_dita_seed_cover::{
    all_genuine_dita_seeds, dita_seed_triple_columns_qa, dita_seed_triple_is_pairwise_mu,
    resolve_genuine_dita_qa,
};
use omega_mub::native::exact::d6_exact_curvature_cochain::{canonical_triple_exact, ExactVec, D};
use omega_mub::native::exact::mub6_collar_boundary::certify_collar_boundary_overlap;
use omega_mub::native::exact::mub6_collar_cover::{
    build_uniform_dyadic_tree, generate_collar_cover_report,
};
use omega_mub::native::exact::mub6_constants::{
    delta_certified, fixture_premise_metadata, MUB_NONEXISTENCE_ESTABLISHED,
    UNVERIFIED_FIXTURE_PREMISE,
};
use omega_mub::native::exact::mub6_continuous_chaining::{
    build_multi_anchor_covering, verify_curvature_wall_propagation, verify_empty_zerorel_variety,
    ContinuousChainingPath, KarlssonBoundaryConnection,
};
use omega_mub::native::exact::mub6_continuous_homotopy_solver::run_continuous_boundary_homotopy_solver;
use omega_mub::native::exact::mub6_continuous_manifold_residue::{
    seed_coordinate_ivals, solve_continuous_manifold_residue, ContinuousManifoldContext,
    DitaContinuousParameterBox,
};
use omega_mub::native::exact::mub6_cyclotomic_enclosure::SqrtBox;
use omega_mub::native::exact::mub6_deltoid_cusp::{
    solve_desingularized_cusp_bisection, BisectionSolverConfig, DeltoidCusp,
};
use omega_mub::native::exact::mub6_field::inv_sqrt6;
use omega_mub::native::exact::mub6_fourier_landing_verifier::{
    apply_diagonal_phase_gauge, unscaled_f6_family_matrix, verify_fourier_landing,
    verify_fourier_landing_matrix, LEFT_GAUGE_EXPS, RIGHT_GAUGE_EXPS,
};
use omega_mub::native::exact::mub6_frame_potential::solve_frame_potential_certificate;
use omega_mub::native::exact::mub6_g1_variety::{
    certify_matolcsi_conjecture2_g1, check_triad_compatibility,
    evaluate_matolcsi_conjecture2_matrix, verify_cross_orbit_triad_circulation, CrossOrbitTriad,
};
use omega_mub::native::exact::mub6_gap_propagation::{
    generate_target4_receipt, LipschitzParameters,
};
use omega_mub::native::exact::mub6_global_cover::build_canonical_global_atlas;
use omega_mub::native::exact::mub6_global_gluing::evaluate_target_b2_global_gluing;
use omega_mub::native::exact::mub6_grand_synthesis::{
    canonical_global_partition_tree, certify_grand_synthesis, evaluate_grand_synthesis,
    GrandSynthesisError, SynthesisCandidate,
};
use omega_mub::native::exact::mub6_haagerup::{
    certify_haagerup_cycle_circulation, certify_haagerup_full_orbit, extract_cross_ratio_exponents,
    haagerup_h6_matrix, verify_orbit_isolation_f6, CrossRatioSpectrum as HaagerupSpectrum,
};
use omega_mub::native::exact::mub6_haagerup_cover::{
    cover_haagerup_narrow_cell, generate_haagerup_scaled_box_complex, haagerup_cover_status,
    haagerup_h6_basepoint_point0, haagerup_h6_basepoint_point3, haagerup_seed_triple_is_pairwise_mu,
    verify_f6_haagerup_transition_mu, verify_haagerup_seed_triple_pairwise_mu,
    write_haagerup_reflection_artifact,
};
use omega_mub::native::exact::mub6_karlsson_volume_cover::{
    solve_karlsson_volume_cover, KarlssonVolumeContext, KarlssonVolumeParameterBox,
};
use omega_mub::native::exact::mub6_manifold_integration::evaluate_target_b3_manifold_integration;
use omega_mub::native::exact::mub6_matolcsi_weiner_conj2::{
    canonical_non_hadamard_two_circulant_witness, evaluate_g_h, gamma1_permutations,
    verify_conjecture2_single,
};
use omega_mub::native::exact::mub6_matrix6::{
    evaluate_all_225_cross_ratios, matrix_identity, matrix_zero, Matrix6,
};
use omega_mub::native::exact::mub6_normalized_triples::is_unscaled_hadamard;
use omega_mub::native::exact::mub6_orbit_exhaustiveness::{
    canonical_catalog_candidates, certify_catalog_exhaustiveness, classify_orbit,
    standard_fourier_f6, OrbitClass,
};
use omega_mub::native::exact::mub6_rectangular_exclusion_solver::verify_rectangular_exclusion;
use omega_mub::native::exact::mub6_smale_sentry::{
    eval_108_mub_relation_enclosures, eval_108_mub_relations, eval_single_mub_defect_cyc,
    eval_single_mub_relation, eval_single_mub_relation_enclosure,
};
use omega_mub::native::exact::mub6_sporadic_chm_solver::solve_and_certify_sporadic_chm_exhaustion;
use omega_mub::native::exact::mub6_szollosi_deltoid_cover::{
    solve_szollosi_deltoid_cover, SzollosiDeltoidContext, SzollosiDeltoidParameterBox,
};
use omega_mub::native::exact::mub6_tao_chart::{
    extract_cross_ratio_exponents as tao_extract_exponents, tao_s6_matrix,
};
use omega_mub::native::exact::mub6_tao_cover::{
    build_kernel_reflection_tao_s6_complex, cover_tao_narrow_cell, narrow_torus_cell,
    tao_seed_smoke_check, tao_seed_triple_is_pairwise_mu, try_cover_triple_region,
    verify_f6_tao_transition_mu, verify_tao_seed_triple_pairwise_mu,
    write_kernel_reflection_tao_s6_artifact, PairwiseMuPrecheckError,
};
use omega_mub::native::exact::mub6_tao_obstruction_solver::verify_tao_obstruction;
use omega_mub::native::exact::mub6_zerorel_variety::{
    dita_representative_triple, enclose_real_cyc24_nonzero_separated, eval_zerorel_defect_cyc,
    eval_zerorel_residual, eval_zerorel_residual_enclosure, matrix_to_basis, standard_basis,
    szollosi_representative_triple, tao_representative_triple, validate_mu_triple,
    verify_triple_pairwise_mu, BasisCyc, MuTripleCyc, RelIndex,
};
use omega_mub::native::exact::szollosi_triad_solver::{
    check_hadamard_transition, szollosi_dephased_b6, try_check_hadamard_transition,
};
use omega_mub::{
    verify_f6_and_chirped_f6_unbiasedness, verify_fourier_landing_invariants,
    verify_matolcsi_conjecture2_witnesses, verify_mub_crate_invariants,
    verify_quartet_frame_potential_defect, verify_six_dita_seed_triples,
    verify_tao_s6_cross_ratio_spectrum,
};

#[test]
fn test_f6_crate_invariants_and_mod_rs_non_identical_parity() {
    assert_eq!(verify_mub_crate_invariants(), Ok(()));
    assert_eq!(verify_six_dita_seed_triples(), Ok(()));
    assert_eq!(verify_f6_and_chirped_f6_unbiasedness(), Ok(()));
    assert_eq!(verify_quartet_frame_potential_defect(), Ok(()));
    assert_eq!(verify_matolcsi_conjecture2_witnesses(), Ok(()));
    assert_eq!(verify_tao_s6_cross_ratio_spectrum(), Ok(()));
    assert_eq!(verify_fourier_landing_invariants(), Ok(()));

    for (dx, dy) in [(0, 8), (0, 16), (8, 0), (8, 8), (16, 0), (16, 16)] {
        assert!(dita_seed_triple_is_pairwise_mu(dx, dy));
    }
    assert!(resolve_genuine_dita_qa(0, 0).is_err());
    assert!(verify_triple_pairwise_mu(&dita_seed_triple_columns_qa(0, 8, 2)).is_err());
    assert!(verify_triple_pairwise_mu(&dita_seed_triple_columns_qa(1, 5, 1)).is_err());

    let fp_cert = solve_frame_potential_certificate();
    assert!(fp_cert.verified_sound);
    assert_eq!(fp_cert.computed_frame_potential, "45");
    assert_eq!(fp_cert.ideal_frame_potential, "36");
    assert_eq!(fp_cert.frame_potential_defect, "9");
    assert!(!fp_cert.mub_nonexistence_established);

    let s6 = tao_s6_matrix();
    let nine = Cyc24::rat(ri(9));
    for gamma in gamma1_permutations() {
        assert_eq!(evaluate_g_h(&s6, &gamma), nine);
    }

    let witness = canonical_non_hadamard_two_circulant_witness();
    assert!(!is_unscaled_hadamard(&witness));
    assert!(verify_conjecture2_single("owe_4726_witness", &witness).conjecture_2_holds);

    let mub_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lib_src = std::fs::read_to_string(mub_dir.join("lib.rs")).expect("read lib.rs");
    let mod_src = std::fs::read_to_string(mub_dir.join("mod.rs")).expect("read mod.rs");
    assert_ne!(
        lib_src, mod_src,
        "mod.rs must carry a distinct module doc header so lib.rs and mod.rs are never byte-identical"
    );
    assert!(mod_src.contains("pub mod dita_torus_replay;"));
    assert!(!lib_src.contains("Ratio::new(1, 6)"));
    assert!(!mod_src.contains("Ratio::new(1, 6)"));
    assert!(!lib_src.contains("verify_rectangular_exclusion"));
    assert!(!mod_src.contains("verify_rectangular_exclusion"));
}

#[test]
fn test_f6_fourier_landing_and_rectangular_fixture_honesty() {
    let receipt = verify_fourier_landing();
    assert_eq!(receipt.status, "PASS");
    assert!(receipt.standard_f6_verified);
    assert!(receipt.sixth_root_landing_verified);
    assert!(receipt.gauge_invariance_certified);
    assert_eq!(receipt.constituent_triples_checked, 6);
    assert!(!receipt.mub_nonexistence_established);

    let f6 = standard_fourier_f6();
    let gauged = apply_diagonal_phase_gauge(&f6, &LEFT_GAUGE_EXPS, &RIGHT_GAUGE_EXPS);
    assert_eq!(
        evaluate_all_225_cross_ratios(&gauged),
        evaluate_all_225_cross_ratios(&f6)
    );

    let mut scaled = f6.clone();
    scaled[0][0] = Cyc24::rat(ri(2));
    let rep_scaled = verify_fourier_landing_matrix(&scaled);
    assert!(!rep_scaled.hadamard_verified);
    assert!(!rep_scaled.unimodular_cross_ratios);
    assert!(!rep_scaled.is_valid_fourier_landing);

    let j6: Matrix6 = std::array::from_fn(|_| std::array::from_fn(|_| Cyc24::one()));
    let rep_j6 = verify_fourier_landing_matrix(&j6);
    assert!(rep_j6.sixth_root_landing_verified);
    assert!(!rep_j6.hadamard_verified);
    assert!(!rep_j6.is_valid_fourier_landing);

    let mut flipped = f6;
    flipped[1][1] = Cyc24::one();
    let rep_flipped = verify_fourier_landing_matrix(&flipped);
    assert!(!rep_flipped.hadamard_verified);
    assert!(!rep_flipped.is_valid_fourier_landing);

    let deformed = unscaled_f6_family_matrix(3, 7);
    let rep_deformed = verify_fourier_landing_matrix(&deformed);
    assert!(rep_deformed.hadamard_verified);
    assert!(rep_deformed.unimodular_cross_ratios);
    assert!(!rep_deformed.sixth_root_landing_verified);
    assert!(!rep_deformed.is_valid_fourier_landing);

    let rect = verify_rectangular_exclusion();
    assert!(rect.synthetic_fixture_only);
    assert!(rect.unverified_fixture_premise);
    assert!(!rect.mub_nonexistence_established);
    assert_eq!(rect.evaluated_equations, 32);
    assert_eq!(rect.unevaluated_synthetic_equations, 586);
}

#[test]
fn test_cyc24_pure_irrational_elements_have_zero_a0_and_nonzero_norms() {
    let sqrt2 = Cyc24::sqrt2();
    let sqrt3 = Cyc24::sqrt3();
    let sqrt6 = sqrt2.mul(&sqrt3);
    let two_cos_pi_12 = Cyc24::zeta24(1).sub(&Cyc24::zeta24(11));
    let imag_sqrt2 = Cyc24::zeta24(6).mul(&sqrt2);

    for z in [&sqrt2, &sqrt3, &sqrt6, &two_cos_pi_12, &imag_sqrt2] {
        assert!(z.a[0].is_zero(), "witness must have rational part a[0] == 0");
        assert!(!z.is_zero(), "witness must be nonzero across 8 Cyc24 coords");
    }

    let tol = rq(1, 1_000_000);
    for z in [&sqrt2, &sqrt3, &sqrt6, &two_cos_pi_12] {
        let iv = enclose_real_cyc24_nonzero_separated(z, &tol).expect("real Cyc24 enclosure");
        assert!(*iv.lo() > BigRational::zero());
        assert!(iv.diam() <= tol);

        let neg_iv = enclose_real_cyc24_nonzero_separated(&z.neg(), &tol).expect("neg enclosure");
        assert!(*neg_iv.hi() < BigRational::zero());
    }

    // Purely imaginary i*sqrt(2) is rejected as non-real, while its squared modulus == 2.
    assert!(enclose_real_cyc24_nonzero_separated(&imag_sqrt2, &tol).is_err());
    assert_eq!(imag_sqrt2.mul(&imag_sqrt2.conj()), Cyc24::rat(ri(2)));

    // Tight Pell convergent 577 - 408*sqrt(2) > 0 (~8.66e-4).
    let pell = Cyc24::rat(ri(577)).sub(&Cyc24::rat(ri(408)).mul(&sqrt2));
    let pell_iv = enclose_real_cyc24_nonzero_separated(&pell, &rq(1, 10_000_000)).unwrap();
    assert!(*pell_iv.lo() > BigRational::zero());
}

#[test]
fn test_zerorel_and_smale_sentry_reject_zero_a0_irrational_defects() {
    let t0_cols = canonical_triple_exact();
    let triple = MuTripleCyc {
        b0: std::array::from_fn(|i| t0_cols[i].clone()),
        b1: std::array::from_fn(|i| t0_cols[D + i].clone()),
        b2: std::array::from_fn(|i| t0_cols[2 * D + i].clone()),
    };
    assert!(validate_mu_triple(&triple).is_ok());

    // 1. Exact CHM H_adv = diag(1, 1, zeta_24^3, zeta_24^21, zeta_24^6, zeta_24^18) * F_6:
    // overlap squared with v_0 = (1,...,1)/sqrt(6) is 1/6 + sqrt(2)/9, so defect = +sqrt(2)/9 (`a[0] == 0`).
    let diag_exps = [0_i32, 0, 3, 21, 6, 18];
    let f6 = standard_fourier_f6();
    let h_adv: Matrix6 = std::array::from_fn(|r| {
        let phase = Cyc24::zeta24(diag_exps[r]);
        std::array::from_fn(|c| phase.mul(&f6[r][c]))
    });
    assert!(is_unscaled_hadamard(&h_adv));
    let cand_u_adv = matrix_to_basis(&h_adv, &inv_sqrt6());

    let rel_b1_00 = RelIndex {
        basis: 1,
        row: 0,
        col: 0,
    };
    let defect_cyc = eval_zerorel_defect_cyc(&triple, &cand_u_adv, rel_b1_00);
    assert!(defect_cyc.a[0].is_zero());
    assert!(!defect_cyc.is_zero());

    let zr_res = eval_zerorel_residual(&triple, &cand_u_adv, rel_b1_00);
    let zr_iv = eval_zerorel_residual_enclosure(&triple, &cand_u_adv, rel_b1_00);
    assert!(zr_res > rq(157_134, 1_000_000));
    assert!(*zr_iv.lo() > rq(157_134, 1_000_000));

    let sentry_single = eval_single_mub_relation(&triple.b1[0], &cand_u_adv[0]);
    let sentry_iv = eval_single_mub_relation_enclosure(&triple.b1[0], &cand_u_adv[0]);
    assert_eq!(sentry_single, zr_res);
    assert!(*sentry_iv.lo() > rq(157_134, 1_000_000));

    let sentry_108 = eval_108_mub_relations(&triple, &cand_u_adv);
    let sentry_108_iv = eval_108_mub_relation_enclosures(&triple, &cand_u_adv);
    assert_eq!(sentry_108.len(), 108);
    assert_eq!(sentry_108_iv.len(), 108);
    let found_res = sentry_108
        .iter()
        .find(|(idx, _)| idx.basis == 1 && idx.row == 0 && idx.col == 0)
        .map(|(_, r)| r.clone())
        .unwrap();
    assert_eq!(found_res, sentry_single);

    // 2. Orthonormal basis cand_u_pm with signed irrational defects +-sqrt(3)/12 (`a[0] == 0`).
    let inv_sqrt2 = Cyc24::sqrt2().mul(&Cyc24::rat(rq(1, 2)));
    let z2 = Cyc24::zeta24(2);
    let cand_u_pm: BasisCyc = std::array::from_fn(|col| {
        let mut v: ExactVec = std::array::from_fn(|_| Cyc24::zero());
        if col == 0 {
            v[0] = inv_sqrt2.clone();
            v[1] = z2.mul(&inv_sqrt2);
        } else if col == 1 {
            v[0] = inv_sqrt2.clone();
            v[1] = z2.mul(&inv_sqrt2).neg();
        } else {
            v[col] = Cyc24::one();
        }
        v
    });
    let def_pos = eval_single_mub_defect_cyc(&triple.b1[0], &cand_u_pm[0]);
    let def_neg = eval_single_mub_defect_cyc(&triple.b1[0], &cand_u_pm[1]);
    assert!(def_pos.a[0].is_zero() && !def_pos.is_zero());
    assert!(def_neg.a[0].is_zero() && !def_neg.is_zero());

    let res_pos = eval_zerorel_residual(
        &triple,
        &cand_u_pm,
        RelIndex {
            basis: 1,
            row: 0,
            col: 0,
        },
    );
    let res_neg = eval_zerorel_residual(
        &triple,
        &cand_u_pm,
        RelIndex {
            basis: 1,
            row: 0,
            col: 1,
        },
    );
    assert!(res_pos > rq(144_337, 1_000_000));
    assert!(res_neg < rq(-144_337, 1_000_000));
    assert_eq!(
        eval_single_mub_relation(&triple.b1[0], &cand_u_pm[0]),
        res_pos
    );
    assert_eq!(
        eval_single_mub_relation(&triple.b1[0], &cand_u_pm[1]),
        res_neg
    );
}

#[test]
fn test_g1_variety_conjecture2_irrational_enclosure_and_circulation_quarantine() {
    let h_uni: Matrix6 =
        std::array::from_fn(|j| std::array::from_fn(|k| Cyc24::zeta24((j * k) as i32)));
    let rep_uni = evaluate_matolcsi_conjecture2_matrix("H_uni", &h_uni);
    // True max |G_H(gamma_1)|^2 = 8 + 3*sqrt(2) + 4*sqrt(3) + 5*sqrt(6) > 29 (not 8/1).
    let max_g1: BigRational = rep_uni.max_g1_mod_sq_rat.parse().unwrap();
    let max_g2_prod: BigRational = rep_uni.max_g2_prod_mod_sq_rat.parse().unwrap();
    assert!(max_g1 > ri(29));
    // True max |G_H(gamma_2)|^2 * |G_H*(gamma_2)|^2 = (2 + sqrt(2))^2 = 6 + 4*sqrt(2) > 11 (not 4/1).
    assert!(max_g2_prod > ri(11));

    let rep_tao = evaluate_matolcsi_conjecture2_matrix("Tao_S6", &tao_s6_matrix());
    assert_eq!(rep_tao.max_g1_mod_sq_rat, "9/1");
    assert_eq!(rep_tao.max_g2_prod_mod_sq_rat, "1296/1");

    let f6 = standard_fourier_f6();
    let chirped: Matrix6 = std::array::from_fn(|j| {
        std::array::from_fn(|k| Cyc24::zeta24(((2 * j * j + 4 * j * k) % 24) as i32))
    });
    assert!(check_triad_compatibility(&f6, &chirped).is_compatible);

    for triad in [
        CrossOrbitTriad::TaoSzollosi,
        CrossOrbitTriad::TaoTao,
        CrossOrbitTriad::SzollosiSzollosi,
        CrossOrbitTriad::HaagerupTao,
    ] {
        let circ = verify_cross_orbit_triad_circulation(triad);
        assert!(circ.unverified_fixture_premise);
        assert!(!circ.mub_nonexistence_established);
        assert!(!circ.is_obstructed);
        assert!(!circ.duality_gap_zero);
    }

    let g1_receipt = certify_matolcsi_conjecture2_g1().expect("g1 receipt");
    assert!(g1_receipt.unverified_fixture_premise);
    assert!(!g1_receipt.mub_nonexistence_established);
}

#[test]
fn test_szollosi_transition_never_reports_zero_delta_on_irrational_violation() {
    let f6 = standard_fourier_f6();
    let diag_exps = [0_i32, 0, 3, 21, 6, 18];
    let h_adv: Matrix6 = std::array::from_fn(|r| {
        let phase = Cyc24::zeta24(diag_exps[r]);
        std::array::from_fn(|c| phase.mul(&f6[r][c]))
    });

    let rep = check_hadamard_transition(&f6, &h_adv);
    let rep_try = try_check_hadamard_transition(&f6, &h_adv).expect("transition report");
    assert!(!rep.is_mutually_unbiased);
    assert_eq!(rep.violation_count, rep_try.violation_count);
    assert!(rep.sample_violations.iter().all(|v| v.delta_from_six != "0/1"));
    let v00 = rep
        .sample_violations
        .iter()
        .find(|v| v.row == 0 && v.col == 0)
        .unwrap();
    let delta_00: BigRational = v00.delta_from_six.parse().unwrap();
    assert!(delta_00 > rq(565_685, 100_000));

    let rep_s6_h6 = check_hadamard_transition(&tao_s6_matrix(), &haagerup_h6_matrix());
    let min_r: BigRational = rep_s6_h6.min_entry_mod_sq_rat.parse().unwrap();
    let max_r: BigRational = rep_s6_h6.max_entry_mod_sq_rat.parse().unwrap();
    assert!(min_r < ri(1));
    assert!(max_r > ri(20));
}

#[test]
fn test_tao_and_haagerup_covers_enforce_pairwise_mu_prechecks() {
    // 1. Tao seed triple {I_6, F_6, S_6} shares col 0: |(F_6* S_6)_{00}|^2 = 36 != 6.
    assert!(!tao_seed_triple_is_pairwise_mu());
    assert_eq!(
        verify_tao_seed_triple_pairwise_mu(),
        Err(PairwiseMuPrecheckError::PairNotMutuallyUnbiased {
            basis_a: 1,
            basis_b: 2,
            col_i: 0,
            col_j: 0,
            observed_overlap_sq: Cyc24::one(),
        })
    );
    assert_eq!(
        verify_f6_tao_transition_mu(),
        Err(PairwiseMuPrecheckError::UnnormalizedTransitionNotUnbiased {
            row: 0,
            col: 0,
            observed_mod_sq: Cyc24::rat(ri(36)),
        })
    );
    assert_eq!(tao_seed_smoke_check(), (false, None));
    assert!(!cover_tao_narrow_cell(24).complete);
    let tao_complex = build_kernel_reflection_tao_s6_complex(6);
    assert!(!tao_complex.seed_triple_pairwise_mu);
    assert!(!tao_complex.mub_nonexistence_established);
    assert!(!tao_complex.complex.complete);
    assert!(write_kernel_reflection_tao_s6_artifact(6).is_err());

    // 2. Haagerup seed triple {I_6, F_6, H_6}: |(F_6* H_6)_{00}|^2 = 10 (point0) and 9 (point3).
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
    let h_status = haagerup_cover_status();
    assert!(h_status.individual_bases_are_chm);
    assert!(!h_status.triple_is_pairwise_chm);
    assert!(!h_status.triple_is_pairwise_mu);
    assert!(!h_status.smoke_vector_excluded);
    assert!(!h_status.mub_nonexistence_established);
    assert!(!cover_haagerup_narrow_cell().complete);
    assert!(!generate_haagerup_scaled_box_complex(6).complex.complete);
    let tmp_refused = std::env::temp_dir().join("omega_mub_audit_refused_haagerup.json");
    assert!(write_haagerup_reflection_artifact(&tmp_refused).is_err());

    // Historical non-MU representative fixtures in mub6_zerorel_variety are also rejected.
    assert!(validate_mu_triple(&dita_representative_triple()).is_err());
    assert!(validate_mu_triple(&tao_representative_triple()).is_err());
    assert!(validate_mu_triple(&szollosi_representative_triple()).is_err());

    // 3. Genuine MU triples (canonical T_0 and all 6 Dita seeds) pass verify_triple_pairwise_mu.
    let t0 = canonical_triple_exact();
    assert!(verify_triple_pairwise_mu(&t0).is_ok());
    assert!(
        try_cover_triple_region(&t0, narrow_torus_cell(), 8, "t0_narrow")
            .unwrap()
            .complete
    );
    for (dx, dy, qa) in all_genuine_dita_seeds() {
        let cols = dita_seed_triple_columns_qa(dx, dy, qa);
        assert!(verify_triple_pairwise_mu(&cols).is_ok());
    }
}

#[test]
fn test_orbit_exhaustiveness_and_grand_synthesis_reject_non_hadamard_and_unclassified_inputs() {
    let j6: Matrix6 = std::array::from_fn(|_| std::array::from_fn(|_| Cyc24::one()));
    let z6 = matrix_zero();
    let i6 = matrix_identity();
    let non_chm_2circ = canonical_non_hadamard_two_circulant_witness();

    for m in [&j6, &z6, &i6, &non_chm_2circ] {
        assert_eq!(classify_orbit(m), OrbitClass::NonHadamard);
    }

    // Build an exact 6x6 CHM outside Fourier/Tao/Haagerup and permute rows (1 <-> 3)
    // so it breaks the unpermuted 2-circulant Szollosi block layout -> UnclassifiedHadamard.
    let w0 = Cyc24::one();
    let w1 = Cyc24::zeta24(8);
    let b6_deltoid = szollosi_dephased_b6(&w0, &w1, &w1, &w0).expect("valid Szollosi B6");
    assert!(matches!(
        classify_orbit(&b6_deltoid),
        OrbitClass::Szollosi { .. }
    ));
    let mut row_swapped_chm = b6_deltoid.clone();
    row_swapped_chm.swap(1, 3);
    assert!(is_unscaled_hadamard(&row_swapped_chm));
    assert_eq!(
        classify_orbit(&row_swapped_chm),
        OrbitClass::UnclassifiedHadamard
    );

    let catalog = canonical_catalog_candidates();
    let cat_rep = certify_catalog_exhaustiveness(&catalog);
    assert!(cat_rep.sampled_catalog_all_matched);
    assert!(!cat_rep.is_exhaustive);
    assert!(cat_rep.unverified_fixture_premise);
    assert!(!cat_rep.mub_nonexistence_established);

    let tree = canonical_global_partition_tree();
    assert!(matches!(
        evaluate_grand_synthesis(&SynthesisCandidate::Matrix(j6), &tree),
        Err(GrandSynthesisError::InvalidCandidateMatrix(_))
    ));
    assert!(matches!(
        evaluate_grand_synthesis(&SynthesisCandidate::Matrix(z6), &tree),
        Err(GrandSynthesisError::InvalidCandidateMatrix(_))
    ));
    assert_eq!(
        evaluate_grand_synthesis(&SynthesisCandidate::Matrix(row_swapped_chm), &tree),
        Err(GrandSynthesisError::UnclassifiedCandidateMatrix)
    );

    let gs_receipt = certify_grand_synthesis().expect("grand synthesis receipt");
    assert!(gs_receipt.unverified_fixture_premise);
    assert!(!gs_receipt.mub_nonexistence_established);
    assert!(!gs_receipt.certified);
    assert!(!gs_receipt.f6_evaluation.no_fourth_basis);
    assert!(!gs_receipt.f6_evaluation.margin_validated);
    assert!(!gs_receipt.circulation_receipt.certified);
}

#[test]
fn test_all_mub6_constants_consumers_quarantine_unverified_premises_and_zero_float_covers() {
    assert!(UNVERIFIED_FIXTURE_PREMISE);
    assert!(!MUB_NONEXISTENCE_ESTABLISHED);
    let meta = fixture_premise_metadata();
    assert!(meta.unverified_fixture_premise && !meta.mub_nonexistence_established);

    // 1. Global cover, global gluing, and manifold integration.
    let atlas = build_canonical_global_atlas();
    let atlas_receipt = atlas.certify_global_atlas(30000).expect("global atlas");
    assert!(atlas_receipt.unverified_fixture_premise);
    assert!(!atlas_receipt.mub_nonexistence_established);
    assert!(!atlas_receipt.certified);
    assert!(atlas_receipt
        .composite_loop_receipts
        .iter()
        .all(|r| !r.certified && r.unverified_fixture_premise));

    let gluing_rep = evaluate_target_b2_global_gluing().expect("global gluing");
    assert!(gluing_rep.unverified_fixture_premise);
    assert!(!gluing_rep.mub_nonexistence_established);
    assert!(!gluing_rep.circulation_obstruction_verified);
    assert!(!gluing_rep.global_cross_section_obstructed);
    assert!(!gluing_rep.no_complete_mub6);

    let b3_rep = evaluate_target_b3_manifold_integration().expect("manifold integration");
    assert!(b3_rep.unverified_fixture_premise);
    assert!(!b3_rep.mub_nonexistence_established);
    assert!(!b3_rep.discrete_28_cells_obstructed);
    assert!(!b3_rep.continuous_chaining_obstructed);
    assert!(!b3_rep.loop_circulation_obstructed);
    assert!(!b3_rep.master_unified_obstruction_verified);
    assert!(!b3_rep.moduli_covering_closure);
    assert!(!b3_rep.no_complete_mub6);

    // 2. Collar boundary, collar cover, gap propagation, chaining, homotopy, cusp, Haagerup.
    let collar_bdry = certify_collar_boundary_overlap(2, 2, 90000).expect("collar boundary");
    assert!(collar_bdry.unverified_fixture_premise);
    assert!(!collar_bdry.mub_nonexistence_established);
    assert!(!collar_bdry.overlap_region_certified);
    assert!(!collar_bdry.verified);

    let collar_cov = generate_collar_cover_report(&build_uniform_dyadic_tree(4));
    assert!(collar_cov.unverified_fixture_premise);
    assert!(!collar_cov.mub_nonexistence_established);
    assert!(!collar_cov.certified);
    assert!(collar_cov.certificates.iter().all(|c| !c.certified));

    assert!(LipschitzParameters::new(
        omega_mub::native::exact::mub6_constants::base_gap(),
        omega_mub::native::exact::mub6_constants::lipschitz_bound(),
        rq(1, 20),
    )
    .is_err());
    let gap_params = LipschitzParameters::new(
        omega_mub::native::exact::mub6_constants::base_gap(),
        omega_mub::native::exact::mub6_constants::lipschitz_bound(),
        rq(1, 24),
    )
    .expect("valid LipschitzParameters with mesh_step 1/24 < 37249/850000");
    let gap_rep = generate_target4_receipt(&gap_params, 12).expect("gap propagation");
    assert!(gap_rep.unverified_fixture_premise);
    assert!(!gap_rep.mub_nonexistence_established);
    assert!(!gap_rep.verified);

    let ma_cover = build_multi_anchor_covering(250, &delta_certified()).expect("multi anchor");
    let ma_audit = ma_cover.audit().expect("multi anchor audit");
    assert!(ma_audit.unverified_fixture_premise);
    assert!(!ma_audit.mub_nonexistence_established);
    assert!(!ma_audit.verified);

    let mut path = ContinuousChainingPath::generate_canonical().expect("canonical chaining path");
    let cov_cert = path.verify_coverage().expect("verify coverage");
    assert!(cov_cert.unverified_fixture_premise);
    assert!(!cov_cert.all_nodes_certified);
    let wall_cert = verify_curvature_wall_propagation(&path).expect("wall propagation");
    assert!(wall_cert.unverified_fixture_premise);
    assert!(!wall_cert.curvature_wall_intact);
    assert!(!wall_cert.zero_rel_variety_empty);

    let kb_conn = KarlssonBoundaryConnection::at_boundary_depth();
    assert!(kb_conn.unverified_fixture_premise);
    assert!(!kb_conn.is_unitary_certified);
    assert!(!kb_conn.preserves_curvature_wall);

    let t0 = canonical_triple_exact();
    let mu_t0 = MuTripleCyc {
        b0: std::array::from_fn(|i| t0[i].clone()),
        b1: std::array::from_fn(|i| t0[D + i].clone()),
        b2: std::array::from_fn(|i| t0[2 * D + i].clone()),
    };
    let emp_cert =
        verify_empty_zerorel_variety(&mu_t0, &standard_basis()).expect("single candidate check");
    assert!(emp_cert.single_candidate_above_fixture_floor);
    assert!(emp_cert.unverified_fixture_premise);
    assert!(!emp_cert.variety_empty);

    let hom_rep = run_continuous_boundary_homotopy_solver(20);
    assert!(hom_rep.unverified_fixture_premise);
    assert!(!hom_rep.mub_nonexistence_established);
    assert!(!hom_rep.archimedean_norm_bound_certified);
    assert!(!hom_rep.real_spectrum_gluing_passed);

    let cusp_rep =
        solve_desingularized_cusp_bisection(DeltoidCusp::Theta0, &BisectionSolverConfig::canonical())
            .expect("cusp bisection");
    assert!(cusp_rep.unverified_fixture_premise);
    assert!(cusp_rep.synthetic_q_polynomial_model);
    assert!(!cusp_rep.mub_nonexistence_established);
    assert!(!cusp_rep.all_cells_certified);

    let h_circ = certify_haagerup_cycle_circulation(30000).expect("haagerup circulation");
    assert!(h_circ.unverified_fixture_premise);
    assert!(!h_circ.certified);

    let s6_exps = tao_extract_exponents(&tao_s6_matrix()).unwrap();
    let f6_exps = extract_cross_ratio_exponents(&standard_fourier_f6()).unwrap();
    let w0 = Cyc24::one();
    let w1 = Cyc24::zeta24(8);
    let b6_exps =
        extract_cross_ratio_exponents(&szollosi_dephased_b6(&w0, &w1, &w1, &w0).unwrap()).unwrap();
    let h_orbit =
        certify_haagerup_full_orbit(30000, &s6_exps, &f6_exps, &b6_exps).expect("haagerup orbit");
    assert!(h_orbit.unverified_fixture_premise);
    assert!(!h_orbit.mub_nonexistence_established);
    assert!(!h_orbit.verified);

    // Unordered conjugate-pair spectrum rejects conjugate/inverted identical spectra (6 <-> 18).
    let h6_exps = extract_cross_ratio_exponents(&haagerup_h6_matrix()).unwrap();
    let inverted_h6_exps: Vec<i64> = h6_exps.iter().map(|&k| (24 - k) % 24).collect();
    assert_eq!(
        HaagerupSpectrum::from_exponents(&h6_exps).unordered_conjugate_pair_signature(),
        HaagerupSpectrum::from_exponents(&inverted_h6_exps).unordered_conjugate_pair_signature()
    );
    assert!(verify_orbit_isolation_f6(&h6_exps, &inverted_h6_exps).is_err());

    // 3. Interval cover modules do NOT add 37249/90000 to extension_psi_lower or certify triad_gap == 0 boxes.
    let sb = SqrtBox::standard();
    let cm_ctx = ContinuousManifoldContext::new();
    let seed0 = &omega_mub::native::exact::mub6_continuous_manifold_residue::all_6_genuine_seeds()[0];
    let (ua, va, ub, vb) = seed_coordinate_ivals(seed0, &sb);
    let seed_pbox = DitaContinuousParameterBox::new(ua, va, ub, vb);
    assert_eq!(cm_ctx.triad_defect_lower(&seed_pbox, seed0.qa), BigRational::zero());
    assert_eq!(
        cm_ctx.extension_psi_lower(&seed_pbox, seed0.qa),
        BigRational::zero(),
        "extension_psi_lower must not add 37249/90000 when triad_defect_lower == 0"
    );
    let cm_rep = solve_continuous_manifold_residue(4, &rq(1, 10), 2);
    assert!(cm_rep.unverified_fixture_premise);
    assert!(!cm_rep.mub_nonexistence_established);

    let kv_ctx = KarlssonVolumeContext::new();
    let full_iv = engine_kernel::interval::Interval::new(ri(-1), ri(1));
    let wide_kv = KarlssonVolumeParameterBox::new(
        full_iv.clone(),
        full_iv.clone(),
        full_iv.clone(),
        full_iv.clone(),
        full_iv.clone(),
        full_iv.clone(),
    );
    assert_eq!(kv_ctx.triad_defect_lower(&wide_kv), BigRational::zero());
    assert_eq!(kv_ctx.extension_psi_lower(&wide_kv), BigRational::zero());
    let kv_rep = solve_karlsson_volume_cover(2, &rq(1, 10), 1);
    assert!(kv_rep.unverified_fixture_premise);
    assert!(!kv_rep.quartet_exclusion_certified);
    assert!(!kv_rep.mub_nonexistence_established);
    assert!(!kv_rep.complete);
    assert!(kv_rep
        .boxes
        .iter()
        .all(|b| b.x_min.starts_with("(v=") && b.verified_positive));

    let sd_ctx = SzollosiDeltoidContext::new();
    let wide_sd = SzollosiDeltoidParameterBox::new(full_iv.clone(), full_iv);
    assert_eq!(sd_ctx.triad_defect_lower(&wide_sd), BigRational::zero());
    assert_eq!(sd_ctx.extension_psi_lower(&wide_sd), BigRational::zero());
    // At max_depth = 0 on 2x2 grid, all boxes touch cusps or have triad_gap == 0 -> 0 certified, complete == false!
    let sd_rep_shallow = solve_szollosi_deltoid_cover(2, &rq(1, 100), 0);
    assert_eq!(sd_rep_shallow.outside_boxes_certified, 0);
    assert!(!sd_rep_shallow.complete);
    assert!(sd_rep_shallow.unverified_fixture_premise);
    assert!(!sd_rep_shallow.mub_nonexistence_established);

    let sd_rep = solve_szollosi_deltoid_cover(4, &rq(1, 10), 2);
    assert!(sd_rep
        .boxes
        .iter()
        .all(|b| b.theta_min.starts_with("(v=") && b.verified_positive));

    // 4. Sporadic CHM solver and Tao obstruction solver quarantine unverified exclusion claims.
    let sporadic = solve_and_certify_sporadic_chm_exhaustion();
    assert_eq!(sporadic.status, "REFUSED");
    assert!(sporadic.tao_all_norms_nine);
    assert_eq!(sporadic.tao_partitions_checked, 20);
    assert!(!sporadic.fourier_jaming_bounded);
    assert!(!sporadic.haagerup_isolated_excluded);
    assert!(!sporadic.subgap_r6_certified);
    assert!(!sporadic.mub_nonexistence_established);
    assert!(sporadic.orbits_excluded.is_empty());

    let tao_obs = verify_tao_obstruction();
    assert!(tao_obs.is_valid_hadamard);
    assert!(tao_obs.all_partitions_norm_sq_nine);
    assert!(!tao_obs.conjecture_2_membership);
    assert!(!tao_obs.tao_excluded_by_fourier);
    assert!(!tao_obs.mub_nonexistence_established);
    assert_eq!(tao_obs.max_mub_cardinality_certified, None);
}
