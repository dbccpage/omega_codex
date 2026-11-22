//! Finite checks for Stage 3 (`DER-14300`, `DER-14301`, `DER-14302`), Rust module
//! `omega_codex_kernels::spine::information::witnessed_identity_stage3`.
//!
//! Scope: exact bounded censuses and path-algebra replays with typed refusal paths
//! (`Refused`), zero floats:
//! 1. `DER-14302` (`OWE-350`): Exhaustive finite presentation h-level (`|Aut| == 1` set
//!    vs `|Aut| > 1` non-set) and `|Aut|` histogram censuses for lawful `DiffObs`
//!    (`(1..=3, 1..=3)`, `(4, 1)`, `(4, 2)`, and proper-zero `(4, 3)`) and unary
//!    `OmegaCodex.Presentation` (`1 <= n <= 4, 1 <= m <= 3`, `26,122` presentations).
//! 2. `DER-14300` (`OWE-30`): Witnessed 1-path groupoid laws, 2-path vertical/horizontal
//!    operations, whiskering, interchange, and `WPath2` collapse to record equality on
//!    `xor_obs`, `off_image_obs`, and multi-object isomorphism chains.
//! 3. `DER-14301` (`OWE-29`, `DER-13002`): Equivalence of self-path `Aut(P)`-invariance
//!    with `FibreConstant` and `report_descent::descent_check` on the `Aut(P)`-orbit
//!    report, `PresClass` quotient factorization, and heterogeneous carrier crossing.

use std::collections::BTreeMap;

use omega_codex_kernels::spine::identity as spine_identity;
use omega_codex_kernels::spine::information::witnessed_identity_stage3::{
    aut_orbit_report, checked_permutations, ck_add, ck_div, ck_factorial, ck_i64_from_usize,
    ck_mul, ck_pow, ck_rem, ck_shl_u32, ck_shr_u32, ck_sub, ck_u32, ck_usize_from_u32,
    compose_perm, derive_bwd_homotopies, diff_obs_hlevel_census, enumerate_lawful_diff_obs,
    enumerate_lawful_diff_obs_bruteforce, enumerate_set_partitions, enumerate_unary_presentations,
    hcomp2, identity_perm, invert_perm, is_aut_invariant_readout, is_checked_permutation,
    is_fibre_constant, refl2, replay_readout_descent_and_crossing, replay_witnessed_groupoid_laws,
    run_stage3_diff_obs_census_suite, run_stage3_unary_presentation_suite, stage3_off_image_obs,
    stage3_proper_zero_rigid_obs, stage3_rigid_asym_obs, stage3_xor_obs, symm2, trans2,
    transport_carrier_readout, transport_pair_readout, transport_res_readout,
    verify_is_orbit_report, whisker_left, whisker_right, wpath2_between, FiniteBij, FiniteWPath,
    FiniteWPath2, Refused, Stage3DiffObs, UnaryPresentation, ZeroMaskFilter,
    REVIEWED_DIFF_OBS_BOUNDS,
};

fn hist(entries: &[(usize, usize)]) -> BTreeMap<usize, usize> {
    entries.iter().copied().collect()
}

#[test]
fn der14302_diff_obs_hlevel_and_aut_histogram_census() {
    // 1. Verify Bell numbers B_1..B_4 for set-partition generator: 1, 2, 5, 15.
    assert_eq!(enumerate_set_partitions(1).expect("B1").len(), 1);
    assert_eq!(enumerate_set_partitions(2).expect("B2").len(), 2);
    assert_eq!(enumerate_set_partitions(3).expect("B3").len(), 5);
    assert_eq!(enumerate_set_partitions(4).expect("B4").len(), 15);

    // 2. Verify exact list-for-list parity with brute-force table scanning across small bounds
    //    under both AllMasks and ProperZeroOnly, and live parity with `spine::identity::census`.
    for ((n, m), expected_tuple) in REVIEWED_DIFF_OBS_BOUNDS {
        let fast = enumerate_lawful_diff_obs(n, m, ZeroMaskFilter::AllMasks).expect("fast all");
        let brute =
            enumerate_lawful_diff_obs_bruteforce(n, m, ZeroMaskFilter::AllMasks).expect("brute");
        assert_eq!(fast, brute, "partition enumerator != bruteforce at ({n}, {m})");

        let fast_pz =
            enumerate_lawful_diff_obs(n, m, ZeroMaskFilter::ProperZeroOnly).expect("fast pz");
        let brute_pz = enumerate_lawful_diff_obs_bruteforce(n, m, ZeroMaskFilter::ProperZeroOnly)
            .expect("brute pz");
        assert_eq!(fast_pz, brute_pz, "proper-zero enumerator != bruteforce at ({n}, {m})");

        let spine_c = spine_identity::census(n, m).expect("spine::identity::census");
        let row = diff_obs_hlevel_census(n, m, ZeroMaskFilter::AllMasks).expect("stage3 census");
        assert_eq!(
            (row.total_presentations, row.set_count, row.iso_classes, row.max_aut),
            expected_tuple,
            "reviewed mismatch at ({n}, {m})"
        );
        assert_eq!(
            (row.total_presentations, row.set_count, row.iso_classes, row.max_aut),
            (spine_c.presentations, spine_c.rigid, spine_c.classes, spine_c.max_aut),
            "live spine::identity mismatch at ({n}, {m})"
        );
    }

    // 3. Pin exact 12-row Stage 3 DiffObs h-level & |Aut(P)| histogram census:
    let rows = run_stage3_diff_obs_census_suite().expect("Stage 3 DiffObs suite");
    assert_eq!(rows.len(), 12);

    let expected_diff_obs: [(usize, usize, bool, usize, usize, usize, usize, usize, BTreeMap<usize, usize>); 12] = [
        (1, 1, false, 1, 1, 0, 1, 1, hist(&[(1, 1)])),
        (1, 2, false, 4, 4, 0, 2, 1, hist(&[(1, 4)])),
        (1, 3, false, 12, 6, 6, 3, 2, hist(&[(1, 6), (2, 6)])),
        (2, 1, false, 1, 0, 1, 1, 2, hist(&[(2, 1)])),
        (2, 2, false, 20, 8, 12, 8, 2, hist(&[(1, 8), (2, 12)])),
        (2, 3, false, 156, 72, 84, 21, 4, hist(&[(1, 72), (2, 78), (4, 6)])),
        (3, 1, false, 1, 0, 1, 1, 6, hist(&[(6, 1)])),
        (3, 2, false, 522, 420, 102, 55, 6, hist(&[(1, 420), (2, 90), (3, 4), (6, 8)])),
        (
            3,
            3,
            false,
            21_870,
            19_872,
            1_998,
            673,
            12,
            hist(&[(1, 19_872), (2, 1_872), (3, 60), (6, 60), (12, 6)]),
        ),
        (4, 1, false, 1, 0, 1, 1, 24, hist(&[(24, 1)])),
        (
            4,
            2,
            false,
            65_566,
            58_464,
            7_102,
            1_545,
            24,
            hist(&[
                (1, 58_464),
                (2, 6_576),
                (3, 128),
                (4, 228),
                (6, 120),
                (8, 42),
                (24, 8),
            ]),
        ),
        (
            4,
            3,
            true,
            246_195,
            213_264,
            32_931,
            1_998,
            48,
            hist(&[
                (1, 213_264),
                (2, 29_880),
                (3, 576),
                (4, 1_548),
                (6, 576),
                (8, 324),
                (24, 24),
                (48, 3),
            ]),
        ),
    ];

    for (r, exp) in rows.iter().zip(expected_diff_obs.iter()) {
        assert_eq!(
            (
                r.n,
                r.m,
                r.proper_zero_only,
                r.total_presentations,
                r.set_count,
                r.non_set_count,
                r.iso_classes,
                r.max_aut,
                &r.aut_histogram,
            ),
            (exp.0, exp.1, exp.2, exp.3, exp.4, exp.5, exp.6, exp.7, &exp.8),
            "DiffObs census mismatch at ({}, {})",
            r.n,
            r.m
        );
    }

    // 4. Positive IsSetPres witnesses vs strict 1-groupoid witnesses:
    let rigid_22 = stage3_rigid_asym_obs();
    assert_eq!(rigid_22.is_lawful(), Ok(true));
    assert_eq!(rigid_22.automorphisms_checked().expect("rigid_22 aut").len(), 1);

    let rigid_23 = stage3_proper_zero_rigid_obs();
    assert_eq!(rigid_23.is_lawful(), Ok(true));
    assert_eq!(rigid_23.zero_popcount(), Ok(2));
    assert_eq!(rigid_23.automorphisms_checked().expect("rigid_23 aut").len(), 1);

    let xor = stage3_xor_obs();
    assert_eq!(xor.to_spine_fin_pres(), spine_identity::xor_obs());
    assert_eq!(xor.automorphisms_checked().expect("xor aut").len(), 2);

    let off = stage3_off_image_obs();
    assert_eq!(off.automorphisms_checked().expect("off aut").len(), 2);
}

#[test]
fn der14302_unary_presentation_der600_exhaustive_census() {
    let summary = run_stage3_unary_presentation_suite().expect("Stage 3 unary presentation suite");
    assert_eq!(summary.rows.len(), 12);
    assert_eq!(summary.total_presentations, 26_122);

    // Pin aggregate totals across 1 <= n <= 4, 1 <= m <= 3 under both automorphism groups:
    assert_eq!(summary.joint_set_count, 20_299);
    assert_eq!(summary.joint_non_set_count, 5_823);
    assert_eq!(summary.joint_iso_classes, 399);
    assert_eq!(summary.joint_max_aut, 48);
    assert_eq!(
        summary.joint_aut_histogram,
        hist(&[
            (1, 20_299),
            (2, 4_879),
            (3, 106),
            (4, 600),
            (6, 115),
            (8, 93),
            (12, 15),
            (16, 9),
            (24, 3),
            (48, 3),
        ])
    );

    assert_eq!(summary.carrier_set_count, 22_304);
    assert_eq!(summary.carrier_non_set_count, 3_818);
    assert_eq!(summary.carrier_iso_classes, 1_471);
    assert_eq!(summary.carrier_max_aut, 24);
    assert_eq!(
        summary.carrier_aut_histogram,
        hist(&[
            (1, 22_304),
            (2, 3_408),
            (3, 124),
            (4, 168),
            (6, 94),
            (8, 18),
            (24, 6),
        ])
    );

    // Pin per-(n, m) totals, set_count, non_set_count, iso_classes, and max_aut:
    let expected_rows: [(usize, usize, usize, (usize, usize, usize, usize), (usize, usize, usize, usize)); 12] = [
        (1, 1, 1, (1, 0, 1, 1), (1, 0, 1, 1)),
        (1, 2, 2, (2, 0, 1, 1), (2, 0, 2, 1)),
        (1, 3, 3, (0, 3, 1, 2), (3, 0, 3, 1)),
        (2, 1, 4, (2, 2, 3, 2), (2, 2, 3, 2)),
        (2, 2, 16, (8, 8, 6, 2), (12, 4, 10, 2)),
        (2, 3, 36, (12, 24, 6, 4), (30, 6, 21, 2)),
        (3, 1, 27, (18, 9, 7, 6), (18, 9, 7, 6)),
        (3, 2, 216, (180, 36, 22, 6), (180, 36, 44, 6)),
        (3, 3, 729, (540, 189, 29, 12), (648, 81, 138, 6)),
        (4, 1, 256, (144, 112, 19, 24), (144, 112, 19, 24)),
        (4, 2, 4_096, (3_120, 976, 114, 24), (3_264, 832, 218, 24)),
        (4, 3, 20_736, (16_272, 4_464, 190, 48), (18_000, 2_736, 1_005, 24)),
    ];

    for (pair, &(n, m, tot, exp_j, exp_c)) in summary.rows.iter().zip(expected_rows.iter()) {
        assert_eq!((pair.n, pair.m, pair.joint_car_res.total_presentations), (n, m, tot));
        assert_eq!(
            (
                pair.joint_car_res.set_count,
                pair.joint_car_res.non_set_count,
                pair.joint_car_res.iso_classes,
                pair.joint_car_res.max_aut,
            ),
            exp_j,
            "unary joint mismatch at ({n}, {m})"
        );
        assert_eq!(
            (
                pair.carrier_only.set_count,
                pair.carrier_only.non_set_count,
                pair.carrier_only.iso_classes,
                pair.carrier_only.max_aut,
            ),
            exp_c,
            "unary carrier_only mismatch at ({n}, {m})"
        );
    }
}

#[test]
fn der14300_witnessed_groupoid_and_2path_interchange() {
    let rep = replay_witnessed_groupoid_laws().expect("groupoid replay");
    assert_eq!(rep.xor_self_paths, 2);
    assert_eq!(rep.off_image_self_paths, 2);
    assert!(rep.off_image_pair_maps_agree_yet_records_differ);
    assert_eq!(rep.composable_triples_checked, 24);
    assert_eq!(rep.groupoid_1path_failures, 0);
    assert_eq!(rep.vertical_2path_failures, 0);
    assert_eq!(rep.whiskering_and_interchange_failures, 0);
    assert_eq!(rep.zero_truncation_failures, 0);

    // Explicit xor_obs parallel self-paths: id_path vs neg_iso
    let xor = stage3_xor_obs();
    let id_xor = FiniteWPath::id_path(&xor).expect("id_xor");
    let neg_xor =
        FiniteWPath::new_checked(xor.clone(), xor.clone(), vec![1, 0], vec![0, 1]).expect("neg");
    assert_ne!(id_xor, neg_xor);
    assert_eq!(wpath2_between(&id_xor, &neg_xor), Ok(None));
    assert_eq!(neg_xor.comp_path(&neg_xor), Ok(id_xor.clone()));
    assert_eq!(neg_xor.inv_path(), Ok(neg_xor.clone()));

    let r_neg = refl2(&neg_xor);
    assert_eq!(derive_bwd_homotopies(&r_neg), Ok((vec![1, 0], vec![0, 1])));
    assert_eq!(symm2(&r_neg), r_neg);
    assert_eq!(trans2(&r_neg, &r_neg), Ok(r_neg.clone()));
    assert_eq!(whisker_left(&neg_xor, &r_neg), hcomp2(&r_neg, &r_neg));
    assert_eq!(whisker_right(&r_neg, &neg_xor), hcomp2(&r_neg, &r_neg));
}

#[test]
fn der14301_readout_path_descent_der13002_bridge_and_hetero_crossing() {
    let rep = replay_readout_descent_and_crossing().expect("descent & crossing replay");
    assert_eq!(rep.small_presentations_checked, 26);
    assert_eq!(rep.binary_readout_pairs_checked, 94);
    assert_eq!(rep.descending_pairs, 68);
    assert_eq!(rep.non_descending_pairs, 26);
    assert_eq!(rep.extended_3_2_pairs_checked, 4_176);
    assert_eq!(rep.orbit_descent_mismatches, 0);
    assert!(rep.xor_witnesses_verified);
    assert_eq!(rep.hetero_crossing_failures, 0);
    assert!(rep.pres_class_factorization_verified);

    // Spot check orbit report on rigid (discrete orbits [0, 1]) vs xor_obs (single orbit [0, 0]):
    let rigid = stage3_proper_zero_rigid_obs();
    let q_rigid = aut_orbit_report(&rigid).expect("rigid orbit");
    assert_eq!(q_rigid, vec![0, 1]);
    assert_eq!(verify_is_orbit_report(&rigid, &q_rigid), Ok(true));
    assert_eq!(is_aut_invariant_readout(&rigid, &[0, 1]), Ok(true));
    assert_eq!(is_fibre_constant(&q_rigid, &[0, 1]), Ok(true));

    let xor = stage3_xor_obs();
    let q_xor = aut_orbit_report(&xor).expect("xor orbit");
    assert_eq!(q_xor, vec![0, 0]);
    assert_eq!(verify_is_orbit_report(&xor, &q_xor), Ok(true));
    // Mis-specified report `[0, 1]` on xor_obs is rejected by `verify_is_orbit_report`!
    assert_eq!(verify_is_orbit_report(&xor, &[0, 1]), Ok(false));
}

#[test]
fn explicit_refusal_paths_overflow_domain_and_malformed_models() {
    // 1. Checked arithmetic overflow refusals
    assert_eq!(ck_add(usize::MAX, 1, "add ovf"), Err(Refused::Overflow { op: "add ovf" }));
    assert_eq!(ck_sub(0, 1, "sub ovf"), Err(Refused::Overflow { op: "sub ovf" }));
    assert_eq!(ck_mul(usize::MAX, 2, "mul ovf"), Err(Refused::Overflow { op: "mul ovf" }));
    assert_eq!(ck_div(9, 0, "div zero"), Err(Refused::Overflow { op: "div zero" }));
    assert_eq!(ck_rem(9, 0, "rem zero"), Err(Refused::Overflow { op: "rem zero" }));
    assert_eq!(ck_pow(usize::MAX, 2, "pow ovf"), Err(Refused::Overflow { op: "pow ovf" }));
    assert_eq!(ck_shl_u32(1, 32, "shl ovf"), Err(Refused::Overflow { op: "shl ovf" }));
    assert_eq!(ck_shr_u32(1, 32, "shr ovf"), Err(Refused::Overflow { op: "shr ovf" }));
    assert_eq!(ck_factorial(30), Err(Refused::Overflow { op: "ck_factorial mul" }));
    assert_eq!(ck_usize_from_u32(19, "u32->usize"), Ok(19));
    assert_eq!(
        ck_i64_from_usize(usize::MAX, "i64 cast ovf"),
        Err(Refused::Overflow { op: "i64 cast ovf" })
    );
    if usize::BITS > 32 {
        assert_eq!(
            ck_u32(usize::MAX, "u32 cast ovf"),
            Err(Refused::Overflow { op: "u32 cast ovf" })
        );
    }

    // 2. DomainBound refusals
    assert_eq!(
        enumerate_lawful_diff_obs(5, 2, ZeroMaskFilter::AllMasks),
        Err(Refused::DomainBound { param: "n", given: 5, max: 4 })
    );
    assert_eq!(
        enumerate_lawful_diff_obs(4, 3, ZeroMaskFilter::AllMasks),
        Err(Refused::DomainBound {
            param: "diff_obs_presentations",
            given: 43_292_916,
            max: 300_000,
        })
    );
    assert_eq!(
        enumerate_unary_presentations(5, 2),
        Err(Refused::DomainBound { param: "unary_n", given: 5, max: 4 })
    );
    assert_eq!(
        checked_permutations(7),
        Err(Refused::DomainBound { param: "perm_k", given: 7, max: 6 })
    );
    assert_eq!(
        enumerate_set_partitions(7),
        Err(Refused::DomainBound { param: "partition_n", given: 7, max: 6 })
    );
    assert_eq!(
        identity_perm(17),
        Err(Refused::DomainBound { param: "perm_size", given: 17, max: 16 })
    );
    assert_eq!(
        is_checked_permutation(&[], 33),
        Err(Refused::DomainBound { param: "perm_size", given: 33, max: 32 })
    );

    // 3. InvalidModel structural & path-algebra refusals
    assert!(Stage3DiffObs::new_checked(2, 2, vec![0, 1, 1], 1).is_err());
    assert!(Stage3DiffObs::new_checked(1, 2, vec![5], 1).is_err());
    assert!(Stage3DiffObs::new_checked(1, 2, vec![0], 0b100).is_err());
    assert!(FiniteBij::from_fwd(vec![0, 0]).is_err());
    assert!(invert_perm(&[1, 1]).is_err());
    assert!(compose_perm(&[0], &[0, 1]).is_err());

    let bad_unary = UnaryPresentation { n: 2, m: 2, act: vec![0, 5], observe: vec![0, 1] };
    assert!(!bad_unary.is_well_formed());
    assert!(bad_unary.image_checked(&[0, 1], &[0, 1]).is_err());

    // Unlawful DiffObs rejected by FiniteWPath::new_checked
    let unlawful = Stage3DiffObs::new_checked(2, 2, vec![0, 0, 1, 0], 0b01).expect("wf");
    assert_eq!(unlawful.is_lawful(), Ok(false));
    assert!(FiniteWPath::new_checked(unlawful.clone(), unlawful, vec![0, 1], vec![0, 1]).is_err());

    // Non-transporting map rejected by FiniteWPath::new_checked
    let xor = stage3_xor_obs();
    let flat = Stage3DiffObs::new_checked(2, 2, vec![0, 0, 0, 0], 0b01).expect("flat");
    assert!(FiniteWPath::new_checked(xor.clone(), flat.clone(), vec![0, 1], vec![0, 1]).is_err());

    // Non-composable 1-paths & 2-paths rejected
    let id_xor = FiniteWPath::id_path(&xor).expect("id_xor");
    let id_flat = FiniteWPath::id_path(&flat).expect("id_flat");
    assert!(id_xor.comp_path(&id_flat).is_err());
    assert!(wpath2_between(&id_xor, &id_flat).is_err());

    let neg_xor =
        FiniteWPath::new_checked(xor.clone(), xor.clone(), vec![1, 0], vec![0, 1]).expect("neg");
    assert!(trans2(&refl2(&id_xor), &refl2(&neg_xor)).is_err());

    // Readout transport wrong-length and extra-key refusals
    assert!(transport_carrier_readout(&id_xor, &[1]).is_err());
    assert!(transport_res_readout(&id_xor, &[1, 2, 3]).is_err());
    assert!(transport_pair_readout(&id_xor, &BTreeMap::new()).is_err());
    let mut extra_pairs = BTreeMap::new();
    extra_pairs.insert((0, 1), 10);
    extra_pairs.insert((1, 0), 20);
    assert!(transport_pair_readout(&id_xor, &extra_pairs).is_ok());
    extra_pairs.insert((0, 0), 30);
    assert!(transport_pair_readout(&id_xor, &extra_pairs).is_err());
    assert!(is_aut_invariant_readout(&xor, &[1]).is_err());
    assert!(is_fibre_constant(&[0, 0], &[1]).is_err());

    // Corrupted `bwd` maps, non-transporting bijections, mismatched 2-path homotopies,
    // and nonzero high-bit `ck_shl_u32` truncation are refused by checked constructors:
    assert_eq!(
        ck_shl_u32(0x8000_0000, 1, "review probe"),
        Err(Refused::Overflow { op: "review probe" })
    );
    assert!(FiniteBij::from_parts_checked(2, vec![0, 1], vec![0, 0]).is_err());
    assert!(FiniteBij::from_parts_checked(2, vec![1, 0], vec![0, 0]).is_err());
    assert!(FiniteBij::from_parts_checked(2, vec![0, 0], vec![0, 0]).is_err());

    let ok_bij2 = FiniteBij::from_parts_checked(2, vec![0, 1], vec![0, 1]).expect("ok bij2");
    let flip_bij2 = FiniteBij::from_fwd(vec![1, 0]).expect("flip zero/nonzero");
    assert_eq!((ok_bij2.size(), ok_bij2.fwd(), ok_bij2.bwd()), (2, &[0, 1][..], &[0, 1][..]));
    assert!(FiniteWPath::from_parts_checked(
        xor.clone(),
        xor.clone(),
        ok_bij2.clone(),
        flip_bij2,
    )
    .is_err());
    assert!(FiniteWPath::from_parts_checked(
        xor.clone(),
        flat.clone(),
        ok_bij2.clone(),
        ok_bij2,
    )
    .is_err());
    assert!(FiniteWPath2::from_parts_checked(
        id_xor.clone(),
        neg_xor.clone(),
        vec![0, 1],
        vec![0, 1],
    )
    .is_err());
    assert!(FiniteWPath2::from_parts_checked(
        id_xor.clone(),
        id_xor.clone(),
        vec![1, 0],
        vec![0, 1],
    )
    .is_err());

    // Well-formed but unlawful Stage3DiffObs must be refused by orbit-report and descent helpers
    let unlawful_p = Stage3DiffObs::new_checked(1, 1, vec![0], 0).expect("well-formed");
    assert_eq!(unlawful_p.is_lawful(), Ok(false));
    assert!(omega_codex_kernels::spine::information::witnessed_identity_stage3::aut_orbit_report(&unlawful_p).is_err());
    assert!(omega_codex_kernels::spine::information::witnessed_identity_stage3::verify_is_orbit_report(&unlawful_p, &[0]).is_err());
    assert!(is_aut_invariant_readout(&unlawful_p, &[1]).is_err());
}

mod presentation_transport_boundary {
    //! OWE-350. Three enumerated fixtures, a noncommuting transport control
    //! and the retained-certificate boundary of the one-token fragment.

    use omega_codex_kernels::spine::information::witnessed_identity_stage3::{
        stage3_xor_obs, FiniteWPath, Stage3DiffObs,
    };
    use omega_codex_kernels::spine::own_language::{
        check_word, decode_cert, decode_rules, decode_words, encode_input,
    };

    #[test]
    fn both_maps_survive_even_outside_the_binary_readout_image() {
        let singleton = Stage3DiffObs::new_checked(1, 1, vec![0], 1).unwrap();
        let spare = Stage3DiffObs::new_checked(1, 3, vec![0], 1).unwrap();
        let cases = [
            (singleton, vec![(vec![0], vec![0])]),
            (
                stage3_xor_obs(),
                vec![(vec![0, 1], vec![0, 1]), (vec![1, 0], vec![0, 1])],
            ),
            (spare, vec![(vec![0], vec![0, 1, 2]), (vec![0], vec![0, 2, 1])]),
        ];
        for (presentation, expected) in cases {
            assert!(presentation.is_lawful().unwrap());
            let mut actual = presentation.automorphisms_checked().unwrap();
            actual.sort();
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn noncommuting_readout_swaps_reject_reversed_composition() {
        // z=0 is the only observable binary output and the only zero readout.
        // The three unused readouts u=1,v=2,w=3 can be permuted freely.
        let p = Stage3DiffObs::new_checked(1, 4, vec![0], 1).unwrap();
        let uv = FiniteWPath::new_checked(p.clone(), p.clone(), vec![0], vec![0, 2, 1, 3]).unwrap();
        let vw = FiniteWPath::new_checked(p.clone(), p, vec![0], vec![0, 1, 3, 2]).unwrap();

        let first_uv_then_vw = uv.comp_path(&vw).unwrap();
        let reversed_order_mutant = vw.comp_path(&uv).unwrap();
        assert_eq!(first_uv_then_vw.car().fwd(), &[0]);
        assert_eq!(first_uv_then_vw.res().fwd(), &[0, 3, 1, 2]);
        assert_eq!(first_uv_then_vw.res().bwd(), &[0, 2, 3, 1]);
        assert_eq!(reversed_order_mutant.res().fwd(), &[0, 2, 3, 1]);
        assert_ne!(first_uv_then_vw.res().fwd()[1], reversed_order_mutant.res().fwd()[1]);
    }

    #[test]
    fn accepting_a_word_retains_the_rule_and_moves_only_if_the_input_is_kept() {
        let token = [0];
        let rules = vec![(token.to_vec(), token.to_vec())];
        let mut words = Vec::new();
        for n in 0..=4 {
            let moves = vec![(0, 0); n];
            let word = encode_input(&rules, &token, &token, &moves).unwrap();
            assert!(check_word(&word));
            let fields = decode_words(&word).unwrap();
            assert_eq!(fields.len(), 4);
            assert_eq!(decode_rules(&fields[0]).as_ref(), Some(&rules));
            assert_eq!(fields[1], token);
            assert_eq!(fields[2], token);
            assert_eq!(decode_cert(&fields[3]).as_ref(), Some(&moves));
            words.push(word);
        }
        words.sort();
        words.dedup();
        assert_eq!(words.len(), 5);

        for bad_move in [(1, 0), (0, 1)] {
            let word = encode_input(&rules, &token, &token, &[bad_move]).unwrap();
            assert!(!check_word(&word));
        }
        let target = [1, 1];
        let fixed = encode_input(&rules, &token, &target, &[(0, 0)]).unwrap();
        assert!(!check_word(&fixed));
        let tailored_rules = vec![(token.to_vec(), target.to_vec())];
        let tailored = encode_input(&tailored_rules, &token, &target, &[(0, 0)]).unwrap();
        assert!(check_word(&tailored));
    }
}
