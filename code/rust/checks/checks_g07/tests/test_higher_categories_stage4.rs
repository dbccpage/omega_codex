//! Finite checks for Stage 4 (`DER-14400`, `DER-14401`, `DER-14402`), Rust module
//! `omega_codex_kernels::spine::information::higher_categories_stage4`.
//!
//! Scope: exact bounded censuses, coherent 2-groupoid path-algebra replays,
//! heterogeneous family walk-congruence replays, and `Bool`-graded monoidal
//! `xorPres` associator censuses with typed refusal paths (`Refused`), zero floats:
//! 1. `DER-14400`: Mac Lane pentagon, Mac Lane triangle with `refl`, horizontal
//!    whiskering & interchange, and Eckmann-Hilton across all canonical
//!    isomorphism-class representatives of the Stage 3 `DiffObs` census
//!    (`(1,1)..(3,3)`, `(4,1)`, `(4,2)`: `2,311` classes, `88,154` presentations)
//!    and unary `OmegaCodex.Presentation` census (`(1,1)..(4,3)`: `26,122`
//!    presentations, both `joint_car_res` and `carrier_only`), multi-object
//!    5-presentation chains, and non-0-truncated `Z/2..=Z/6` and `Int` 2-loop
//!    bigroupoids alongside the `S_3` non-abelian negative control.
//! 2. `DER-14401` (`OWE-31`, `OWE-32`): Heterogeneous `HFamily` free closure vs
//!    related closure on a consistent 4-object `Bool`/`Fin 2` diamond, sound
//!    `xor_obs` double-flip loop equation, refused frustrated `xor_obs`
//!    parallel-arrow equation (`CarrierWitnessMismatch`), refused `off_image_obs`
//!    equation (`ReadoutWitnessMismatch`), and bounded parallel-crossing census.
//! 3. `DER-14402` (`DER-206`): Exhaustive `256`-table `Bool^3 -> Bool` monoidal
//!    `xorPres` associator and `16`-table `MonoidalRebracket` census (`8`
//!    pentagon-coherent = `4` coboundaries + `4` non-coboundaries, `16`
//!    `TriangleXor`, `2` `PentagonXor /\ TriangleXor` = `{strictAssociator, xyz}`,
//!    `4,096` rebracketing pairs, readout obstruction).

use omega_codex_kernels::spine::information::higher_categories_stage4::{
    bit_of_iso, check_aut_group_coherence, check_multi_object_pentagon_and_triangle,
    check_pentagon_xor_wpath, check_triangle_xor_wpath, ck_add, ck_add_i64, ck_div,
    ck_i64_from_usize, ck_mod_add, ck_mod_neg, ck_mul, ck_neg_i64, ck_pow, ck_rem, ck_shl_u32,
    ck_shr_u32, ck_sub, ck_sub_i64, ck_u32, ck_u8_from_usize, ck_usize_from_u32, ck_usize_from_u8,
    coboundary_of_table2, compact_assoc2, compact_hcomp2, compact_lunitor2, compact_refl2,
    compact_runitor2, compact_symm2, compact_trans2, compact_wpath2_between, enumerate_bounded_walks,
    iso_of_bit, monoidal_parity_readout_wpath, mut_table3, own_neg_table3,
    rebracket_associator_wpath, related_closure_checked, related_closure_with_bounds,
    replay_related_family_2groupoid, run_diff_obs_2groupoid_coherence_census,
    run_eckmann_hilton_bigroupoid_census, run_monoidal_associator_census,
    run_unary_presentation_2groupoid_coherence_census, strict_zero_table3,
    verify_respects_equations, xyz_table3, BoolTable2, BoolTable3, CarrierTypeTag, CompactBij,
    CompactWPath, CompactWPath2, DeclaredFamilyArrow, FiniteHFamily, FiniteWalk, HeteroFamilyObj,
    ReadoutTypeTag, Refused, WalkEquation,
};
use omega_codex_kernels::spine::information::witnessed_identity_stage3::{
    stage3_off_image_obs, stage3_xor_obs, FiniteWPath, Stage3DiffObs,
};

#[test]
fn der14400_diff_obs_and_unary_presentation_pentagon_triangle_census() {
    // 1. Stage 3 DiffObs census across (1,1)..(3,3), (4,1), (4,2):
    //    88,154 presentations, 2,311 canonical isomorphism-class representatives.
    let diff = run_diff_obs_2groupoid_coherence_census().expect("DiffObs 2-groupoid census");
    assert_eq!(diff.bounds_checked, 11);
    assert_eq!(diff.total_presentations, 88_154);
    assert_eq!(diff.canonical_classes_checked, 2_311);
    assert_eq!(diff.total_automorphisms, 3_153);
    assert_eq!(diff.pentagon_quadruples_checked, 1_782_871);
    assert_eq!(diff.triangle_pairs_checked, 8_635);
    assert_eq!(diff.whiskering_pairs_checked, 8_635);
    assert_eq!(diff.interchange_pairs_checked, 8_635);
    assert_eq!(diff.eckmann_hilton_loops_checked, 2_311);
    assert_eq!(diff.failures, 0);

    // 2. Stage 3 unary OmegaCodex.Presentation census across (1,1)..(4,3) (26,122 presentations):
    //    (a) Carrier-only automorphisms (1,471 canonical classes):
    let unary_car = run_unary_presentation_2groupoid_coherence_census(true)
        .expect("unary carrier_only 2-groupoid census");
    assert_eq!(unary_car.bounds_checked, 12);
    assert_eq!(unary_car.total_presentations, 26_122);
    assert_eq!(unary_car.canonical_classes_checked, 1_471);
    assert_eq!(unary_car.total_automorphisms, 2_237);
    assert_eq!(unary_car.pentagon_quadruples_checked, 2_066_521);
    assert_eq!(unary_car.triangle_pairs_checked, 7_825);
    assert_eq!(unary_car.whiskering_pairs_checked, 7_825);
    assert_eq!(unary_car.interchange_pairs_checked, 7_825);
    assert_eq!(unary_car.eckmann_hilton_loops_checked, 1_471);
    assert_eq!(unary_car.failures, 0);

    //    (b) Joint (car, res) automorphisms (399 canonical classes):
    let unary_joint = run_unary_presentation_2groupoid_coherence_census(false)
        .expect("unary joint 2-groupoid census");
    assert_eq!(unary_joint.bounds_checked, 12);
    assert_eq!(unary_joint.total_presentations, 26_122);
    assert_eq!(unary_joint.canonical_classes_checked, 399);
    assert_eq!(unary_joint.total_automorphisms, 848);
    assert_eq!(unary_joint.pentagon_quadruples_checked, 6_135_094);
    assert_eq!(unary_joint.triangle_pairs_checked, 6_070);
    assert_eq!(unary_joint.whiskering_pairs_checked, 6_070);
    assert_eq!(unary_joint.interchange_pairs_checked, 6_070);
    assert_eq!(unary_joint.eckmann_hilton_loops_checked, 399);
    assert_eq!(unary_joint.failures, 0);

    // 3. Multi-object 5-presentation chain P0 -> P1 -> P2 -> P3 -> P4 on (2, 3):
    let (multi_pent, multi_tri, multi_fail) =
        check_multi_object_pentagon_and_triangle().expect("multi-object chain");
    assert_eq!(multi_pent, 16);
    assert_eq!(multi_tri, 4);
    assert_eq!(multi_fail, 0);
}

#[test]
fn der14400_eckmann_hilton_zm_and_int_bigroupoids_with_s3_negative_control() {
    let eh = run_eckmann_hilton_bigroupoid_census().expect("Eckmann-Hilton census");
    assert_eq!(eh.zm_moduli_checked, 5);
    assert_eq!(eh.zm_loop_pairs_checked, 90);
    assert_eq!(eh.zm_conjugated_triples_checked, 440);
    assert_eq!(eh.zm_interchange_quadruples_checked, 2_274);
    assert_eq!(eh.zm_failures, 0);

    assert_eq!(eh.int_loop_pairs_checked, 49);
    assert_eq!(eh.int_interchange_quadruples_checked, 2_401);
    assert_eq!(eh.int_failures, 0);

    // Non-abelian S_3 negative control: 18 out of 36 pairs fail commutativity
    // (by Burnside: 6 * 3 conjugacy classes = 18 commuting pairs),
    // and 648 out of 1,296 interchange 4-tuples fail!
    assert_eq!(eh.s3_noncommuting_pairs, 18);
    assert_eq!(eh.s3_interchange_failures, 648);
}

#[test]
fn der14401_related_family_2groupoid_diamond_and_frustrated_refusals() {
    let rep = replay_related_family_2groupoid().expect("related family 2-groupoid replay");

    // 1. Consistent 4-object Bool/Fin 2 diamond (`ab ~ cd`, `4 x 4 = 16` certified classes):
    assert_eq!(rep.diamond_audit.sample_max_len, 2);
    assert_eq!(rep.diamond_audit.derivation_max_len, 4);
    assert!(rep.diamond_audit.quotient_certified);
    assert_eq!(rep.diamond_audit.bounded_walks_count, 28);
    assert_eq!(rep.diamond_audit.congruence_classes_count, 16);
    assert_eq!(rep.diamond_audit.equation_witnesses_count, 1);
    assert_eq!(rep.diamond_audit.natural_sections_declared, 2);
    assert_eq!(rep.diamond_audit.natural_sections_free_closure, 2);
    assert_eq!(rep.diamond_audit.natural_sections_related_closure, 2);
    assert!(rep.diamond_audit.sections_match_across_all_three);
    assert!(rep.diamond_audit.loop_actions_match_across_all_three);
    assert_eq!(rep.diamond_audit.congruence_2groupoid_failures, 0);
    assert_eq!(rep.diamond_audit.walk_iso_descent_failures, 0);

    // Regression: inserting redundant consequence `a^-1 c ~ b d^-1` leaves the certified
    // 28-walk quotient and all 16 congruence classes unchanged, while truncating
    // `derivation_max_len` to `2` refuses to certify the incomplete `18`-class search.
    let xor = stage3_xor_obs();
    let id_xor = FiniteWPath::id_path(&xor).expect("id_xor");
    let neg_xor =
        FiniteWPath::new_checked(xor.clone(), xor.clone(), vec![1, 0], vec![0, 1]).expect("neg");
    let diamond = FiniteHFamily::new_checked(
        vec![
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::BoolType,
                res_tag: ReadoutTypeTag::BoolReadout,
                obs: xor.clone(),
            },
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::FinType,
                res_tag: ReadoutTypeTag::FinReadout,
                obs: xor.clone(),
            },
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::BoolType,
                res_tag: ReadoutTypeTag::BoolReadout,
                obs: xor.clone(),
            },
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::FinType,
                res_tag: ReadoutTypeTag::FinReadout,
                obs: xor,
            },
        ],
        vec![
            DeclaredFamilyArrow { src: 0, tgt: 1, iso: neg_xor.clone() },
            DeclaredFamilyArrow { src: 1, tgt: 3, iso: neg_xor },
            DeclaredFamilyArrow { src: 0, tgt: 2, iso: id_xor.clone() },
            DeclaredFamilyArrow { src: 2, tgt: 3, iso: id_xor },
        ],
    )
    .expect("diamond");
    let a_fwd = FiniteWalk::one_fwd(&diamond, 0).expect("a");
    let a_bwd = FiniteWalk::one_bwd(&diamond, 0).expect("a^-1");
    let b_fwd = FiniteWalk::one_fwd(&diamond, 1).expect("b");
    let c_fwd = FiniteWalk::one_fwd(&diamond, 2).expect("c");
    let d_fwd = FiniteWalk::one_fwd(&diamond, 3).expect("d");
    let d_bwd = FiniteWalk::one_bwd(&diamond, 3).expect("d^-1");
    let eq_ab_cd = WalkEquation {
        left: a_fwd.append(&b_fwd).expect("ab"),
        right: c_fwd.append(&d_fwd).expect("cd"),
    };
    let eq_redundant = WalkEquation {
        left: a_bwd.append(&c_fwd).expect("a^-1 c"),
        right: b_fwd.append(&d_bwd).expect("b d^-1"),
    };
    assert_eq!(
        related_closure_with_bounds(&diamond, std::slice::from_ref(&eq_ab_cd), 2, 2),
        Err(Refused::IncompleteCongruenceSearch {
            sample_max_len: 2,
            derivation_max_len: 2,
            upper_bound_classes: 18,
        })
    );
    let with_redundant =
        related_closure_with_bounds(&diamond, &[eq_ab_cd, eq_redundant], 2, 4)
            .expect("diamond with redundant equation");
    assert_eq!(with_redundant.bounded_walks_count, 28);
    assert_eq!(with_redundant.congruence_classes_count, 16);
    assert_eq!(with_redundant.sample_class_ids, rep.diamond_audit.sample_class_ids);

    // 2. Sound xor_obs double-flip loop equation (neg ; neg ~ nil):
    assert_eq!(rep.double_flip_loop_audit.bounded_walks_count, 15);
    assert_eq!(rep.double_flip_loop_audit.congruence_classes_count, 2);
    assert_eq!(rep.double_flip_loop_audit.equation_witnesses_count, 1);
    assert_eq!(rep.double_flip_loop_audit.natural_sections_declared, 0);
    assert_eq!(rep.double_flip_loop_audit.natural_sections_free_closure, 0);
    assert_eq!(rep.double_flip_loop_audit.natural_sections_related_closure, 0);
    assert!(rep.double_flip_loop_audit.sections_match_across_all_three);
    assert!(rep.double_flip_loop_audit.loop_actions_match_across_all_three);
    assert_eq!(rep.double_flip_loop_audit.congruence_2groupoid_failures, 0);
    assert_eq!(rep.double_flip_loop_audit.walk_iso_descent_failures, 0);

    // 3. Frustrated xor_obs parallel-arrow equation (negIso ~ refl) refused with CarrierWitnessMismatch:
    assert_eq!(
        rep.xor_frustrated_refusal,
        Refused::CarrierWitnessMismatch {
            equation_idx: 0,
            carrier_point: 0,
            left_img: 1,
            right_img: 0,
        }
    );

    // 4. Frustrated off_image_obs parallel-arrow equation (offImageSwap ~ refl) refused with ReadoutWitnessMismatch:
    assert_eq!(
        rep.off_image_frustrated_refusal,
        Refused::ReadoutWitnessMismatch {
            equation_idx: 0,
            readout_symbol: 2,
            left_img: 3,
            right_img: 2,
        }
    );

    // 5. Bounded parallel crossing equation census:
    assert_eq!(rep.bounded_equation_candidates_checked, 58);
    assert_eq!(rep.sound_equations_count, 30);
    assert_eq!(rep.carrier_refused_equations_count, 28);
    assert_eq!(
        ck_add(
            rep.sound_equations_count,
            rep.carrier_refused_equations_count,
            "sound+refused"
        ),
        Ok(rep.bounded_equation_candidates_checked)
    );
    assert_eq!(rep.naturality_or_descent_failures, 0);
}

#[test]
fn der14402_monoidal_associator_256_table_and_16_rebracketing_census() {
    let c = run_monoidal_associator_census().expect("monoidal associator census");
    assert_eq!(c.total_3tables, 256);
    assert_eq!(c.total_2tables, 16);
    assert_eq!(c.xor_pres_automorphisms, 2);

    // Exact 8 (4+4) / 16 / 2 (1+1) counts on Bool^3 -> Bool:
    assert_eq!(c.pentagon_coherent_count, 8);
    assert_eq!(c.distinct_coboundaries_count, 4);
    assert_eq!(c.pentagon_non_coboundaries_count, 4);
    assert_eq!(c.triangle_normalized_count, 16);
    assert_eq!(c.pentagon_and_triangle_count, 2);
    assert_eq!(c.pentagon_and_triangle_strictifiable_count, 1);
    assert_eq!(c.pentagon_and_triangle_nonstrictifiable_count, 1);

    // Normalized rebracketings & cohomology classes:
    assert_eq!(c.basepoint_norm_2tables_count, 8);
    assert_eq!(c.basepoint_norm_coboundaries_count, 4);
    assert_eq!(c.cohomology_classes_under_b00_norm, 2);
    assert_eq!(c.unit_norm_2tables_count, 2);
    assert_eq!(c.unit_norm_coboundaries_count, 1);
    assert_eq!(c.cohomology_classes_under_unit_norm, 2);

    // All 256 * 16 = 4,096 rebracketing pairs checked with 0 failures:
    assert_eq!(c.rebracketing_pairs_checked, 4_096);
    assert_eq!(c.rebracketing_or_readout_failures, 0);

    // Explicit xyzAssociator witnesses & readout strictification obstruction:
    assert_eq!(c.xyz_pentagon_quadruples_passed, 16);
    assert_eq!(c.xyz_triangle_pairs_passed, 4);
    assert!(c.xyz_parity_readout);
    assert!(!c.strict_parity_readout);
    assert_eq!(c.xyz_differs_from_all_16_coboundaries, 16);
    assert!(c.strictification_flips_readout_verified);
    assert!(c.negative_fixtures_verified);

    // Pin exact bitmasks of the 4 coboundaries {0, 90, 170, 240} and 4 non-coboundaries {42, 112, 128, 218}:
    let mut cob_masks = Vec::new();
    for m2 in 0..16usize {
        let cob = coboundary_of_table2(BoolTable2::new_checked(m2).expect("b")).expect("cob");
        if !cob_masks.contains(&cob.mask) {
            cob_masks.push(cob.mask);
        }
    }
    cob_masks.sort();
    assert_eq!(cob_masks, vec![0, 90, 170, 240]);

    let mut non_cob_coherent_masks = Vec::new();
    for m3 in 0..256usize {
        let a = BoolTable3::new_checked(m3).expect("a");
        let (p_ok, _) = check_pentagon_xor_wpath(a).expect("pent");
        if p_ok && !cob_masks.contains(&a.mask) {
            non_cob_coherent_masks.push(a.mask);
        }
    }
    assert_eq!(non_cob_coherent_masks, vec![42, 112, 128, 218]);

    let xyz = xyz_table3().expect("xyz");
    let zero_t = strict_zero_table3();
    assert_eq!(xyz.mask, 128);
    assert_eq!(zero_t.mask, 0);
    assert_eq!(check_pentagon_xor_wpath(own_neg_table3().expect("ownNeg")).expect("p").0, false);
    assert_eq!(check_pentagon_xor_wpath(mut_table3().expect("mut")).expect("p").0, false);
    assert_eq!(check_triangle_xor_wpath(xyz), Ok((true, 4)));
    assert_eq!(monoidal_parity_readout_wpath(xyz), Ok(true));
    assert_eq!(
        rebracket_associator_wpath(BoolTable2::new_checked(0).expect("b0"), xyz),
        Ok(xyz)
    );
    assert_eq!(bit_of_iso(&iso_of_bit(true).expect("neg")), Ok(true));
    assert_eq!(bit_of_iso(&iso_of_bit(false).expect("id")), Ok(false));
}

#[test]
fn explicit_refusal_paths_overflow_domain_and_witness_mismatches() {
    // 1. Checked arithmetic & conversion overflow refusals
    assert_eq!(ck_add(usize::MAX, 1, "add"), Err(Refused::Overflow { op: "add" }));
    assert_eq!(ck_sub(0, 1, "sub"), Err(Refused::Overflow { op: "sub" }));
    assert_eq!(ck_mul(usize::MAX, 2, "mul"), Err(Refused::Overflow { op: "mul" }));
    assert_eq!(ck_div(7, 0, "div"), Err(Refused::Overflow { op: "div" }));
    assert_eq!(ck_rem(7, 0, "rem"), Err(Refused::Overflow { op: "rem" }));
    assert_eq!(ck_pow(usize::MAX, 2, "pow"), Err(Refused::Overflow { op: "pow" }));
    assert_eq!(ck_shl_u32(1, 32, "shl"), Err(Refused::Overflow { op: "shl" }));
    assert_eq!(ck_shr_u32(1, 32, "shr"), Err(Refused::Overflow { op: "shr" }));
    assert_eq!(ck_u8_from_usize(256, "u8"), Err(Refused::Overflow { op: "u8" }));
    assert_eq!(ck_usize_from_u8(42, "u8_ok"), Ok(42));
    assert_eq!(ck_usize_from_u32(42, "u32_ok"), Ok(42));
    assert_eq!(
        ck_i64_from_usize(usize::MAX, "i64"),
        Err(Refused::Overflow { op: "i64" })
    );
    assert_eq!(
        ck_add_i64(i64::MAX, 1, "i64_add"),
        Err(Refused::Overflow { op: "i64_add" })
    );
    assert_eq!(
        ck_sub_i64(i64::MIN, 1, "i64_sub"),
        Err(Refused::Overflow { op: "i64_sub" })
    );
    assert_eq!(
        ck_neg_i64(i64::MIN, "i64_neg"),
        Err(Refused::Overflow { op: "i64_neg" })
    );
    if usize::BITS > 32 {
        assert_eq!(
            ck_u32(usize::MAX, "u32"),
            Err(Refused::Overflow { op: "u32" })
        );
    }
    assert_eq!(
        ck_mod_add(0, 0, 0),
        Err(Refused::Overflow { op: "ck_mod_add zero modulus" })
    );
    assert_eq!(
        ck_mod_neg(0, 0),
        Err(Refused::Overflow { op: "ck_mod_neg zero modulus" })
    );
    assert!(ck_mod_add(5, 0, 5).is_err());
    assert!(ck_mod_neg(5, 5).is_err());

    // 2. DomainBound refusals
    assert_eq!(
        CompactBij::from_slice(&[0, 1, 2, 3, 4, 5, 6]),
        Err(Refused::DomainBound {
            param: "compact_bij_size",
            given: 7,
            max: 6,
        })
    );
    assert_eq!(
        CompactBij::refl(7),
        Err(Refused::DomainBound {
            param: "compact_bij_size",
            given: 7,
            max: 6,
        })
    );
    assert_eq!(
        BoolTable2::new_checked(16),
        Err(Refused::DomainBound {
            param: "bool_table2_mask",
            given: 16,
            max: 15,
        })
    );
    assert_eq!(
        BoolTable3::new_checked(256),
        Err(Refused::DomainBound {
            param: "bool_table3_mask",
            given: 256,
            max: 255,
        })
    );
    assert_eq!(
        FiniteHFamily::new_checked(Vec::new(), Vec::new()),
        Err(Refused::DomainBound {
            param: "hfamily_objects",
            given: 0,
            max: 8,
        })
    );

    let xor = stage3_xor_obs();
    let fam = FiniteHFamily::new_checked(
        vec![HeteroFamilyObj {
            car_tag: CarrierTypeTag::BoolType,
            res_tag: ReadoutTypeTag::BoolReadout,
            obs: xor.clone(),
        }],
        Vec::new(),
    )
    .expect("valid 1-obj family");
    assert_eq!(
        enumerate_bounded_walks(&fam, 5),
        Err(Refused::DomainBound {
            param: "walk_max_len",
            given: 5,
            max: 4,
        })
    );

    // 3. InvalidModel & witness-mismatch refusals
    assert!(CompactBij::from_slice(&[1, 1]).is_err());
    assert!(CompactBij::from_slice(&[2, 0]).is_err());
    assert!(check_aut_group_coherence(&[], 2, 2).is_err());

    let c0 = CompactWPath::id_cell(0, 2, 2).expect("c0");
    let c1 = CompactWPath::id_cell(1, 2, 2).expect("c1");
    assert!(c0.comp_cell(&c1).is_err());
    assert!(compact_wpath2_between(&c0, &c1).is_err());
    assert!(compact_trans2(&compact_refl2(&c0), &compact_refl2(&c1)).is_err());
    assert!(compact_hcomp2(&compact_refl2(&c0), &compact_refl2(&c1)).is_err());
    assert!(compact_assoc2(&c0, &c1, &c0).is_err());
    assert_eq!(*compact_symm2(&compact_lunitor2(&c0).expect("lu")).right(), c0);
    assert_eq!(*compact_symm2(&compact_runitor2(&c0).expect("ru")).right(), c0);
    assert_eq!(c0.inv_cell(), c0);

    // Negative tests for non-bijective maps, inconsistent inverses, non-zero padding,
    // non-homotopic 2-cells, nonparallel 2-cell endpoints, incomplete Aut(P) groups,
    // and nonzero high-bit `ck_shl_u32`:
    assert_eq!(
        ck_shl_u32(0x8000_0000, 1, "review probe"),
        Err(Refused::Overflow { op: "review probe" })
    );
    assert!(CompactBij::from_parts_checked(2, [0; 6], [0; 6]).is_err());
    assert!(CompactBij::from_parts_checked(2, [1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]).is_err());
    assert!(CompactBij::from_parts_checked(2, [0, 1, 9, 0, 0, 0], [0, 1, 0, 0, 0, 0]).is_err());

    let swap_c0 = CompactWPath::new_checked(
        0,
        0,
        CompactBij::from_slice(&[1, 0]).expect("swap"),
        CompactBij::refl(2).expect("refl2"),
    )
    .expect("swap_c0");
    assert!(CompactWPath2::from_parts_checked(
        c0,
        swap_c0,
        [0, 1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0],
    )
    .is_err());
    assert!(CompactWPath2::from_parts_checked(
        c0,
        c1,
        [0, 1, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0],
    )
    .is_err());
    // Group coherence rejects singleton non-identity `[swap_c0]` and duplicate `[c0, c0]`:
    assert!(check_aut_group_coherence(&[swap_c0], 2, 2).is_err());
    assert!(check_aut_group_coherence(&[c0, c0], 2, 2).is_err());

    let off = stage3_off_image_obs();
    let id_off = FiniteWPath::id_path(&off).expect("id_off");
    assert!(bit_of_iso(&id_off).is_err());

    let unlawful = Stage3DiffObs::new_checked(2, 2, vec![0, 0, 1, 0], 0b01).expect("wf");
    assert!(FiniteHFamily::new_checked(
        vec![HeteroFamilyObj {
            car_tag: CarrierTypeTag::BoolType,
            res_tag: ReadoutTypeTag::BoolReadout,
            obs: unlawful,
        }],
        Vec::new(),
    )
    .is_err());

    let two_obj = FiniteHFamily::new_checked(
        vec![
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::BoolType,
                res_tag: ReadoutTypeTag::BoolReadout,
                obs: xor.clone(),
            },
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::FinType,
                res_tag: ReadoutTypeTag::FinReadout,
                obs: xor.clone(),
            },
        ],
        vec![
            DeclaredFamilyArrow {
                src: 0,
                tgt: 1,
                iso: FiniteWPath::id_path(&xor).expect("id"),
            },
            DeclaredFamilyArrow {
                src: 0,
                tgt: 1,
                iso: FiniteWPath::new_checked(xor.clone(), xor, vec![1, 0], vec![0, 1])
                    .expect("neg"),
            },
        ],
    )
    .expect("two_obj");

    let w0 = FiniteWalk::nil(&two_obj, 0).expect("w0");
    let w1 = FiniteWalk::nil(&two_obj, 1).expect("w1");
    assert!(w0.append(&w1).is_err());
    assert!(verify_respects_equations(&two_obj, &[WalkEquation { left: w0, right: w1 }]).is_err());

    let f0 = FiniteWalk::one_fwd(&two_obj, 0).expect("f0");
    let f1 = FiniteWalk::one_fwd(&two_obj, 1).expect("f1");
    assert_eq!(
        related_closure_checked(&two_obj, &[WalkEquation { left: f1, right: f0 }], 2),
        Err(Refused::CarrierWitnessMismatch {
            equation_idx: 0,
            carrier_point: 0,
            left_img: 1,
            right_img: 0,
        })
    );

    // 4. Unsorted / mismatched-tag `check_aut_group_coherence` and `FiniteHFamily` endpoint refusals
    assert!(check_aut_group_coherence(&[c1], 2, 2).is_err());
    let swap_cell = CompactWPath::new_checked(
        0,
        0,
        CompactBij::from_slice(&[1, 0]).expect("swap"),
        CompactBij::refl(2).expect("refl2"),
    )
    .expect("swap_cell");
    assert!(check_aut_group_coherence(&[swap_cell, c0], 2, 2).is_err());

    let xor2 = stage3_xor_obs();
    let off2 = stage3_off_image_obs();
    let id_xor2 = FiniteWPath::id_path(&xor2).expect("id_xor2");
    assert!(FiniteHFamily::new_checked(
        vec![HeteroFamilyObj {
            car_tag: CarrierTypeTag::BoolType,
            res_tag: ReadoutTypeTag::BoolReadout,
            obs: off2.clone(),
        }],
        vec![DeclaredFamilyArrow {
            src: 0,
            tgt: 0,
            iso: id_xor2.clone(),
        }],
    )
    .is_err());

    // Struct-literal FiniteHFamily and BoolTable2 bypasses are refused at every entry point:
    let forged_fam = FiniteHFamily {
        objects: vec![HeteroFamilyObj {
            car_tag: CarrierTypeTag::BoolType,
            res_tag: ReadoutTypeTag::BoolReadout,
            obs: off2,
        }],
        arrows: vec![DeclaredFamilyArrow {
            src: 0,
            tgt: 0,
            iso: id_xor2,
        }],
    };
    assert!(omega_codex_kernels::spine::information::higher_categories_stage4::enumerate_natural_sections(&forged_fam).is_err());
    assert!(related_closure_checked(&forged_fam, &[], 0).is_err());

    let bad_b2 = BoolTable2 { mask: 0x10 };
    assert_eq!(
        bad_b2.eval(false, false),
        Err(Refused::DomainBound {
            param: "bool_table2_mask",
            given: 16,
            max: 15,
        })
    );
    assert!(coboundary_of_table2(bad_b2).is_err());
    assert!(rebracket_associator_wpath(bad_b2, strict_zero_table3()).is_err());
}
