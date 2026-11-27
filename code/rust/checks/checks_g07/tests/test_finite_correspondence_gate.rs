//! Finite checks for Gate 0 (`H_correspondence`, `DER-15009`), Rust module
//! `omega_codex_kernels::spine::information::finite_correspondence_gate`.
//!
//! Scope: generic finite translation-descent and collision auditing, positive
//! shared-schema binary status vs domain-tag collision, exhaustive `14,400`-pair
//! `S_5` and `144`-pair `SO(4, Z)` `foldTurn4` abelian-shadow collisions plus
//! `twoGenBouquetGraph` zero-tally check (`DER-14701`), exact graph-cut profiles
//! on `W_6`, `K_5`, and the `380`-interval HaPPY patch (`BlackHoles.HappyMincut`),
//! admissible Regge squared-link collisions and `TFQM@8938928218` port replay,
//! typed [`Refused`] paths, and zero floats.

use omega_codex_kernels::spine::information::finite_correspondence_gate::{
    audit_finite_translation, audit_nonabelian_shadow_collisions,
    audit_regge_to_cut_correspondence, ck_add_i128, ck_div_i128, ck_mul_i128, ck_neg_i128,
    ck_sub_usize, sq_area_subdivision_defect, sq_area_subdivision_sum,
    verify_commutator_plaquette_exact_shadow, CheckedRat, CollisionWitness, GraphCutPresentation,
    Perm5, Refused, ReggeSqLinkPres, TriSqLinks, V4, MAX_BOUQUET_GRID_BOUND, MAX_REGGE_HINGES,
    MAX_TRANSLATION_CARRIER,
};
use omega_codex_kernels::spine::information::happy_mincut::mincut_by_search;

#[test]
fn gate0_finite_translation_descent_and_shared_schema_boundary() {
    // Positive factoring: binary status of 4 systems (`r12 0`, `r12`, `mpTarget`, `mpEvenTarget`).
    let status_images = [true, false, true, false];
    let status_readout = [1i128, 0, 1, 0];
    let pos = audit_finite_translation(&status_images, &status_readout).expect("status audit");
    assert_eq!(pos.carrier_len, 4);
    assert!(pos.factors_through);
    assert!(pos.collisions.is_empty());
    let dec = pos.decoder.expect("status decoder");
    assert_eq!(dec.get(&true), Some(&1));
    assert_eq!(dec.get(&false), Some(&0));

    // Collision on finer domain-tag readout (`0` = reasoning, `1` = QM contextuality).
    let domain_tag = [0i128, 0, 1, 1];
    let neg = audit_finite_translation(&status_images, &domain_tag).expect("domain tag audit");
    assert!(!neg.factors_through);
    assert!(neg.decoder.is_none());
    assert_eq!(
        neg.collisions,
        vec![
            CollisionWitness { left: 0, right: 2 },
            CollisionWitness { left: 1, right: 3 },
        ]
    );

    // Retaining the full index recovers every readout without collision.
    let faithful = audit_finite_translation(&[0usize, 1, 2, 3], &domain_tag).expect("faithful");
    assert!(faithful.factors_through);
    assert!(faithful.collisions.is_empty());
}

#[test]
fn gate0_nonabelian_frame_curvature_shadow_collisions() {
    let audit = audit_nonabelian_shadow_collisions(5).expect("nonabelian shadow audit");
    assert_eq!(audit.s5_total_pairs, 14_400);
    assert_eq!(audit.s5_flat_pairs, 840);
    assert_eq!(audit.s5_curved_pairs, 13_560);
    assert_eq!(audit.s5_curved_invisible_to_abelian_shadows, 13_560);
    assert!(audit.s5_all_commutators_even_parity);

    // Witness (1a): [swap01Bij, z5WitnessBij] = (0 1 2) = [1, 2, 0, 3, 4].
    assert_eq!(audit.swap01_z5_commutator, Perm5([1, 2, 0, 3, 4]));
    assert_eq!(audit.swap01_z5_commutator.parity(), Ok(false));

    // Witness (1b): [affineFlip01Bij, z5WitnessBij] = (0 4)(1 2) = [4, 2, 1, 3, 0].
    assert_eq!(audit.affine_flip01_z5_commutator, Perm5([4, 2, 1, 3, 0]));
    assert_eq!(audit.affine_flip01_z5_commutator.parity(), Ok(false));

    // Witness (1c): [fold01Bij, fold02Bij](e4_1) = -e4_0 = (-1, 0, 0, 0).
    assert_eq!(
        audit.fold4_commutator_on_e1,
        V4::E0.neg().expect("-e4_0")
    );
    assert_eq!(audit.fold4_distinct_operator_pairs, 144);
    assert_eq!(audit.fold4_flat_pairs, 48);
    assert_eq!(audit.fold4_curved_pairs, 96);
    assert_eq!(audit.fold4_curved_invisible_to_abelian_shadows, 96);

    // Witness (1d): twoGenBouquetGraph commutator walk tallies 0 for all 121 grid cochains.
    assert_eq!(audit.bouquet_grid_checked, 121);
    assert!(audit.bouquet_all_tallies_zero);

    // Explicit Fin 2 ReportDescent collision replay for both S_5 and V4 witnesses.
    let z5_fin2 = audit_finite_translation(
        &[(0i128, false), (0i128, false)],
        &[0i128, i128::from(audit.swap01_z5_commutator.0[0])],
    )
    .expect("z5 fin2");
    assert!(!z5_fin2.factors_through);
    assert_eq!(z5_fin2.collisions, vec![CollisionWitness { left: 0, right: 1 }]);

    let fold4_fin2 = audit_finite_translation(
        &[(0i128, false), (0i128, false)],
        &[V4::E1.w, audit.fold4_commutator_on_e1.w],
    )
    .expect("fold4 fin2");
    assert!(!fold4_fin2.factors_through);
    assert_eq!(fold4_fin2.collisions, vec![CollisionWitness { left: 0, right: 1 }]);

    // Plaquette abelian shadow exactness for arbitrary integer shadow values.
    for (a, b) in [(-7i128, 13), (0, 0), (42, -19), (1000, -1000)] {
        assert_eq!(verify_commutator_plaquette_exact_shadow(a, b), Ok(true));
    }
}

#[test]
fn gate0_regge_to_cut_correspondence_and_tfqm_port_replay() {
    let audit = audit_regge_to_cut_correspondence().expect("regge-to-cut audit");
    assert_eq!(audit.w6_cut_profile, vec![3, 4, 5, 4, 3]);
    assert_eq!(audit.k5_cut_profile, vec![4, 6, 6, 4]);
    assert_eq!(audit.happy_total_intervals, 380);
    assert_eq!(audit.happy_mincut_histogram, [50, 90, 110, 100, 30]);

    assert_eq!(audit.flat_hex_area_sq, CheckedRat::new(9, 8).unwrap());
    assert_eq!(audit.curved_hex_area_sq, CheckedRat::new(3, 2).unwrap());
    assert_eq!(audit.flat_hex_apex_dot, CheckedRat::from_i128(3));
    assert_eq!(audit.curved_hex_apex_dot, CheckedRat::from_i128(0));
    assert_eq!(audit.ortho_pentatope_area_sq, CheckedRat::new(9, 2).unwrap());
    assert_eq!(
        audit.regular_pentatope_area_sq,
        CheckedRat::new(15, 8).unwrap()
    );

    assert!(audit.hex_area_collision);
    assert!(audit.hex_apex_dot_collision);
    assert!(audit.hex_deficit_collision);
    assert!(audit.pentatope_metric_collision);
    assert!(audit.pentatope_holonomy_collision);
    assert!(audit.happy_fixed_bg_collision);
    assert!(!audit.uniform_hinge_to_bond_exists);

    // Integer-scaled 16 * totalAreaSq on W_6 collision pair: 18 vs 24.
    let s16 = CheckedRat::from_i128(16);
    assert_eq!(
        audit.flat_hex_area_sq.mul(s16),
        Ok(CheckedRat::from_i128(18))
    );
    assert_eq!(
        audit.curved_hex_area_sq.mul(s16),
        Ok(CheckedRat::from_i128(24))
    );

    // Ported TFQM@8938928218 midpoint and barycentric squared-area subdivision witnesses.
    let r1 = CheckedRat::from_i128(1);
    let half = CheckedRat::new(1, 2).unwrap();
    assert_eq!(
        sq_area_subdivision_sum(r1, CheckedRat::from_i128(4)),
        CheckedRat::new(1, 4)
    );
    assert_eq!(
        sq_area_subdivision_sum(r1, CheckedRat::from_i128(16)),
        CheckedRat::new(1, 16)
    );
    assert_eq!(
        sq_area_subdivision_sum(r1, CheckedRat::from_i128(64)),
        CheckedRat::new(1, 64)
    );
    assert_eq!(
        sq_area_subdivision_sum(half, CheckedRat::from_i128(4)),
        CheckedRat::new(1, 16)
    );
    assert_eq!(
        sq_area_subdivision_sum(half, CheckedRat::from_i128(6)),
        CheckedRat::new(1, 24)
    );
    assert_eq!(audit.right_subdiv_m4_defect, CheckedRat::new(3, 16).unwrap());
    assert_eq!(audit.right_subdiv_m6_defect, CheckedRat::new(5, 24).unwrap());
    assert_eq!(
        sq_area_subdivision_defect(half, CheckedRat::from_i128(4)),
        CheckedRat::new(3, 16)
    );
    assert_eq!(
        sq_area_subdivision_defect(half, CheckedRat::from_i128(6)),
        CheckedRat::new(5, 24)
    );

    // HaPPY subregion mincut variation at fixed background kappa = 0.
    assert_eq!(mincut_by_search(2, 1), 1);
    assert_eq!(mincut_by_search(2, 2), 2);
    assert_eq!(mincut_by_search(2, 3), 3);
    assert_eq!(mincut_by_search(2, 4), 4);
    assert_eq!(mincut_by_search(2, 8), 5);
    assert_eq!(mincut_by_search(0, 4), 1);
}

#[test]
fn gate0_checked_arithmetic_and_refusal_paths() {
    // True mathematical ordering on CheckedRat (regression against lexicographic (num, den) order).
    let neg_half = CheckedRat::new(-1, 2).unwrap();
    let neg_third = CheckedRat::new(-1, 3).unwrap();
    let zero = CheckedRat::from_i128(0);
    let one_third = CheckedRat::new(1, 3).unwrap();
    let two_fifths = CheckedRat::new(2, 5).unwrap();
    let one_half = CheckedRat::new(1, 2).unwrap();
    let three_quarters = CheckedRat::new(3, 4).unwrap();
    let nine_eighths = CheckedRat::new(9, 8).unwrap();
    let three_halves = CheckedRat::new(3, 2).unwrap();
    let fifteen_eighths = CheckedRat::new(15, 8).unwrap();
    let nine_halves = CheckedRat::new(9, 2).unwrap();

    assert!(one_third < one_half);
    assert!(!(one_half < one_third));
    assert!(two_fifths < one_half);
    assert!(neg_half < neg_third);
    assert_eq!(one_third.cmp_checked(one_half), Ok(std::cmp::Ordering::Less));
    assert_eq!(neg_half.cmp_checked(neg_third), Ok(std::cmp::Ordering::Less));
    assert_eq!(two_fifths.cmp_checked(one_half), Ok(std::cmp::Ordering::Less));

    let ordered = [
        neg_half,
        neg_third,
        zero,
        one_third,
        two_fifths,
        one_half,
        three_quarters,
        nine_eighths,
        three_halves,
        fifteen_eighths,
        nine_halves,
    ];
    for w in ordered.windows(2) {
        assert!(w[0] < w[1], "{:?} should be < {:?}", w[0], w[1]);
        assert_eq!(w[0].cmp_checked(w[1]), Ok(std::cmp::Ordering::Less));
    }

    // Extreme cross-multiplication succeeds in Ord (BigInt) and refuses cleanly in cmp_checked (i128).
    let big_a = CheckedRat::new(i128::MAX - 2, 3).unwrap();
    let big_b = CheckedRat::new(i128::MAX - 1, 5).unwrap();
    assert!(big_b < big_a);
    assert_eq!(
        big_a.cmp_checked(big_b),
        Err(Refused::Overflow { op: "rat_cmp_lhs" })
    );

    // Overflow & division-by-zero refusals.
    assert_eq!(
        ck_add_i128(i128::MAX, 1, "ov_add"),
        Err(Refused::Overflow { op: "ov_add" })
    );
    assert_eq!(
        ck_mul_i128(i128::MAX, 2, "ov_mul"),
        Err(Refused::Overflow { op: "ov_mul" })
    );
    assert_eq!(
        ck_neg_i128(i128::MIN, "ov_neg"),
        Err(Refused::Overflow { op: "ov_neg" })
    );
    assert_eq!(
        ck_sub_usize(0, 1, "ov_sub"),
        Err(Refused::Overflow { op: "ov_sub" })
    );
    assert_eq!(
        ck_div_i128(1, 0, "div0"),
        Err(Refused::DivisionByZero { op: "div0" })
    );
    assert_eq!(
        CheckedRat::new(1, 0),
        Err(Refused::DivisionByZero { op: "rat_new" })
    );
    assert_eq!(
        CheckedRat::from_i128(1).div(CheckedRat::from_i128(0)),
        Err(Refused::DivisionByZero { op: "rat_div" })
    );

    // Domain-bound and invalid-model refusals.
    let big_imgs = vec![0u8; MAX_TRANSLATION_CARRIER + 1];
    let big_rds = vec![0u8; MAX_TRANSLATION_CARRIER + 1];
    assert_eq!(
        audit_finite_translation(&big_imgs, &big_rds),
        Err(Refused::DomainBound {
            param: "carrier_len",
            given: MAX_TRANSLATION_CARRIER + 1,
            max: MAX_TRANSLATION_CARRIER,
        })
    );
    assert_eq!(
        audit_finite_translation(&[0u8, 1], &[0u8]),
        Err(Refused::InvalidModel {
            reason: "images_readouts_len_mismatch",
        })
    );
    assert_eq!(
        audit_nonabelian_shadow_collisions(-1),
        Err(Refused::InvalidModel {
            reason: "negative_bouquet_bound",
        })
    );
    assert_eq!(
        audit_nonabelian_shadow_collisions(MAX_BOUQUET_GRID_BOUND + 1),
        Err(Refused::DomainBound {
            param: "bouquet_grid_bound",
            given: usize::try_from(MAX_BOUQUET_GRID_BOUND + 1).unwrap(),
            max: usize::try_from(MAX_BOUQUET_GRID_BOUND).unwrap(),
        })
    );

    // Permutation validation refusals.
    assert_eq!(
        Perm5([0, 0, 2, 3, 4]).validate(),
        Err(Refused::InvalidModel {
            reason: "perm5_duplicate",
        })
    );
    assert_eq!(
        Perm5([0, 1, 2, 3, 5]).validate(),
        Err(Refused::InvalidModel {
            reason: "perm5_out_of_range",
        })
    );

    // Triangle admissibility and hinge-count refusals.
    let r0 = CheckedRat::from_i128(0);
    let r1 = CheckedRat::from_i128(1);
    let r4 = CheckedRat::from_i128(4);
    assert_eq!(
        TriSqLinks { s1: r0, s2: r1, s3: r1 }.validate(0),
        Err(Refused::NonAdmissibleTriangle { index: 0 })
    );
    // Degenerate (1, 1, 4): heron16 = 2*(1 + 4 + 4) - (1 + 1 + 16) = 0 <= 0.
    assert_eq!(
        TriSqLinks { s1: r1, s2: r1, s3: r4 }.validate(2),
        Err(Refused::NonAdmissibleTriangle { index: 2 })
    );

    let bad_pres = ReggeSqLinkPres {
        cut_skeleton: GraphCutPresentation {
            vertex_count: 3,
            link_count: 3,
            hinge_count: 2,
            unit_bond_weight: r1,
            cut_profile: vec![2],
        },
        hinges: vec![TriSqLinks { s1: r1, s2: r1, s3: r1 }],
        declared_deficit_full_turn: r0,
        holonomy_defect: r0,
    };
    assert_eq!(
        bad_pres.validate(),
        Err(Refused::InvalidModel {
            reason: "hinge_count_mismatch",
        })
    );

    let overcap_pres = ReggeSqLinkPres {
        cut_skeleton: GraphCutPresentation {
            vertex_count: 3,
            link_count: 3,
            hinge_count: MAX_REGGE_HINGES + 1,
            unit_bond_weight: r1,
            cut_profile: vec![2],
        },
        hinges: vec![TriSqLinks { s1: r1, s2: r1, s3: r1 }; MAX_REGGE_HINGES + 1],
        declared_deficit_full_turn: r0,
        holonomy_defect: r0,
    };
    assert_eq!(
        overcap_pres.validate(),
        Err(Refused::DomainBound {
            param: "hinges",
            given: MAX_REGGE_HINGES + 1,
            max: MAX_REGGE_HINGES,
        })
    );
}
