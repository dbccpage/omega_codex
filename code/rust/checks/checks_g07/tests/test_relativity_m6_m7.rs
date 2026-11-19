//! Integration checks for Milestone 6 (`DER-12610..12612`) and Milestone 7 (`DER-12710`):
//! `CausalOrder`, `NoSignallingCore`, `MyrheimMeyer`, and `FiniteGravityObstructions`.

use num_traits::Signed;
use omega_codex_kernels::spine::information::causal_order::{
    apply_boost, is_normalized_orthochronous_boost, is_strict_poset, rat_frac, rat_i64, reach_in,
    spacelike, squared_interval, timelike_lt,
};
use omega_codex_kernels::spine::information::finite_gravity_obstructions::{
    count_zp3_closures_of_five_odd_holonomies, dot3, dot4, fold_turn_4, fold_turn_4_v4,
    k5_abelian_bianchi_residual, k5_regge_bone_gradient, open_block_slab_bulk_and_ghy,
    sourced_box_action_residual, two_by_two_plaquette_loop,
};
use omega_codex_kernels::spine::information::myrheim_meyer::{
    classify_dim, diamond_ordering_fraction_closed, diamond_ordering_fraction_enum, hasse_cover,
    mobius_matrix_topological, transitive_closure, zeta_matrix,
};
use omega_codex_kernels::spine::information::no_signalling_core::{
    chsh_num, deterministic_local_box, is_valid_box, pr_box, satisfies_no_signalling,
    signalling_box,
};

#[test]
fn causal_order_cone_boost_invariance_and_spacelike_phenomena() {
    // 3-cycle violates irreflexive reachability in 3 steps
    let cyc3 = vec![
        vec![false, true, false],
        vec![false, false, true],
        vec![true, false, false],
    ];
    assert!(!reach_in(3, &cyc3, 0, 0, 0));
    assert!(reach_in(3, &cyc3, 2, 0, 0));

    // Strict DAG reachability is a strict poset
    let dag3 = vec![
        vec![false, true, false],
        vec![false, false, true],
        vec![false, false, false],
    ];
    let clos = transitive_closure(3, &dag3);
    assert!(is_strict_poset(3, &clos));

    // Boost (5/4, 3/4) preserves forward cone and spacelike separation, yet reverses time on (1, 2)
    let a = rat_frac(5, 4);
    let b = rat_frac(3, 4);
    assert!(is_normalized_orthochronous_boost(&a, &b));

    let e_orig = (rat_i64(0), rat_i64(0));
    let e_b = (rat_i64(1), rat_i64(2));
    let e_c = (rat_i64(2), rat_i64(0));

    // Spacelike non-transitivity: (0,0) ~ (1,2) and (1,2) ~ (2,0), while (0,0) <_timelike (2,0)
    assert!(spacelike(&e_orig, &e_b));
    assert!(spacelike(&e_b, &e_c));
    assert!(!spacelike(&e_orig, &e_c));
    assert!(timelike_lt(&e_orig, &e_c));

    // Boost invariance of timelike_lt and spacelike
    let b_orig = apply_boost(&a, &b, &e_orig);
    let b_b = apply_boost(&a, &b, &e_b);
    let b_c = apply_boost(&a, &b, &e_c);
    assert!(timelike_lt(&b_orig, &b_c));
    assert!(spacelike(&b_orig, &b_b));
    assert_eq!(
        squared_interval(&(&b_b.0 - &b_orig.0), &(&b_b.1 - &b_orig.1)),
        squared_interval(&(&e_b.0 - &e_orig.0), &(&e_b.1 - &e_orig.1))
    );

    // Coordinate-time reversal on spacelike pair (0,0), (1,2): t_B = 1 > 0 -> t'_B = -1/4 < 0
    assert!(e_b.0.is_positive());
    assert_eq!(b_b.0, rat_frac(-1, 4));
}

#[test]
fn no_signalling_pr_box_local_bound_and_signalling_control() {
    for mask in 0u8..16 {
        let loc = deterministic_local_box(mask);
        assert_eq!(is_valid_box(&loc), Some(1));
        assert!(satisfies_no_signalling(&loc));
        assert!(chsh_num(&loc).abs() <= 2);
    }

    let pr = pr_box();
    assert_eq!(is_valid_box(&pr), Some(2));
    assert!(satisfies_no_signalling(&pr));
    assert_eq!(chsh_num(&pr), 8); // CHSH = 8 / 2 = 4 > 2

    let sig = signalling_box();
    assert_eq!(is_valid_box(&sig), Some(1));
    assert!(!satisfies_no_signalling(&sig));
}

#[test]
fn myrheim_meyer_diamond_fraction_classifier_hasse_and_mobius() {
    for n in 2..=20 {
        assert_eq!(
            diamond_ordering_fraction_enum(n),
            diamond_ordering_fraction_closed(n),
            "n={n}"
        );
    }
    assert_eq!(classify_dim(&diamond_ordering_fraction_closed(2)), vec![1]);
    assert_eq!(
        classify_dim(&diamond_ordering_fraction_closed(3)),
        vec![1, 2]
    );
    for n in 4..=30 {
        assert_eq!(classify_dim(&diamond_ordering_fraction_closed(n)), vec![2]);
    }
    assert_eq!(classify_dim(&rat_frac(8, 35)), vec![3]);
    assert_eq!(classify_dim(&rat_frac(1, 10)), vec![4]);

    // 2x2 diamond strict poset on 4 vertices: 0 < 1, 0 < 2, 1 < 3, 2 < 3, 0 < 3
    let rel4 = vec![
        vec![false, true, true, true],
        vec![false, false, false, true],
        vec![false, false, false, true],
        vec![false, false, false, false],
    ];
    let cov = hasse_cover(4, &rel4);
    assert!(!cov[0][3]);
    assert_eq!(transitive_closure(4, &cov), rel4);

    // Mobius * Zeta = Identity
    let mu = mobius_matrix_topological(4, &rel4);
    let zeta = zeta_matrix(4, &rel4);
    assert_eq!(mu[0][3], 1); // 0 -> {1, 2} -> 3 gives +1
    for i in 0..4 {
        for j in 0..4 {
            let prod: i64 = (0..4).map(|k| mu[i][k] * zeta[k][j]).sum();
            assert_eq!(prod, i64::from(i == j));
        }
    }
}

#[test]
fn finite_gravity_obstructions_all_five_checks() {
    // 1. Orthogonal integer frame fold_turn_4 vs non-orthogonal diagonal corners
    let e1 = [1, 0, 0];
    let e2 = [0, 1, 0];
    assert_eq!(dot3(e1, e2), 0);
    assert_eq!(fold_turn_4(e1), e2);
    assert_eq!(
        fold_turn_4(fold_turn_4(fold_turn_4(fold_turn_4(e1)))),
        e1
    );
    assert_ne!(fold_turn_4(fold_turn_4(e1)), e1);
    assert_eq!(dot3([1, 1, 0], [0, 1, 1]), 1);

    // 2 & 3. K_5 Regge bone gradient: zero on box quarter-turn deficits [0; 10], nonzero on [1, 0..0]
    assert_eq!(k5_regge_bone_gradient(&[0; 10]), [0; 10]);
    let mut single_hinge_def = [0i64; 10];
    single_hinge_def[0] = 1;
    let grad = k5_regge_bone_gradient(&single_hinge_def);
    assert_eq!(grad.iter().sum::<i64>(), 3); // triangle 0 touches 3 bones

    // 4. Abelian Bianchi d_2(d_1 omega) == 0 vs non-abelian S_3 5-face Z/3 obstruction (0 of 243)
    let omega = [3, -1, 4, 1, 5, -9, 2, 6, -5, 3];
    assert_eq!(k5_abelian_bianchi_residual(&omega), [0; 5]);
    assert_eq!(count_zp3_closures_of_five_odd_holonomies(), 0);

    // 5. Multi-step 2x2 plaquette loop holonomy telescopes interior edges
    let h = [[2, -5], [7, 11], [-3, 4]];
    let v = [[13, -17, 19], [-23, 29, -31]];
    let (outer, sum_plaq) = two_by_two_plaquette_loop(&h, &v);
    assert_eq!(outer, sum_plaq);

    // 6. 4D box-frame foldTurn4 (four cells -> id, three cells -> quarter turn), GHY open-block
    //    counterterm (8n + 4) + (-(8n + 4)) == 0, and sourced metric-stiffness dichotomy
    let e0 = [1, 0, 0, 0];
    let e1_4 = [0, 1, 0, 0];
    let neg_e0 = [-1, 0, 0, 0];
    let neg_e1 = [0, -1, 0, 0];
    let probe = [3, -5, 7, 11];
    let s1 = fold_turn_4_v4(e0, e1_4, probe);
    let s2 = fold_turn_4_v4(e1_4, neg_e0, s1);
    let s3 = fold_turn_4_v4(neg_e0, neg_e1, s2);
    let s4 = fold_turn_4_v4(neg_e1, e0, s3);
    assert_eq!(dot4(s1, s1), dot4(probe, probe));
    assert_eq!(s4, probe);
    assert_ne!(s3, probe);

    for n in 1..=8 {
        let (bulk, ghy) = open_block_slab_bulk_and_ghy(n);
        assert_eq!(bulk, 8 * (n as i64) + 4);
        assert_eq!(bulk + ghy, 0);
    }

    // Sourced zone dichotomy: when zone_total == source_j, EVERY length assignment L gives 0!
    let zt = [12, 0, 20];
    let j_match = [12, 0, 20];
    assert_eq!(sourced_box_action_residual(&zt, &j_match, &[1, 1, 1]), 0);
    assert_eq!(sourced_box_action_residual(&zt, &j_match, &[99, 7, 42]), 0);
}

#[test]
fn relativity_and_gravity_reject_overflows_and_ragged_relations() {
    // Overflowing setting sum is rejected by is_valid_box rather than wrapping in --release.
    let mut overflow_box = [[[[0i64; 2]; 2]; 2]; 2];
    for x in 0..2 {
        for y in 0..2 {
            overflow_box[x][y][0][0] = i64::MAX;
            overflow_box[x][y][0][1] = 2;
        }
    }
    assert_eq!(is_valid_box(&overflow_box), None);

    // Ragged relation tables and i64::MIN fold negation panic cleanly.
    assert!(std::panic::catch_unwind(|| is_strict_poset(2, &[vec![false]])).is_err());
    assert!(std::panic::catch_unwind(|| hasse_cover(2, &[vec![false, false]])).is_err());
    assert!(std::panic::catch_unwind(|| {
        mobius_matrix_topological(2, &[vec![false, false], vec![true, false]])
    })
    .is_err());
    assert!(std::panic::catch_unwind(|| fold_turn_4([0, i64::MIN, 0])).is_err());
}
