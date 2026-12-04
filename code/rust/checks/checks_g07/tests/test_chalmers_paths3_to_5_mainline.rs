//! Exact zero-float mainline integration replay for Chalmers Unification Paths 3–5:
//! - Path 3 (`DER-16576`): `fm/lean/WitnessedDifference/CechToHolonomyBridge.lean` +
//!   `omega_codex_kernels::spine::information::cech_to_holonomy_bridge`.
//! - Path 4 (`DER-16577`): `fm/lean/WitnessedDifference/DyadicEncounterHandover.lean` +
//!   `omega_codex_kernels::spine::information::dyadic_encounter_handover`.
//! - Path 5 (`DER-16578`): `fm/lean/WitnessedDifference/ReggeRenormalizationGate.lean` +
//!   `omega_codex_kernels::spine::information::regge_renormalization_gate` +
//!   `omega_general_relativity::exact_regge::refinement::freudenthal_refine_16`.
//!
//! Holds on declared `terms` (`Terms`, `supplies_terms`, `holds_on`); does not assert
//! continuum GR, universal empirical law, or live provider trials.

use codex_check_common::repo_root;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use omega_codex_kernels::spine::information::cech_to_holonomy_bridge::{
    c5_mixed_reference_entries, c5_regions, c5_report, c5_stabilizer_expectation,
    c5_stabilizer_raw, ch07_canonical_19_sectors, closed_loop_p_plus_num4, evaluate_ch07_sectors,
    q, regauge_prepared, verify_c5_cech_obstruction, verify_ch07_19_sector_triangle,
    verify_tidal_1296_and_no_z2_hom, C5State, PhaseMu4, PlaquetteConn, QSqrt2,
    Refused as BridgeRefused, S3,
};
use omega_codex_kernels::spine::information::dyadic_encounter_handover::{
    audit_dyadic_handover, check_no_signalling_2x2, coin_table_2x2,
    hostile_drop_survives_nt_bijection_witness, o_coord, q_pub, sig_table_2x2, CANONICAL_SHEET,
    MISMATCHED_SHEET, Refused as HandoverRefused,
};
use omega_codex_kernels::spine::information::regge_renormalization_gate::{
    dyadic_ricci_recovered, irregular_deficit_per_area, shape_regularity_negative_controls,
    tri_sq_holonomy_gate, Refused as RenormRefused, TriSqState,
};
use omega_general_relativity::exact_regge::refinement::freudenthal_refine_16;

fn strip_lean_comments(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut block_depth = 0usize;
    while i < chars.len() {
        let ch = chars[i];
        let next = chars.get(i + 1).copied();
        if block_depth > 0 {
            if ch == '/' && next == Some('-') {
                block_depth += 1;
                i += 2;
            } else if ch == '-' && next == Some('/') {
                block_depth -= 1;
                i += 2;
            } else {
                if ch == '\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if ch == '/' && next == Some('-') {
            block_depth = 1;
            i += 2;
        } else if ch == '-' && next == Some('-') {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else {
            out.push(ch);
            i += 1;
        }
    }
    out
}

fn contains_lean_token(code: &str, token: &str) -> bool {
    let mut start = 0;
    while let Some(rel) = code[start..].find(token) {
        let idx = start + rel;
        let end = idx + token.len();
        let prev_ok = code[..idx]
            .chars()
            .next_back()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_' || c == '.'));
        let next_ok = code[end..]
            .chars()
            .next()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_'));
        if prev_ok && next_ok {
            return true;
        }
        start = idx + token.len().max(1);
    }
    false
}

fn verify_core_only_lean_file(rel_path: &str, required_tokens: &[&str]) {
    let root = repo_root();
    let full_path = root.join(rel_path);
    let raw = std::fs::read_to_string(&full_path)
        .unwrap_or_else(|e| panic!("failed to read {rel_path} at {}: {e}", full_path.display()));
    assert!(
        !raw.contains('\r'),
        "{rel_path} must use LF line endings without CR bytes"
    );
    let code = strip_lean_comments(&raw);
    assert!(!contains_lean_token(&code, "sorry"), "{rel_path}: found sorry");
    assert!(!contains_lean_token(&code, "admit"), "{rel_path}: found admit");
    assert!(!code.contains("sorryAx"), "{rel_path}: found sorryAx");
    assert!(
        !code.contains("Classical.choice"),
        "{rel_path}: found Classical.choice"
    );
    assert!(!code.contains("Mathlib"), "{rel_path}: found Mathlib");
    assert!(
        !code.contains("@[implemented_by") && !code.contains("@[extern"),
        "{rel_path}: found FFI escape"
    );
    assert!(
        !contains_lean_token(&code, "axiom"),
        "{rel_path}: found custom axiom"
    );
    for token in required_tokens {
        assert!(
            contains_lean_token(&code, token),
            "{rel_path} missing expected declaration `{token}`"
        );
    }
}

fn det4_exact(m: &[[BigRational; 4]; 4]) -> BigRational {
    let idx3 = |skip: usize| -> [usize; 3] {
        let mut out = [0usize; 3];
        let mut p = 0;
        for j in 0..4 {
            if j != skip {
                out[p] = j;
                p += 1;
            }
        }
        out
    };
    let mut sum = BigRational::zero();
    for c in 0..4 {
        let cols = idx3(c);
        let sub =
            &m[1][cols[0]] * (&m[2][cols[1]] * &m[3][cols[2]] - &m[2][cols[2]] * &m[3][cols[1]])
                - &m[1][cols[1]]
                    * (&m[2][cols[0]] * &m[3][cols[2]] - &m[2][cols[2]] * &m[3][cols[0]])
                + &m[1][cols[2]]
                    * (&m[2][cols[0]] * &m[3][cols[1]] - &m[2][cols[1]] * &m[3][cols[0]]);
        let term = &m[0][c] * sub;
        if c % 2 == 0 {
            sum += term;
        } else {
            sum -= term;
        }
    }
    sum
}

fn signed_volume_4_exact(simplex: &[[BigRational; 4]; 5]) -> BigRational {
    let mut edges = std::array::from_fn(|_| std::array::from_fn(|_| BigRational::zero()));
    for i in 0..4 {
        for j in 0..4 {
            edges[i][j] = &simplex[i + 1][j] - &simplex[0][j];
        }
    }
    det4_exact(&edges) / BigRational::from_integer(BigInt::from(24))
}

#[test]
fn path3_to_5_lean_hygiene_and_declarations_hold() {
    verify_core_only_lean_file(
        "fm/lean/WitnessedDifference/ChalmersCoreBridge.lean",
        &[
            "s3_group_and_conjugacy_laws",
            "core_mRefl_108_transition_count",
            "hol_regauge_conjugation",
            "evalS3_conj_fixed_eq",
            "core_enacted_carrier_pi_shadow_commutation_and_erasure",
            "core_publicly_grounded_bridge_preserves_null_lifts",
            "core_bare_shadow_terms_zero_leak",
            "chalmers_core_bridge_obstruction_witness",
        ],
    );
    verify_core_only_lean_file(
        "fm/lean/WitnessedDifference/CechToHolonomyBridge.lean",
        &[
            "c5_equal_reports",
            "c5_parity_class_nonzero",
            "c5_retraction_defect",
            "ch07_19_sector_triangle_bounds",
            "gr_tidal_loop_regauge_invariant",
            "no_z2_hom_detects_s3_commutator",
            "cech_to_holonomy_bridge",
            "hostile_drop_qmPhaseTerms_collapses_ghz_and_c5",
            "hostile_drop_grHolonomyTerms_collapses_tidal_detector",
        ],
    );
    verify_core_only_lean_file(
        "fm/lean/WitnessedDifference/DyadicEncounterHandover.lean",
        &[
            "dyadic_public_insufficiency",
            "dyadic_sealed_descends_and_needs_two_bits",
            "dyadic_handover_coord_vs_stalk",
            "hostile_drop_survives_nt_bijection",
            "hostile_drop_all_null_quantified",
            "hostile_drop_shared_sheet_terms",
            "hostile_drop_no_signalling",
            "hostile_drop_verdict_certificate_dark_twin",
        ],
    );
    verify_core_only_lean_file(
        "fm/lean/WitnessedDifference/ReggeRenormalizationGate.lean",
        &[
            "m6_renorm_uv_regulator",
            "hostile_drop_shape_regularity_refinement_dichotomy",
            "hostile_drop_triSqLinks_and_f02_shadow_gate",
        ],
    );
}

#[test]
fn path3_cech_to_holonomy_replay_and_refusals() {
    let regions = c5_regions();
    assert_eq!(regions.len(), 15);
    let rep_graph = c5_report(C5State::Graph);
    let rep_mixed = c5_report(C5State::Mixed);
    let rep_ref = c5_mixed_reference_entries();
    assert_eq!(rep_graph.len(), 180);
    assert_eq!(rep_graph, rep_mixed);
    assert_eq!(rep_graph, rep_ref);
    for ctx in 0..5 {
        assert_eq!(c5_stabilizer_raw(C5State::Graph, ctx).unwrap(), 32);
        assert_eq!(c5_stabilizer_raw(C5State::Mixed, ctx).unwrap(), 0);
        assert_eq!(
            c5_stabilizer_expectation(C5State::Graph, ctx).unwrap(),
            BigRational::from_integer(BigInt::from(1))
        );
        assert_eq!(
            c5_stabilizer_expectation(C5State::Mixed, ctx).unwrap(),
            BigRational::zero()
        );
    }
    assert_eq!(
        c5_stabilizer_raw(C5State::Graph, 5),
        Err(BridgeRefused::InvalidContextIndex { index: 5 })
    );
    assert_eq!(
        verify_c5_cech_obstruction().unwrap(),
        [false, false, false, false, true]
    );
    let (l1, p_succ, mixed) = verify_ch07_19_sector_triangle().unwrap();
    assert_eq!(mixed, 32);
    assert_eq!(
        l1,
        QSqrt2::new(q(1, 4).unwrap(), q(3, 4).unwrap())
    );
    assert_eq!(
        p_succ,
        QSqrt2::new(q(9, 16).unwrap(), q(3, 16).unwrap())
    );
    let mut bad = ch07_canonical_19_sectors();
    bad[0].w64 = 0;
    assert!(matches!(
        evaluate_ch07_sectors(&bad),
        Err(BridgeRefused::NegativeSectorWeight { index: 0 })
    ));
    assert_eq!(verify_tidal_1296_and_no_z2_hom().unwrap(), (1296, 2));

    // Finding 5 regression: preparation-aware transposition detector values for base_qutrit = 0
    // and gauge covariance across regauge_prepared.
    let single_s01 = PlaquetteConn {
        u01: S3::S01,
        u12: S3::E,
        u23: S3::E,
        u30: S3::E,
    };
    let single_s12 = PlaquetteConn {
        u01: S3::E,
        u12: S3::S12,
        u23: S3::E,
        u30: S3::E,
    };
    assert_eq!(closed_loop_p_plus_num4(single_s01, 0, PhaseMu4::P1), Ok(2));
    assert_eq!(closed_loop_p_plus_num4(single_s01, 0, PhaseMu4::M1), Ok(2));
    assert_eq!(closed_loop_p_plus_num4(single_s12, 0, PhaseMu4::P1), Ok(4));
    assert_eq!(closed_loop_p_plus_num4(single_s12, 0, PhaseMu4::M1), Ok(0));
    let (rg_s12, rq_s12) =
        regauge_prepared(single_s12, 0, S3::C012, S3::S01, S3::S12, S3::S02).unwrap();
    assert_eq!(
        closed_loop_p_plus_num4(rg_s12, rq_s12, PhaseMu4::P1),
        Ok(4)
    );
    assert_eq!(
        closed_loop_p_plus_num4(rg_s12, rq_s12, PhaseMu4::M1),
        Ok(0)
    );
    assert_eq!(
        closed_loop_p_plus_num4(single_s01, 3, PhaseMu4::P1),
        Err(BridgeRefused::InvalidQutrit { value: 3 })
    );
}

#[test]
fn path4_dyadic_handover_replay_and_refusals() {
    let summary = audit_dyadic_handover().unwrap();
    assert_eq!(summary.pub_collision_corners, [0, 1, 4, 5]);
    assert_eq!(summary.distinct_codes_on_pub_fiber, 4);
    assert!(summary.sealed_descends_all_16);
    assert_eq!(summary.dark_copy_states_checked, 64);
    assert_eq!(summary.stalk_distinct_values_on_fixed_sealed, 4);

    assert_eq!(hostile_drop_survives_nt_bijection_witness(), (true, true));
    assert!(check_no_signalling_2x2(&coin_table_2x2()).unwrap());
    assert!(!check_no_signalling_2x2(&sig_table_2x2()).unwrap());
    let const_1_0 = [[[[0i64, 0], [1, 0]]; 2]; 2];
    assert_eq!(check_no_signalling_2x2(&const_1_0), Ok(true));
    for mask in 0u8..16u8 {
        let mut t = [[[[0i64; 2]; 2]; 2]; 2];
        for x in 0..2 {
            let a = usize::from((mask >> x) & 1);
            for y in 0..2 {
                let b = usize::from((mask >> (2 + y)) & 1);
                t[x][y][a][b] = 1;
            }
        }
        assert_eq!(check_no_signalling_2x2(&t), Ok(true));
    }
    let max_table = [[[[i64::MAX; 2]; 2]; 2]; 2];
    assert_eq!(check_no_signalling_2x2(&max_table), Ok(true));
    assert_eq!(o_coord(CANONICAL_SHEET, MISMATCHED_SHEET, 0).unwrap(), None);
    assert!(matches!(
        q_pub(CANONICAL_SHEET, CANONICAL_SHEET, true, 16),
        Err(HandoverRefused::InvalidTrialIndex { index: 16 })
    ));
}

#[test]
fn path5_regge_renorm_and_freudenthal_16_replay() {
    let r0 = BigRational::from_integer(BigInt::from(7));
    let c_reg = BigRational::new(BigInt::from(3), BigInt::from(2));
    let r1 = dyadic_ricci_recovered(&r0, &c_reg, 1).unwrap();
    let r2 = dyadic_ricci_recovered(&r0, &c_reg, 2).unwrap();
    assert_eq!((&r2 - &r0) * BigRational::from_integer(BigInt::from(4)), &r1 - &r0);

    let kappa = BigRational::new(BigInt::from(1), BigInt::from(3));
    assert_eq!(
        irregular_deficit_per_area(&kappa, 1).unwrap() * BigRational::from_integer(BigInt::from(4)),
        irregular_deficit_per_area(&kappa, 2).unwrap()
    );

    let (cap, lantern, (lo, hi)) = shape_regularity_negative_controls(3, 64, 12).unwrap();
    assert_eq!(cap, BigRational::from_integer(BigInt::from(108)));
    assert_eq!(lantern, BigRational::from_integer(BigInt::from(16)));
    assert!(lo < hi);
    let (_, _, (large_lo, large_hi)) =
        shape_regularity_negative_controls(3, 64, (1u64 << 62) + 1).unwrap();
    assert!(large_lo < large_hi);
    assert!(matches!(
        shape_regularity_negative_controls(3, 63, 12),
        Err(RenormRefused::NonRegularParameter { name: "n_sl", .. })
    ));
    assert_eq!(
        tri_sq_holonomy_gate(TriSqState {
            tri_hol_mod2: [false, false, false],
            sq_hol_mod2: true,
            coupled_links: true,
        }),
        (false, true)
    );

    // Exact 4D Freudenthal 16-refinement volume conservation & degenerate refusal.
    let qz = || BigRational::zero();
    let qo = || BigRational::from_integer(BigInt::from(1));
    let unit_pentatope: [[BigRational; 4]; 5] = [
        [qz(), qz(), qz(), qz()],
        [qo(), qz(), qz(), qz()],
        [qz(), qo(), qz(), qz()],
        [qz(), qz(), qo(), qz()],
        [qz(), qz(), qz(), qo()],
    ];
    let parent_vol = signed_volume_4_exact(&unit_pentatope);
    assert_eq!(parent_vol, BigRational::new(BigInt::from(1), BigInt::from(24)));
    let children = freudenthal_refine_16(&unit_pentatope).expect("non-degenerate refinement");
    assert_eq!(children.len(), 16);
    let mut sum_vol = BigRational::zero();
    let expected_child = &parent_vol / BigRational::from_integer(BigInt::from(16));
    for child in &children {
        let v = signed_volume_4_exact(child);
        assert_eq!(v, expected_child);
        sum_vol += v;
    }
    assert_eq!(sum_vol, parent_vol);

    let degenerate_pentatope: [[BigRational; 4]; 5] = [
        [qz(), qz(), qz(), qz()],
        [qo(), qz(), qz(), qz()],
        [qz(), qo(), qz(), qz()],
        [qo(), qo(), qz(), qz()],
        [qz(), qz(), qo(), qz()],
    ];
    let err = freudenthal_refine_16(&degenerate_pentatope).expect_err("coplanar must fail");
    assert!(
        format!("{err:?}").contains("Degenerate"),
        "expected Degenerate refusal, got {err:?}"
    );
}
