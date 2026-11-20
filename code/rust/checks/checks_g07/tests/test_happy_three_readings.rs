//! Checks for DER-15040..15042 (`BlackHoles.HappyThreeReadings`, Rust module
//! `omega_codex_kernels::spine::information::happy_three_readings`).

use std::cmp::Ordering;
use std::collections::BTreeMap;

use omega_codex_kernels::spine::information::happy_mincut::{boundary_gens, rank_on};
use omega_codex_kernels::spine::information::happy_three_readings::{
    audit_cohomology_gate, audit_d5_orbits, audit_regge_to_cut_scope, build_cut_sides,
    c3_complex, canonical_signed_boundary_gens20, check_cohomology_witness,
    check_happy_baseline_counts, ck_div_i128, ck_get, contract_bell_pair, d5_map_interval,
    d5_map_mask, d5_map_qubit, gf2_rank_u128, resew_sides, run_full_happy_audit,
    run_symplectic_loss_control, run_unfiltered_bell_control, sew_full_happy_patch,
    signed_group_contains, star6_complex, two_loop_one_face_complex, CheckedRat,
    CochainComplexF2, CutRefused, SignedPauli,
};

#[test]
fn signed_pauli_algebra_and_bell_y_transpose_reference() {
    // Exhaustive check of all 16 1-qubit Pauli products P_{x,z} = i^{xz} X^x Z^z
    // against explicit 2x2 matrices over Z[i] (represented as (re, im) pairs).
    let mat = |p: u8| -> [[(i32, i32); 2]; 2] {
        match p {
            0 => [[(1, 0), (0, 0)], [(0, 0), (1, 0)]],   // I
            1 => [[(0, 0), (1, 0)], [(1, 0), (0, 0)]],   // X
            2 => [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]],  // Z
            3 => [[(0, 0), (0, -1)], [(0, 1), (0, 0)]],  // Y
            _ => panic!(),
        }
    };
    let mul_c = |a: (i32, i32), b: (i32, i32)| (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0);
    let add_c = |a: (i32, i32), b: (i32, i32)| (a.0 + b.0, a.1 + b.1);
    let mul_mat = |a: [[(i32, i32); 2]; 2], b: [[(i32, i32); 2]; 2]| -> [[(i32, i32); 2]; 2] {
        let mut out = [[(0, 0); 2]; 2];
        for i in 0..2 {
            for j in 0..2 {
                out[i][j] = add_c(mul_c(a[i][0], b[0][j]), mul_c(a[i][1], b[1][j]));
            }
        }
        out
    };
    let phase_c = |ph: u8| -> (i32, i32) {
        match ph % 4 {
            0 => (1, 0),
            1 => (0, 1),
            2 => (-1, 0),
            3 => (0, -1),
            _ => unreachable!(),
        }
    };

    for p1 in 0..4u8 {
        for p2 in 0..4u8 {
            let a = SignedPauli::from_words(&[p1], 0).unwrap();
            let b = SignedPauli::from_words(&[p2], 0).unwrap();
            let prod = a.mul(&b).unwrap();
            let prod_p = prod.pauli_at(0).unwrap();
            let ph = phase_c(prod.phase);
            let m_prod = mul_mat(mat(p1), mat(p2));
            let m_rhs = mat(prod_p);
            for i in 0..2 {
                for j in 0..2 {
                    assert_eq!(m_prod[i][j], mul_c(ph, m_rhs[i][j]), "p1={p1}, p2={p2}");
                }
            }
        }
    }

    // Sew 6 signed pentagons -> exact canonical signed generators & unsigned row space
    let ref_gens = canonical_signed_boundary_gens20().unwrap();
    let sewn = sew_full_happy_patch(true).unwrap();
    assert_eq!(sewn.len(), 20);
    for a in &sewn {
        assert!(a.is_hermitian());
        for b in &sewn {
            assert!(a.commutes(b).unwrap());
        }
    }
    for g in &ref_gens {
        assert!(signed_group_contains(&sewn, g).unwrap());
    }
    for g in &sewn {
        assert!(signed_group_contains(&ref_gens, g).unwrap());
    }

    // Forgetting phases matches unsigned boundary_gens row space of rank 20
    let unsigned_ref = boundary_gens();
    assert_eq!(rank_on(&unsigned_ref, &|_| true), 20);
    let mut sewn_bits = Vec::new();
    for g in &sewn {
        let mut v = 0u128;
        for q in 0..20 {
            let p = g.pauli_at(q).unwrap();
            if (p & 1) != 0 {
                v |= 1u128 << (2 * q);
            }
            if (p & 2) != 0 {
                v |= 1u128 << (2 * q + 1);
            }
        }
        sewn_bits.push(v);
    }
    assert_eq!(gf2_rank_u128(&sewn_bits, 40).unwrap(), 20);

    // Dropping Y^T = -Y breaks re-sewn signs on (start=0, len=10, mask=6)
    let sides = build_cut_sides(0, 10, 6, true).unwrap();
    let resew_good = resew_sides(&sides, true).unwrap();
    for g in &ref_gens {
        assert!(signed_group_contains(&resew_good, g).unwrap());
    }
    let resew_bad = resew_sides(&sides, false).unwrap();
    let bad_count = ref_gens
        .iter()
        .filter(|g| !signed_group_contains(&resew_bad, g).unwrap())
        .count();
    assert!(bad_count > 0, "dropping Y^T = -Y must flip re-sewn signs");
}

#[test]
fn mandatory_calibrations_and_discriminating_controls() {
    // 1. Unfiltered Bell wires (c = 1..=5)
    for c in 1..=5 {
        let r = run_unfiltered_bell_control(c).unwrap();
        assert_eq!((r.c_grav, r.s_qm, r.m_partner, r.dim_e, r.dim_ker_f), (c, c, c, c, 0));
        assert_eq!((r.u, r.v, r.h, r.t), (0, 0, 0, 0));
        assert_eq!((r.m_0, r.r_0_all, r.d_0_all, r.r_0_b, r.d_0_b), (c, c, 0, c, 0));
    }

    // 2. Two-wire symplectic-loss control: U = <X_1>, V = <Z_1 X_2> -> c=2, S=1, M_partner=0
    let symp = run_symplectic_loss_control().unwrap();
    assert_eq!(symp.c_grav, 2);
    assert_eq!((symp.u, symp.v, symp.h, symp.t), (1, 1, 0, 1));
    assert_eq!(symp.s_qm, 1);
    assert_eq!(symp.dim_e, 0);
    assert_eq!(symp.m_partner, 0);
    assert_ne!(symp.m_partner, symp.s_qm);

    // 3. Zero contraction refusal check: contracting |0><0| across |Phi+> with X stabilizer flip
    // Create two 2-qubit states with opposite Z signs (+Z0 and -Z0) on wire 0, then contract!
    let bad_bell = vec![
        SignedPauli::from_words(&[2, 0], 0).unwrap(), // + Z_0
        SignedPauli::from_words(&[0, 2], 2).unwrap(), // - Z_1
    ];
    assert_eq!(
        contract_bell_pair(&bad_bell, 0, 1, true),
        Err(CutRefused::ZeroContraction {
            wire: 0,
            check: "B_Z",
        })
    );
}

#[test]
fn full_380_interval_and_410_minimizer_joint_audit() {
    let (total, eq, def, min_pairs) = check_happy_baseline_counts().unwrap();
    assert_eq!((total, eq, def, min_pairs), (380, 340, 40, 410));

    let rows = run_full_happy_audit().unwrap();
    assert_eq!(rows.len(), 410);

    // First mismatch in frozen allIntervals380 (start, len) order: (0, 10), S=3, c=4
    let first_start_len = rows.iter().find(|r| r.s_qm != r.c_grav).unwrap();
    assert_eq!(
        (first_start_len.start, first_start_len.len, first_start_len.s_qm, first_start_len.c_grav),
        (0, 10, 3, 4)
    );

    // First mismatch in (len, start) order: (2, 8), S=4, c=5
    let first_len_start = rows
        .iter()
        .filter(|r| r.s_qm != r.c_grav)
        .min_by_key(|r| (r.len, r.start, r.mask))
        .unwrap();
    assert_eq!(
        (first_len_start.start, first_len_start.len, first_len_start.s_qm, first_len_start.c_grav),
        (2, 8, 4, 5)
    );

    // Check additive decompositions, M_partner == S_QM, M_comp control, and mechanism counts
    let mut by_interval: BTreeMap<(usize, usize), Vec<_>> = BTreeMap::new();
    let mut def_pairs = 0usize;
    let mut mech_a = 0usize;
    let mut mech_b = 0usize;
    let mut mech_c_b = 0usize;
    let mut mech_c_e = 0usize;
    let mut mech_c_ab = 0usize;
    let mut mech_d = 0usize;

    for r in &rows {
        // Additive partner-memory and symplectic decompositions
        assert_eq!(r.c_grav, r.m_partner + (r.c_grav - r.dim_e) + r.dim_ker_f);
        assert_eq!(r.c_grav, r.s_qm + r.u + r.v - r.h - r.t);
        assert_eq!(r.joint_rank_qt, r.l_b_dim + r.m_partner);
        assert_eq!(r.m_partner, r.s_qm);
        assert_eq!(r.m_comp, r.len - r.s_qm);
        assert!(r.z_x0_feasible);

        if r.s_qm + 1 == r.c_grav {
            def_pairs += 1;
            if r.c_grav - r.dim_e == 1 {
                mech_a += 1;
            }
            if r.dim_ker_f == 1 {
                mech_b += 1;
            }
            if r.d_0_b > 0 {
                mech_c_b += 1;
                assert!(r.b_collision_vec.is_some());
            }
            if r.d_0_e > 0 {
                mech_c_e += 1;
                assert!(r.e_collision_vec.is_some());
            }
            if r.d_0_all > 0 {
                mech_c_ab += 1;
            }
            if r.t > 0 {
                mech_d += 1;
            }
        }
        by_interval.entry((r.start, r.len)).or_default().push(r);
    }

    assert_eq!(by_interval.len(), 380);
    assert_eq!(def_pairs, 70);
    assert_eq!((mech_a, mech_b, mech_c_b, mech_c_e, mech_c_ab, mech_d), (70, 0, 35, 70, 0, 0));

    // Tie-sensitivity audit
    let mut tied_intervals = 0usize;
    let mut tie_m_partner = 0usize;
    let mut tie_e_kerf = 0usize;
    let mut tie_uv = 0usize;
    let mut tie_b_cl = 0usize;
    for group in by_interval.values() {
        if group.len() > 1 {
            tied_intervals += 1;
            let r0 = group[0];
            if group.iter().any(|r| r.m_partner != r0.m_partner) {
                tie_m_partner += 1;
            }
            if group.iter().any(|r| (r.dim_e, r.dim_ker_f) != (r0.dim_e, r0.dim_ker_f)) {
                tie_e_kerf += 1;
            }
            if group.iter().any(|r| (r.u, r.v) != (r0.u, r0.v)) {
                tie_uv += 1;
            }
            if group.iter().any(|r| (r.r_0_b, r.d_0_b) != (r0.r_0_b, r0.d_0_b)) {
                tie_b_cl += 1;
            }
        }
    }
    assert_eq!((tied_intervals, tie_m_partner, tie_e_kerf, tie_uv, tie_b_cl), (30, 0, 0, 30, 30));

    // Control 3: M_comp = |A| - S_QM(A) parity disagreement on all 200 odd intervals (>= 160), first at (0, 1)
    let mut odd_disagree = 0usize;
    let mut odd_eq_disagree = 0usize;
    let mut first_comp_disagree = None;
    for (&(s, l), group) in &by_interval {
        let r = group[0];
        if (r.m_comp % 2) != (r.s_qm % 2) {
            odd_disagree += 1;
            if r.s_qm == r.c_grav {
                odd_eq_disagree += 1;
            }
            if first_comp_disagree.is_none() {
                first_comp_disagree = Some((s, l, r.m_comp, r.s_qm));
            }
        }
    }
    assert!(odd_disagree >= 160);
    assert_eq!((odd_disagree, odd_eq_disagree), (200, 180));
    assert_eq!(first_comp_disagree, Some((0, 1, 0, 1)));
}

#[test]
fn cohomology_gate_d5_orbits_covariance_and_checked_rat() {
    // 1. Strict cohomology gate (positive controls, star_6 exhaustive negative, and Finding 2 malformed-dim rejection)
    let (im_len, total_c1, c3_valid) = audit_cohomology_gate().unwrap();
    assert_eq!((im_len, total_c1, c3_valid), (32, 32, true));
    assert_eq!(
        check_cohomology_witness(&c3_complex(), &[true, false, false], &[true, true, true]),
        Ok(true)
    );
    assert_eq!(
        check_cohomology_witness(
            &two_loop_one_face_complex(),
            &[false, false, false, true, false],
            &[false, false, true, true, true],
        ),
        Ok(true)
    );
    let star6 = star6_complex();
    assert!(star6.check_shapes());
    for z_mask in 0u8..32 {
        let z: Vec<bool> = (0..5).map(|i| ((z_mask >> i) & 1) == 1).collect();
        for w_mask in 0u8..32 {
            let w: Vec<bool> = (0..5).map(|i| ((w_mask >> i) & 1) == 1).collect();
            assert_eq!(check_cohomology_witness(&star6, &z, &w), Ok(false));
        }
    }
    // Finding 2 regression: malformed complex where d0 has 3 rows (> n1 = 2) and d1 row has 3 cols (> n1 = 2)
    // must be rejected rather than silently truncated.
    let malformed = CochainComplexF2 {
        n0: 1,
        n1: 2,
        n2: 1,
        d0: vec![vec![true], vec![false], vec![true]],
        d1: vec![vec![true, false, true]],
    };
    assert!(!malformed.check_shapes());
    assert_eq!(
        check_cohomology_witness(&malformed, &[false, true], &[false, true]),
        Ok(false)
    );

    // 2. D_5 orbits and covariance across all 10 group elements
    let rows = run_full_happy_audit().unwrap();
    let (all_sizes, def_sizes, cz_sizes) = audit_d5_orbits(&rows).unwrap();
    assert_eq!(all_sizes.into_iter().collect::<Vec<_>>(), vec![5, 10]);
    assert_eq!(def_sizes, vec![10, 10, 5, 10, 5]);
    assert_eq!(cz_sizes, vec![10, 20, 10]);

    // Check D_5 covariance across all 410 minimizer pairs and all 10 elements of D_5
    let row_map: BTreeMap<(usize, usize, u8), _> = rows
        .iter()
        .map(|r| ((r.start, r.len, r.mask), r))
        .collect();
    for r in &rows {
        for k in 0..5 {
            for &refl in &[false, true] {
                let (s2, l2) = d5_map_interval(k, refl, r.start, r.len).unwrap();
                let m2 = d5_map_mask(k, refl, r.mask).unwrap();
                let r2 = row_map.get(&(s2, l2, m2)).expect("covariant minimizer pair");
                assert_eq!(
                    (r.c_grav, r.s_qm, r.m_partner, r.dim_e, r.dim_ker_f, r.u, r.v, r.h, r.t, r.r_0_b, r.d_0_b),
                    (r2.c_grav, r2.s_qm, r2.m_partner, r2.dim_e, r2.dim_ker_f, r2.u, r2.v, r2.h, r2.t, r2.r_0_b, r2.d_0_b)
                );
            }
        }
    }

    // Off-by-one reflection fails deficit invariance!
    let (bad_s, bad_l) = ((19 + 20 - 2) % 20, 8usize);
    assert!(
        rows.iter().find(|r| r.start == bad_s && r.len == bad_l && r.s_qm + 1 == r.c_grav).is_none(),
        "off-by-one reflection (b - s, len) must not map (2, 8) to a deficit interval"
    );

    // Verify D_5 qubit map is a bijection preserving signed stabilizer group
    let ref_gens = canonical_signed_boundary_gens20().unwrap();
    for k in 0..5 {
        for &refl in &[false, true] {
            let mut order = Vec::with_capacity(20);
            for q in 0..20 {
                order.push(d5_map_qubit(k, refl, q).unwrap());
            }
            for g in &ref_gens {
                let mapped = g.remap(&order).unwrap();
                assert!(signed_group_contains(&ref_gens, &mapped).unwrap());
            }
        }
    }

    // 3. CheckedRat arithmetic, private-field invariants via accessors, BigInt ordering, and error paths
    let red_pos = CheckedRat::new(2, 4).unwrap();
    assert_eq!((red_pos.num(), red_pos.den()), (1, 2));
    let red_neg = CheckedRat::new(2, -4).unwrap();
    assert_eq!((red_neg.num(), red_neg.den()), (-1, 2));
    let r1 = CheckedRat::new(1, 3).unwrap();
    let r2 = CheckedRat::new(1, 2).unwrap();
    let r3 = CheckedRat::new(-1, 2).unwrap();
    let r4 = CheckedRat::new(-1, 3).unwrap();
    assert!(r1 < r2);
    assert!(r3 < r4);
    assert_eq!(r1.cmp_checked(r2), Ok(Ordering::Less));
    // CFT vs stabilizer Rényi defect at n = 2, 3, 4: ((n - 1) / (2 * n)) * S_1
    let defect_at = |n: i128, s1: i128| -> CheckedRat {
        let num = CheckedRat::new(n - 1, 1).unwrap();
        let den = CheckedRat::new(2 * n, 1).unwrap();
        let s = CheckedRat::new(s1, 1).unwrap();
        num.div(den).unwrap().mul(s).unwrap()
    };
    assert_eq!(defect_at(2, 1), CheckedRat::new(1, 4).unwrap());
    assert_eq!(defect_at(3, 1), CheckedRat::new(1, 3).unwrap());
    assert_eq!(defect_at(4, 1), CheckedRat::new(3, 8).unwrap());

    // Refusal paths
    assert_eq!(ck_div_i128(1, 0, "test_div0"), Err(CutRefused::DivisionByZero { op: "test_div0" }));
    assert_eq!(
        ck_get(&[10u8, 20u8], 5, "test_oob"),
        Err(CutRefused::IndexOutOfBounds {
            index: 5,
            len: 2,
            context: "test_oob",
        })
    );

    // 4. Regge-to-cut correspondence link (Gate 0 DER-15009 & TFQM AdsHappyToyNotDualityGap)
    let (flat_sq, curved_sq, cut_hist, def_by_len) = audit_regge_to_cut_scope().unwrap();
    assert_eq!(flat_sq, CheckedRat::new(9, 8).unwrap());
    assert_eq!(curved_sq, CheckedRat::new(3, 2).unwrap());
    assert_eq!(cut_hist, [50, 90, 110, 100, 30]);
    assert_eq!(def_by_len, [5, 10, 10, 10, 5]);
}
