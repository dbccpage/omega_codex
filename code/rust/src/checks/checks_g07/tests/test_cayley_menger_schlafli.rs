//! Exact zero-float replay and mutation tests for DER-15010, DER-15011, and DER-15012
//! (`WitnessedDifference.CayleyMengerSchlafli` and `WitnessedDifference.CurvatureRefinement`).

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use omega_codex_kernels::spine::information::cayley_menger_schlafli::{
    audit_closed_surface_gauss_bonnet, audit_flat_torus_cap, audit_hemisphere_net,
    audit_schwarz_lantern, audit_stellar_regge_hessian, det_checked, evaluate_schlafli,
    leading_minors_checked, mat_inv, q_int, q_ratio, quad_ext_contains_sqrt, sqrt_interval,
    verify_lifted_triangle_identity, verify_schlafli_bridge_geometric_laws, GeoRefused, QuadExt,
    RatInterval, SqLinkTable, Q,
};
use std::collections::BTreeMap;

fn make_sym_table(dim: usize, upper: &[(usize, usize, Q)]) -> SqLinkTable {
    let n = dim + 1;
    let mut s = vec![vec![Q::zero(); n]; n];
    for (i, j, val) in upper {
        s[*i][*j] = val.clone();
        s[*j][*i] = val.clone();
    }
    SqLinkTable::new(s).expect("valid symmetric zero-diagonal table")
}

#[test]
fn der_15010_quadext_gram_cayley_menger_and_refusals() {
    // 1. QuadExt D norm multiplicativity, exact inverse at D = 2, and D = 1 split zero-divisor refusal
    let x = QuadExt::new(2, q_int(3), q_int(2));
    let y = QuadExt::new(2, q_int(5), q_int(-1));
    let xy = x.mul(&y).expect("same radicand mul");
    assert_eq!(xy.norm(), x.norm() * y.norm());

    let u2 = QuadExt::new(2, q_int(1), q_int(1)); // 1 + sqrt(2), norm = -1
    let u2_inv = u2.inv().expect("invertible in QuadExt 2");
    assert_eq!(u2.mul(&u2_inv).expect("mul"), QuadExt::one(2));
    assert_eq!(u2_inv.mul(&u2).expect("mul"), QuadExt::one(2));

    let z_left = QuadExt::new(1, q_int(1), q_int(1));
    let z_right = QuadExt::new(1, q_int(1), q_int(-1));
    assert_ne!(z_left, QuadExt::zero(1));
    assert_ne!(z_right, QuadExt::zero(1));
    assert_eq!(z_left.mul(&z_right).expect("D=1 product"), QuadExt::zero(1));
    assert_eq!(z_left.inv(), Err(GeoRefused::ZeroNorm { radicand: 1 }));

    // Mismatched radicands are refused cleanly
    assert!(matches!(
        x.mul(&z_left),
        Err(GeoRefused::InvalidTable { .. })
    ));

    // 2. Mixed-radical separation on (0, e_1, e_2, e_3) and unit regular tetrahedron:
    //    no single QuadExt D contains both sqrt(2) and sqrt(3).
    let corner_coords = vec![
        vec![q_int(0), q_int(0), q_int(0)],
        vec![q_int(1), q_int(0), q_int(0)],
        vec![q_int(0), q_int(1), q_int(0)],
        vec![q_int(0), q_int(0), q_int(1)],
    ];
    let corner = SqLinkTable::from_coords(&corner_coords).expect("corner tet");
    let corner_g = corner.gram_matrix().expect("corner gram");
    let corner_det_g = det_checked(&corner_g).expect("corner det G");
    let corner_det_cm = det_checked(&corner.cayley_menger_matrix().expect("cm")).expect("det cm");
    assert_eq!(corner_det_g, q_int(1));
    assert_eq!(corner_det_cm, q_int(8) * &corner_det_g);
    // Face (1, 2, 3) has squared links (2, 2, 2) -> 16 A^2 = 12, so A = sqrt(3) / 2
    let face123 = make_sym_table(2, &[(0, 1, q_int(2)), (0, 2, q_int(2)), (1, 2, q_int(2))]);
    let det_g_face123 = det_checked(&face123.gram_matrix().expect("face gram")).expect("det");
    assert_eq!(q_int(4) * &det_g_face123, q_int(12));
    // Diagonal link (1, 2) has squared length 2 -> length sqrt(2)
    assert_eq!(corner.s()[1][2], q_int(2));

    // Unit regular tetrahedron: all squared links = 1 -> det(G) = 1/2 (volume sqrt(2)/12), face 16 A^2 = 3 (area sqrt(3)/4)
    let reg_tet = make_sym_table(
        3,
        &[
            (0, 1, q_int(1)),
            (0, 2, q_int(1)),
            (0, 3, q_int(1)),
            (1, 2, q_int(1)),
            (1, 3, q_int(1)),
            (2, 3, q_int(1)),
        ],
    );
    let reg_det_g = det_checked(&reg_tet.gram_matrix().expect("reg gram")).expect("det");
    assert_eq!(reg_det_g, q_ratio(1, 2).expect("1/2"));
    assert_eq!(
        det_checked(&reg_tet.cayley_menger_matrix().expect("reg cm")).expect("det cm"),
        q_int(8) * &reg_det_g
    );
    let two = q_int(2);
    let three = q_int(3);
    for d in -20..=20 {
        let has2 = quad_ext_contains_sqrt(d, &two).expect("check sqrt2");
        let has3 = quad_ext_contains_sqrt(d, &three).expect("check sqrt3");
        assert!(
            !(has2 && has3),
            "no single QuadExt D can contain both sqrt(2) and sqrt(3); failed at D={d}"
        );
    }

    // 3. Heron 16 A^2 and Cayley-Menger normalization across d = 2, 3, 4
    let tri345 = make_sym_table(2, &[(0, 1, q_int(9)), (0, 2, q_int(16)), (1, 2, q_int(25))]);
    let g2 = tri345.gram_matrix().expect("g2");
    let dg2 = det_checked(&g2).expect("dg2");
    let dcm2 = det_checked(&tri345.cayley_menger_matrix().expect("cm2")).expect("dcm2");
    assert_eq!(q_int(4) * &dg2, q_int(576));
    assert_eq!(dcm2, -q_int(4) * &dg2);

    let asym3 = SqLinkTable::from_coords(&[
        vec![q_int(0), q_int(0), q_int(0)],
        vec![q_int(2), q_int(1), q_int(0)],
        vec![q_int(1), q_int(3), q_int(1)],
        vec![q_int(0), q_int(1), q_int(4)],
    ])
    .expect("asym d=3");
    let dg3 = det_checked(&asym3.gram_matrix().expect("g3")).expect("dg3");
    let dcm3 = det_checked(&asym3.cayley_menger_matrix().expect("cm3")).expect("dcm3");
    assert!(dg3.is_positive());
    assert_eq!(dcm3, q_int(8) * &dg3);

    let asym4 = SqLinkTable::from_coords(&[
        vec![q_int(0), q_int(0), q_int(0), q_int(0)],
        vec![q_int(2), q_int(0), q_int(1), q_int(0)],
        vec![q_int(1), q_int(3), q_int(0), q_int(1)],
        vec![q_int(0), q_int(1), q_int(2), q_int(1)],
        vec![q_int(1), q_int(0), q_int(1), q_int(3)],
    ])
    .expect("asym d=4");
    let dg4 = det_checked(&asym4.gram_matrix().expect("g4")).expect("dg4");
    let dcm4 = det_checked(&asym4.cayley_menger_matrix().expect("cm4")).expect("dcm4");
    assert!(dg4.is_positive());
    assert_eq!(dcm4, -q_int(16) * &dg4);

    // 4. Typed refusals for invalid tables, degenerate Gram, singular matrix, negative sqrt
    assert!(matches!(
        SqLinkTable::new(vec![
            vec![q_int(0), q_int(1)],
            vec![q_int(2), q_int(0)],
        ]),
        Err(GeoRefused::InvalidTable { .. })
    ));
    assert!(matches!(
        SqLinkTable::new(vec![
            vec![q_int(1), q_int(0)],
            vec![q_int(0), q_int(0)],
        ]),
        Err(GeoRefused::InvalidTable { .. })
    ));
    let collinear = make_sym_table(2, &[(0, 1, q_int(1)), (0, 2, q_int(4)), (1, 2, q_int(1))]);
    assert!(matches!(
        leading_minors_checked(&collinear.gram_matrix().expect("col g")),
        Err(GeoRefused::NonPositiveGramMinor { dim: 2 })
    ));
    assert!(matches!(
        mat_inv(&collinear.gram_matrix().expect("col g")),
        Err(GeoRefused::SingularMatrix { dim: 2 })
    ));
    assert_eq!(
        sqrt_interval(&q_int(-1), 16),
        Err(GeoRefused::NegativeSqrtInput)
    );
}

#[test]
fn der_15011_rational_schlafli_d3_d4_stellar_hessian_and_mutation1() {
    // 1. Asymmetric d = 3 tetrahedron + asymmetric tangent jet
    let tet3 = SqLinkTable::from_coords(&[
        vec![q_int(0), q_int(0), q_int(0)],
        vec![q_int(2), q_int(1), q_int(0)],
        vec![q_int(1), q_int(3), q_int(1)],
        vec![q_int(-1), q_int(1), q_int(4)],
    ])
    .expect("tet3");
    let jet3 = make_sym_table(
        3,
        &[
            (0, 1, q_ratio(3, 5).expect("3/5")),
            (0, 2, q_ratio(-7, 4).expect("-7/4")),
            (0, 3, q_ratio(11, 6).expect("11/6")),
            (1, 2, q_ratio(2, 3).expect("2/3")),
            (1, 3, q_ratio(-5, 2).expect("-5/2")),
            (2, 3, q_ratio(13, 7).expect("13/7")),
        ],
    );
    let a3 = evaluate_schlafli(&tet3, &jet3, false).expect("d=3 Schlafli");
    assert_eq!(a3.t_upper.len(), 6);
    assert_eq!(a3.t_sum, Q::zero(), "d=3 sum T_ij must vanish identically");
    assert!(a3.all_hinge_jacobi_match, "all 6 d=3 Jacobi hinge identities must hold");

    // Killed Mutation #1 (normal sign flip) on d = 3
    let m1_d3 = evaluate_schlafli(&tet3, &jet3, true).expect("d=3 mutant");
    assert_ne!(
        m1_d3.t_sum,
        Q::zero(),
        "Mutation #1 (normal sign flip) must break d=3 Schlafli cancellation"
    );

    // 2. Asymmetric d = 4 4-simplex + asymmetric tangent jet
    let simp4 = SqLinkTable::from_coords(&[
        vec![q_int(0), q_int(0), q_int(0), q_int(0)],
        vec![q_int(2), q_int(0), q_int(1), q_int(0)],
        vec![q_int(1), q_int(3), q_int(0), q_int(1)],
        vec![q_int(0), q_int(1), q_int(2), q_int(-1)],
        vec![q_int(-1), q_int(1), q_int(1), q_int(3)],
    ])
    .expect("simp4");
    let jet4 = make_sym_table(
        4,
        &[
            (0, 1, q_ratio(1, 2).expect("1/2")),
            (0, 2, q_ratio(-3, 4).expect("-3/4")),
            (0, 3, q_ratio(5, 3).expect("5/3")),
            (0, 4, q_ratio(-2, 5).expect("-2/5")),
            (1, 2, q_ratio(7, 6).expect("7/6")),
            (1, 3, q_ratio(-1, 3).expect("-1/3")),
            (1, 4, q_ratio(4, 7).expect("4/7")),
            (2, 3, q_ratio(9, 5).expect("9/5")),
            (2, 4, q_ratio(-11, 8).expect("-11/8")),
            (3, 4, q_ratio(3, 2).expect("3/2")),
        ],
    );
    let a4 = evaluate_schlafli(&simp4, &jet4, false).expect("d=4 Schlafli");
    assert_eq!(a4.t_upper.len(), 10);
    assert_eq!(a4.t_sum, Q::zero(), "d=4 sum T_ij must vanish identically");
    assert!(a4.all_hinge_jacobi_match, "all 10 d=4 Jacobi hinge identities must hold");

    // Killed Mutation #1 (normal sign flip) on d = 4
    let m1_d4 = evaluate_schlafli(&simp4, &jet4, true).expect("d=4 mutant");
    assert_ne!(
        m1_d4.t_sum,
        Q::zero(),
        "Mutation #1 (normal sign flip) must break d=4 Schlafli cancellation"
    );

    // 3. Fixed-boundary stellar Regge squared-link Hessian K = (1/4) 1 1^T (radian units)
    let st = audit_stellar_regge_hessian().expect("stellar Hessian");
    let quarter = q_ratio(1, 4).expect("1/4");
    for r in 0..4 {
        for c in 0..4 {
            assert_eq!(
                st.hessian[r][c], quarter,
                "stellar Hessian entry ({r},{c}) must equal 1/4"
            );
        }
    }
    assert!(st.gauge_modes_in_kernel, "3 translation modes must lie in ker K");
    assert_eq!(st.gauge_modes_rank, 3, "translation gauge kernel must have rank 3");
    assert_eq!(st.leading_1x1_minor, quarter);
    assert!(st.all_2x2_minors_zero, "quotient rank must be 1 (all 2x2 minors vanish)");
}

#[test]
fn der_15012_readout1_gauss_bonnet_and_mutations_2_3() {
    // Lifted complex triangle identity check on scalene rational squared links
    assert!(verify_lifted_triangle_identity(&q_int(5), &q_int(7), &q_int(10)).expect("id"));
    assert!(verify_lifted_triangle_identity(&q_int(9), &q_int(16), &q_int(25)).expect("id"));

    // 4-face tetrahedron (asymmetric metric, chi = 2 full turns, NOT 4!)
    let tet_faces = vec![(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)];
    let mut tet_links = BTreeMap::new();
    tet_links.insert((0, 1), q_int(10));
    tet_links.insert((0, 2), q_int(11));
    tet_links.insert((0, 3), q_int(12));
    tet_links.insert((1, 2), q_int(13));
    tet_links.insert((1, 3), q_int(14));
    tet_links.insert((2, 3), q_int(15));

    let gb_tet = audit_closed_surface_gauss_bonnet(4, &tet_faces, &tet_links, true, false, 40, 8)
        .expect("tet GB");
    assert_eq!(gb_tet.euler_chi, 2);
    assert!(gb_tet.matches_chi, "tetrahedron total full-turn deficit must bracket chi = 2");
    assert!(
        gb_tet.total_deficit_full_turn.hi() < &q_ratio(201, 100).expect("2.01")
            && gb_tet.total_deficit_full_turn.lo() > &q_ratio(199, 100).expect("1.99"),
        "tetrahedron total full-turn deficit must be tightly bracketed around 2"
    );

    // Killed Mutation #2 (2 * chi bug claiming 4 instead of 2)
    let m2 = audit_closed_surface_gauss_bonnet(4, &tet_faces, &tet_links, true, true, 40, 8)
        .expect("tet GB mut2");
    assert!(!m2.matches_chi, "Mutation #2 (2*chi = 4 bug) must fail");

    // Killed Mutation #3 (negative sqrt branch y = -sqrt(triYSq))
    let m3 = audit_closed_surface_gauss_bonnet(4, &tet_faces, &tet_links, false, false, 40, 8)
        .expect("tet GB mut3");
    assert!(!m3.matches_chi, "Mutation #3 (negative sqrt branch) must fail");
    assert!(
        m3.total_deficit_full_turn.lo() > &q_int(5),
        "negative sqrt branch flips angle sum from V - F/2 = 2 to V + F/2 = 6"
    );

    // 8-face regular octahedron (V = 6, L = 12, F = 8, chi = 2 full turns)
    let oct_faces = vec![
        (0, 2, 3),
        (0, 3, 4),
        (0, 4, 5),
        (0, 5, 2),
        (1, 2, 3),
        (1, 3, 4),
        (1, 4, 5),
        (1, 5, 2),
    ];
    let mut oct_links = BTreeMap::new();
    for &(u, v, w) in &oct_faces {
        oct_links.insert((u.min(v), u.max(v)), q_int(1));
        oct_links.insert((v.min(w), v.max(w)), q_int(1));
        oct_links.insert((w.min(u), w.max(u)), q_int(1));
    }
    let gb_oct = audit_closed_surface_gauss_bonnet(6, &oct_faces, &oct_links, true, false, 40, 8)
        .expect("oct GB");
    assert_eq!(gb_oct.euler_chi, 2);
    assert!(gb_oct.matches_chi);
}

#[test]
fn der_15012_readout2_torus_cap_hemisphere_net_and_mutation4() {
    // 1. Flat equilateral torus + single-face 3-triangle cap (N = 3, 4, 6)
    for n in [3usize, 4, 6] {
        let t = audit_flat_torus_cap(n).expect("torus cap");
        assert_eq!(t.face_area_quad3.radicand, 3);
        assert_eq!(t.global_deficit_sum, Q::zero());
        assert_eq!(t.apex_curvature_sq, t.expected_curvature_sq);
        let n_big = BigInt::from(n as u64);
        let expected = Q::new(BigInt::from(4) * &n_big * &n_big * &n_big * &n_big, BigInt::from(3));
        assert_eq!(t.apex_curvature_sq, expected);
        assert!(t.distortion_bound_holds, "BFS distortion must be <= 8/N (8 link steps)");
        assert!(t.max_graph_distortion_steps <= 2);
    }

    // 2. Frozen symmetric rational stereographic northern hemisphere net (N = 12)
    let h12 = audit_hemisphere_net(12, 28, 5).expect("hemisphere N=12");
    println!(
        "HEMI N=12: eq={}, int={}, faces={}, min_s={}, max_s={}, min_sin2={}, disc=[{}, {}], omit_hi={}",
        h12.equatorial_sites,
        h12.interior_north_sites,
        h12.north_faces,
        h12.min_link_sq,
        h12.max_link_sq,
        h12.min_sin_sq,
        h12.full_weight_discrepancy.lo(),
        h12.full_weight_discrepancy.hi(),
        h12.omitted_eq_discrepancy.hi(),
    );
    assert_eq!(h12.equatorial_sites, 48, "4N = 48 equatorial sites at N = 12");
    assert!(h12.interior_north_sites > 250);
    assert!(h12.all_on_unit_sphere, "all lifted sites lie exactly on x^2 + y^2 + z^2 = 1");
    assert!(
        h12.all_faces_outward_and_locally_convex,
        "stereographic Delaunay lift must be an outward convex-hull disk triangulation"
    );
    // Geometry quality bounds from DER-15012: link lengths in [1/N, 12/N], sin(angle) >= 1/12
    assert!(
        h12.min_link_sq >= q_ratio(1, 144).expect("1/12^2"),
        "min link sq must be >= 1/N^2"
    );
    assert!(
        h12.max_link_sq <= q_int(1),
        "max link sq must be <= (12/N)^2 = 1 at N = 12"
    );
    assert!(
        h12.min_sin_sq >= q_ratio(1, 144).expect("1/144"),
        "all triangle corner angles must satisfy sin(theta) >= 1/12"
    );
    // Exact half-weight hemisphere sum brackets 1 (chi = 2, symmetric north/south -> D_pos + D_eq/2 = 1)
    assert!(
        h12.half_weight_sum.lo() <= &Q::one() && &Q::one() <= h12.half_weight_sum.hi(),
        "symmetric half-weight hemisphere sum must bracket 1 full turn"
    );
    // Two-sided full-weight discrepancy bound: [1/(4N), 6/N] = [1/48, 1/2] at N = 12
    assert!(
        h12.two_sided_bound_holds,
        "full-weight discrepancy {:?} must lie in [{}, {}]",
        h12.full_weight_discrepancy,
        h12.lower_bound_1_over_4n,
        h12.upper_bound_6_over_n
    );

    // Killed Mutation #4 (omitted equatorial sites: discrepancy drops negative, refuting positive 1/(4N) lower bound)
    assert!(
        h12.omitted_eq_discrepancy.hi().is_negative(),
        "Mutation #4 (omitted equatorial sites) must yield negative discrepancy {:?}",
        h12.omitted_eq_discrepancy
    );
    assert!(
        h12.omitted_eq_discrepancy.hi() < &h12.lower_bound_1_over_4n,
        "omitted equatorial sites cannot match positive [1/(4N), 6/N] full-weight band"
    );
}

#[test]
fn der_15012_readout3_schwarz_lantern_and_mutation5() {
    // 1. Divergent Schwarz lantern at N = 64, m = N^3 = 262_144 strips
    let n = 64usize;
    let m_div = n * n * n;
    let div = audit_schwarz_lantern(n, m_div, 28, 6).expect("Schwarz lantern N=64");
    assert_eq!(div.sites_per_circle, 512);
    assert!(
        div.max_link_sq <= div.max_link_sq_bound,
        "max squared link {:?} must be <= 4/N^2 = {:?}",
        div.max_link_sq,
        div.max_link_sq_bound
    );
    assert!(
        div.min_xy_proj_area >= div.min_xy_proj_bound,
        "min xy-projected triangle area {:?} must be >= 1/(16 N^3) = {:?}",
        div.min_xy_proj_area,
        div.min_xy_proj_bound
    );
    assert!(div.exceeds_quarter_n, "A_lateral must be >= N/4 = 16 at N = 64");
    assert!(
        div.excess_ge_eighth_n,
        "A_lateral - 2*pi must be >= N/8 = 8 at N = 64"
    );
    // Triangle shape regularity is violated: base angle sine scales as O(1/N) -> 0
    // (at N = 64, sin^2(base) ~ 1 / (4 * 64^2) = 1 / 16384 < 1 / 1000, shrinking ~4x from N = 32)
    assert!(
        div.min_sin_sq < q_ratio(1, 1_000).expect("1e-3"),
        "Schwarz lantern triangles must lose shape regularity (angles collapse toward 0): {:?}",
        div.min_sin_sq
    );
    let div32 = audit_schwarz_lantern(32, 32 * 32 * 32, 28, 6).expect("Schwarz lantern N=32");
    assert!(
        &div.min_sin_sq * q_int(3) < div32.min_sin_sq,
        "Schwarz lantern min sin^2 must decay as O(1/N^2): N=32 {:?} vs N=64 {:?}",
        div32.min_sin_sq,
        div.min_sin_sq
    );

    // Killed Mutation #5: convergent shape-regular strip scaling m = N = 64
    let conv = audit_schwarz_lantern(n, n, 28, 6).expect("convergent cylinder N=64, m=64");
    assert!(
        !conv.exceeds_quarter_n && !conv.excess_ge_eighth_n,
        "Mutation #5 (shape-regular m = N strips) must NOT diverge past N/4 = 16"
    );
    assert!(
        conv.lateral_area.hi() < &q_int(7) && conv.lateral_area.lo() > &q_int(6),
        "convergent m = N cylinder lateral area {:?} must stay near 2*pi (~6.28)",
        conv.lateral_area
    );
    assert!(
        conv.min_sin_sq > q_ratio(1, 4).expect("1/4"),
        "convergent m = N cylinder triangles keep angles bounded away from 0"
    );
}

#[test]
fn der_15011_and_der_15012_review_refusal_regressions() {
    // 1. P1 SchlafliAngleBridge fake-normalization fixture (regular tetrahedron with all s_ij = 3/2):
    // B_ii = 1, B_ij = -1/3, P_ij = 8/9, det(G) = 27/16.
    // Setting rtB = rtP = volFactor = hingeContent = 1, dCos = -dB, dTheta = dB satisfies every
    // abstract Q-valued SchlafliAngleBridge field, yet fails geometric normalization laws
    // (rtP^2 = 1 != 8/9 and volFactor^2 = 1 != 27/16).
    let three_halves = q_ratio(3, 2).expect("3/2");
    let reg_tet = make_sym_table(
        3,
        &[
            (0, 1, three_halves.clone()),
            (0, 2, three_halves.clone()),
            (0, 3, three_halves.clone()),
            (1, 2, three_halves.clone()),
            (1, 3, three_halves.clone()),
            (2, 3, three_halves),
        ],
    );
    let jet = make_sym_table(
        3,
        &[
            (0, 1, q_int(1)),
            (0, 2, q_int(-1)),
            (1, 3, q_int(-1)),
            (2, 3, q_int(1)),
        ],
    );
    let audit = evaluate_schlafli(&reg_tet, &jet, false).expect("regular tet Schlafli");
    assert_eq!(audit.det_gram, q_ratio(27, 16).expect("27/16"));
    let neg_third = q_ratio(-1, 3).expect("-1/3");
    let mut b_expected = vec![vec![neg_third; 4]; 4];
    for (i, row) in b_expected.iter_mut().enumerate() {
        row[i] = Q::one();
    }
    assert_eq!(audit.b_mat, b_expected);
    for &(_, _, ref pij) in &audit.p_upper {
        assert_eq!(*pij, q_ratio(8, 9).expect("8/9"));
    }

    let db = vec![
        vec![q_int(0), q_int(1), q_int(-1), q_int(0)],
        vec![q_int(1), q_int(0), q_int(0), q_int(-1)],
        vec![q_int(-1), q_int(0), q_int(0), q_int(1)],
        vec![q_int(0), q_int(-1), q_int(1), q_int(0)],
    ];
    let neg_db: Vec<Vec<Q>> = db
        .iter()
        .map(|row| row.iter().map(|v| -v).collect())
        .collect();
    let ones_4 = vec![Q::one(); 4];
    let ones_4x4 = vec![vec![Q::one(); 4]; 4];
    let law_report = verify_schlafli_bridge_geometric_laws(
        3,
        &audit.b_mat,
        &db,
        &audit.det_gram,
        &Q::one(),
        &ones_4,
        &ones_4x4,
        &neg_db,
        &db,
        &ones_4x4,
    )
    .expect("bridge check");
    assert!(
        law_report.abstract_bridge_satisfied,
        "fake normalized fixture satisfies abstract Q bridge fields"
    );
    assert!(law_report.rt_b_positive);
    assert!(
        !law_report.rt_p_positive_and_sq_match,
        "geometric normalization must reject rtP^2 = 1 != 8/9"
    );
    assert!(
        !law_report.vol_factor_positive_and_det_match,
        "geometric normalization must reject volFactor^2 = 1 != 27/16"
    );
    assert!(!law_report.geometric_laws_satisfied);

    // 2. P2 closed-surface auditor refuses duplicate/nonclosed 4-face fixture and unused vertices
    let malformed_faces = vec![(0, 1, 2), (0, 1, 2), (0, 1, 3), (0, 2, 3)];
    let mut unit_links = BTreeMap::new();
    for (u, v) in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] {
        unit_links.insert((u, v), Q::one());
    }
    assert_eq!(
        audit_closed_surface_gauss_bonnet(4, &malformed_faces, &unit_links, true, false, 40, 8),
        Err(GeoRefused::InvalidTable {
            reason: "duplicate triangle face in closed surface",
        })
    );
    // Also reject a valid tetrahedron when an unused 5th vertex is declared
    let valid_tet = vec![(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)];
    assert_eq!(
        audit_closed_surface_gauss_bonnet(5, &valid_tet, &unit_links, true, false, 40, 8),
        Err(GeoRefused::InvalidTable {
            reason: "vertex link is empty or has degree below 3",
        })
    );

    // 3. Public-API regressions for reversed intervals and zero/mismatched SqLinkTable constructors
    assert_eq!(
        RatInterval::new(q_int(1), q_int(0)),
        Err(GeoRefused::InvalidBracket)
    );
    assert!(matches!(
        SqLinkTable::new(vec![]),
        Err(GeoRefused::DomainBound {
            param: "simplex_vertices",
            given: 0,
            ..
        })
    ));
    assert!(matches!(
        SqLinkTable::with_dim_checked(0, vec![vec![q_int(0)]]),
        Err(GeoRefused::DomainBound {
            param: "simplex_vertices",
            given: 1,
            ..
        })
    ));
    assert_eq!(
        SqLinkTable::with_dim_checked(
            3,
            vec![vec![q_int(0), q_int(1)], vec![q_int(1), q_int(0)]]
        ),
        Err(GeoRefused::InvalidTable {
            reason: "simplex dimension inconsistent with squared-link matrix size",
        })
    );
}
