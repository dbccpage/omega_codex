//! Finite checks for Test 2 (`DER-15030`, `DER-15031`, `DER-15032`, `DER-15033`),
//! Rust module `omega_codex_kernels::spine::information::lorentz_sprinkling_obstruction`.
//!
//! Scope:
//! - `DER-15030`: finite boost-closure negative on `(t, x)` events (`CausalOrder` sign convention);
//! - `DER-15031`: expanding `u`-ray box escape, contracting null-ray countermodel `(1, 1)`,
//!   one-step lattice non-preservation `(5a/4)`, and exact `2^(m+1)` reduced denominator on `(1, 0)`;
//! - `DER-15032`: independent exhaustive `(Fin A x Fin B)^N` tuple enumeration confirming
//!   `(2, 2, 3) -> p=5/8, gamma=1/64, V=17/192`, `(2, 3, 4) -> p=2/3, V=4/81`, sharp `1/(2N)` bound,
//!   Chebyshev tail, pushforward preservation vs boosted-grid re-sampling and `B = 1` collapse;
//! - `DER-15033`: exhaustive `S_N x S_N` enumeration for `N = 2, 3, 4, 5` confirming
//!   `E[C_N] = N(N-1)/4`, `E[R_N] = 1/2`, `Var(C_N) = N(N-1)(2N+5)/72`, exact half comparability,
//!   rank-pair boost invariance, and point-relabelling invariance;
//! - 4 killed executable semantic mutations + typed [`Refused`] boundary checks.

use omega_codex_kernels::spine::information::lorentz_sprinkling_obstruction::{
    audit_escape_and_lattice, audit_finite_boost_orbit,
    audit_identity_boost_nonzero_closed_counterexample, audit_no_tie_grid_to_rank_fibres,
    boost_event, boosted_a, boosted_b, ck_add_i128, ck_div_i128, ck_mul_i128, doppler,
    enumerate_grid_tuples_moments, enumerate_random_2d_order, escape_step_bound, event_tuple_hat_r,
    gamma_grid_closed, is_normalized_boost, iter_boost, p_grid_closed, rank_pair_of_events,
    rect_grid_order_frac, var_grid_closed, var_grid_dropped_overlap_mutant, CheckedRat,
    ComparabilityMode, EventTx, Refused, MAX_BOOST_ITER_M, MAX_GRID_SAMPLE_N, MAX_GRID_TUPLES,
    MAX_RANDOM_2D_N,
};

#[test]
fn der15030_finite_boost_closure_and_distinct_orbits() {
    let a = CheckedRat::new(5, 4).expect("5/4");
    let b = CheckedRat::new(3, 4).expect("3/4");
    assert!(is_normalized_boost(a, b).expect("norm"));
    assert_eq!(doppler(a, b).expect("doppler"), CheckedRat::from_i128(2));

    // Origin `(0, 0)` is fixed and forward-closed
    let orig = audit_finite_boost_orbit(a, b, EventTx::origin(), 10).expect("origin orbit");
    assert_eq!(orig.distinct_points, 1);
    assert!(orig.is_forward_closed_on_prefix);

    // Nonzero `(t, x)` events have strictly distinct iterates along expanding or contracting rays
    let witnesses = [
        EventTx::new(CheckedRat::one(), CheckedRat::zero()),
        EventTx::new(CheckedRat::one(), CheckedRat::one()),
        EventTx::new(CheckedRat::one(), CheckedRat::from_i128(-1)),
        EventTx::new(CheckedRat::new(2, 3).expect("2/3"), CheckedRat::new(1, 5).expect("1/5")),
    ];
    for e in witnesses {
        let rep = audit_finite_boost_orbit(a, b, e, 16).expect("nonzero orbit");
        assert!(rep.all_distinct);
        assert_eq!(rep.distinct_points, 17);
        assert!(!rep.is_forward_closed_on_prefix);
    }

    // Verify exact `(t, x)` sign convention of `CausalOrder`:
    // `(5/4, 3/4)` sends `(1, 0) -> (5/4, -3/4)` and `(1, 1) -> (1/2, 1/2)`.
    let b10 = boost_event(a, b, EventTx::new(CheckedRat::one(), CheckedRat::zero())).expect("b10");
    assert_eq!(b10.t, CheckedRat::new(5, 4).expect("5/4"));
    assert_eq!(b10.x, CheckedRat::new(-3, 4).expect("-3/4"));

    let b11 = boost_event(a, b, EventTx::new(CheckedRat::one(), CheckedRat::one())).expect("b11");
    assert_eq!(b11.t, CheckedRat::new(1, 2).expect("1/2"));
    assert_eq!(b11.x, CheckedRat::new(1, 2).expect("1/2"));
}

#[test]
fn der15031_ray_escape_contracting_countermodel_and_2_pow_m_plus_1_denominators() {
    let a = CheckedRat::new(5, 4).expect("5/4");
    let b = CheckedRat::new(3, 4).expect("3/4");
    let k = doppler(a, b).expect("k");

    // Expanding `u`-ray escape at explicit step threshold `floor(R / (|u| * (k - 1))) + 1`
    let e_exp = EventTx::new(CheckedRat::one(), CheckedRat::zero()); // u = 1, v = 1
    assert_eq!(e_exp.u_coord().expect("u"), CheckedRat::one());
    assert_eq!(e_exp.v_coord().expect("v"), CheckedRat::one());
    for radius_num in [1i128, 3, 10, 25] {
        let r = CheckedRat::from_i128(radius_num);
        let bound = escape_step_bound(r, CheckedRat::one(), k).expect("bound");
        let pt = iter_boost(a, b, e_exp, bound).expect("iter");
        assert!(r.lt_checked(pt.l1_norm().expect("norm")).expect("lt"));
    }

    // Contracting null-ray countermodel `(1, 1)` (`u = 0, v = 2`) + inverse escape + lattice + `2^(m+1)`
    let rep = audit_escape_and_lattice(20, CheckedRat::from_i128(50)).expect("audit");
    assert!(rep.contracting_max_l1_le_2);
    assert!(rep.contracting_exact_formula_matches);
    assert!(!rep.contracting_escapes_forward_at_r2);
    assert!(rep.inverse_escapes_at_bound);
    assert!(rep.lattice_one_step_not_int_multiple);
    assert!(rep.exact_2_pow_m_plus_1_matches);
    assert!(rep.all_numerators_odd_and_coprime);

    // Explicit check of `m = 1, 2, 3` reduced denominators `4, 8, 16` (NOT `4^m = 4, 16, 64`!)
    let p1 = iter_boost(a, b, e_exp, 1).expect("m=1");
    assert_eq!((p1.t.num(), p1.t.den(), p1.x.num(), p1.x.den()), (5, 4, -3, 4));
    let p2 = iter_boost(a, b, e_exp, 2).expect("m=2");
    assert_eq!((p2.t.num(), p2.t.den(), p2.x.num(), p2.x.den()), (17, 8, -15, 8));
    let p3 = iter_boost(a, b, e_exp, 3).expect("m=3");
    assert_eq!((p3.t.num(), p3.t.den(), p3.x.num(), p3.x.den()), (65, 16, -63, 16));
}

#[test]
fn der15032_uniform_grid_sprinkling_exact_tuple_enumeration_and_transport_separation() {
    let eps = CheckedRat::new(1, 4).expect("1/4");

    // Required benchmark 1: `(A=2, B=2, N=3)` -> `4^3 = 64` tuples -> `p = 5/8, gamma = 1/64, V = 17/192`
    let g223 = enumerate_grid_tuples_moments(2, 2, 3, ComparabilityMode::DistinctWeak, eps)
        .expect("2x2 N=3");
    assert_eq!(g223.total_tuples, 64);
    assert_eq!(g223.mean_r, CheckedRat::new(5, 8).expect("5/8"));
    assert_eq!(p_grid_closed(2, 2).expect("p22"), CheckedRat::new(5, 8).expect("5/8"));
    assert_eq!(gamma_grid_closed(2, 2).expect("g22"), CheckedRat::new(1, 64).expect("1/64"));
    assert_eq!(g223.var_r, CheckedRat::new(17, 192).expect("17/192"));
    assert_eq!(var_grid_closed(2, 2, 3).expect("v223"), CheckedRat::new(17, 192).expect("17/192"));
    assert!(g223.tail_frac.le_checked(g223.chebyshev_bound).expect("cheb 223"));

    // Required benchmark 2: `(A=2, B=3, N=4)` -> `6^4 = 1296` tuples -> `p = 2/3, gamma = 1/54, V = 4/81`
    let g234 = enumerate_grid_tuples_moments(2, 3, 4, ComparabilityMode::DistinctWeak, eps)
        .expect("2x3 N=4");
    assert_eq!(g234.total_tuples, 1_296);
    assert_eq!(g234.mean_r, CheckedRat::new(2, 3).expect("2/3"));
    assert_eq!(p_grid_closed(2, 3).expect("p23"), CheckedRat::new(2, 3).expect("2/3"));
    assert_eq!(gamma_grid_closed(2, 3).expect("g23"), CheckedRat::new(1, 54).expect("1/54"));
    assert_eq!(g234.var_r, CheckedRat::new(4, 81).expect("4/81"));
    assert_eq!(var_grid_closed(2, 3, 4).expect("v234"), CheckedRat::new(4, 81).expect("4/81"));
    assert!(g234.tail_frac.le_checked(g234.chebyshev_bound).expect("cheb 234"));

    // Additional cross-checks across `(A, B, N)` against closed-form U-statistic moments & uniform `1/(2N)` bound
    for (a, b, n) in [(2usize, 2, 2), (2, 2, 4), (3, 3, 2), (3, 2, 3), (3, 3, 3), (4, 1, 3)] {
        let rep = enumerate_grid_tuples_moments(a, b, n, ComparabilityMode::DistinctWeak, eps)
            .expect("grid enum");
        assert_eq!(rep.mean_r, p_grid_closed(a, b).expect("p"));
        assert_eq!(rep.var_r, var_grid_closed(a, b, n).expect("v"));
        assert!(rep.tail_frac.le_checked(rep.chebyshev_bound).expect("cheb"));
        if a >= 2 && b >= 2 {
            let ub_tight = CheckedRat::new(
                2 * (n as i128) + 5,
                18 * (n as i128) * ((n - 1) as i128),
            )
            .expect("ub_tight");
            let ub_half = CheckedRat::new(1, 2 * (n as i128)).expect("ub_half");
            assert!(rep.var_r.le_checked(ub_tight).expect("le tight"));
            assert!(ub_tight.le_checked(ub_half).expect("le half"));
        }
    }

    // Tuple pushforward exact order preservation under `(5/4, 3/4)` and `(17/8, 15/8)`
    let sample_null = [(0i128, 1i128), (1, 0), (1, 2), (2, 2), (1, 0)];
    let mut events = Vec::new();
    for (u, v) in sample_null {
        events.push(
            EventTx::from_null(CheckedRat::from_i128(u), CheckedRat::from_i128(v))
                .expect("from_null"),
        );
    }
    let hat_orig = event_tuple_hat_r(&events).expect("hat orig");
    for (ba, bb) in [
        (CheckedRat::new(5, 4).expect("5/4"), CheckedRat::new(3, 4).expect("3/4")),
        (CheckedRat::new(17, 8).expect("17/8"), CheckedRat::new(15, 8).expect("15/8")),
    ] {
        let mut pushed = Vec::new();
        for &e in &events {
            pushed.push(boost_event(ba, bb, e).expect("push"));
        }
        assert_eq!(event_tuple_hat_r(&pushed).expect("hat pushed"), hat_orig);
    }

    // Boosted-grid re-sampling: `B = 2` vs deterministic full grid and `B = 1` collapse at `k >= M`
    assert_eq!(boosted_a(6, CheckedRat::from_i128(3)).expect("bA"), 18);
    assert_eq!(boosted_b(6, CheckedRat::from_i128(3)).expect("bB"), 2);
    assert_eq!(p_grid_closed(18, 2).expect("p18_2"), CheckedRat::new(53, 72).expect("3/4 - 1/72"));
    assert_eq!(
        rect_grid_order_frac(18, 2).expect("r18_2"),
        CheckedRat::new(53, 70).expect("3/4 + 1/140")
    );
    assert_eq!(boosted_b(6, CheckedRat::from_i128(6)).expect("bB collapse eq"), 1);
    assert_eq!(boosted_b(6, CheckedRat::from_i128(10)).expect("bB collapse gt"), 1);
    assert_eq!(p_grid_closed(10, 1).expect("p10_1"), CheckedRat::new(9, 10).expect("1 - 1/10"));
    assert_eq!(rect_grid_order_frac(10, 1).expect("r10_1"), CheckedRat::one());
}

#[test]
fn der15033_random_2d_order_exhaustive_sn_enumeration_n2_to_n5() {
    // Expected exact rational moments for N = 2, 3, 4, 5:
    // N=2: E[C]=1/2, Var(C)=1/4,   Var(R)=1/4
    // N=3: E[C]=3/2, Var(C)=11/12, Var(R)=11/108
    // N=4: E[C]=3,   Var(C)=13/6,  Var(R)=13/216
    // N=5: E[C]=5,   Var(C)=25/6,  Var(R)=1/24
    let expected = [
        (2usize, 2usize, 4usize, (1i128, 2i128), (1i128, 4i128), (1i128, 4i128)),
        (3, 6, 36, (3, 2), (11, 12), (11, 108)),
        (4, 24, 576, (3, 1), (13, 6), (13, 216)),
        (5, 120, 14_400, (5, 1), (25, 6), (1, 24)),
    ];
    for (n, f, pairs, (mc_n, mc_d), (vc_n, vc_d), (vr_n, vr_d)) in expected {
        let rep = enumerate_random_2d_order(n).expect("sn enum");
        assert_eq!(rep.fact_n, f);
        assert_eq!(rep.total_pairs, pairs);
        assert_eq!(rep.mean_c, CheckedRat::new(mc_n, mc_d).expect("mc"));
        assert_eq!(rep.mean_c, rep.expected_mean_c);
        assert_eq!(rep.mean_r, CheckedRat::new(1, 2).expect("1/2"));
        assert_eq!(rep.var_c, CheckedRat::new(vc_n, vc_d).expect("vc"));
        assert_eq!(rep.var_c, rep.expected_var_c);
        assert_eq!(rep.var_r, CheckedRat::new(vr_n, vr_d).expect("vr"));
        assert_eq!(rep.var_r, rep.expected_var_r);
        assert!(rep.all_pairs_exact_half);
        assert!(rep.relabel_invariance_holds);
        assert!(rep.relabel_invariance_checked_perms >= 2);
    }

    // Rank-pair boost invariance on `(t, x)` events under `(5/4, 3/4)` and `(17/8, 15/8)`
    let pts = [
        EventTx::from_null(CheckedRat::new(1, 7).expect("1/7"), CheckedRat::new(9, 5).expect("9/5"))
            .expect("p0"),
        EventTx::from_null(CheckedRat::new(3, 4).expect("3/4"), CheckedRat::new(1, 3).expect("1/3"))
            .expect("p1"),
        EventTx::from_null(CheckedRat::new(2, 1).expect("2"), CheckedRat::new(4, 3).expect("4/3"))
            .expect("p2"),
        EventTx::from_null(CheckedRat::new(5, 2).expect("5/2"), CheckedRat::new(1, 2).expect("1/2"))
            .expect("p3"),
    ];
    let rp_orig = rank_pair_of_events(&pts).expect("rp orig");
    assert_eq!(rp_orig.0, vec![0, 1, 2, 3]);
    assert_eq!(rp_orig.1, vec![3, 0, 2, 1]);
    let a = CheckedRat::new(5, 4).expect("5/4");
    let b = CheckedRat::new(3, 4).expect("3/4");
    let boosted: Vec<EventTx> = pts
        .iter()
        .map(|&e| boost_event(a, b, e).expect("boost"))
        .collect();
    assert_eq!(rank_pair_of_events(&boosted).expect("rp boosted"), rp_orig);
}

#[test]
fn killed_semantic_mutations_and_typed_refusals() {
    let eps = CheckedRat::new(1, 4).expect("1/4");

    // Killed Mutation 1: identical-site tie counted as related (`7/8` instead of `5/8` on 2x2)
    let m1 = enumerate_grid_tuples_moments(2, 2, 3, ComparabilityMode::IncludeIdenticalTie, eps)
        .expect("m1");
    assert_eq!(m1.mean_r, CheckedRat::new(7, 8).expect("7/8"));
    assert_ne!(m1.mean_r, p_grid_closed(2, 2).expect("5/8"));

    // Killed Mutation 2: strict-both-coordinates tie mutation (`1/8` instead of `5/8` on 2x2)
    let m2 = enumerate_grid_tuples_moments(2, 2, 3, ComparabilityMode::StrictBoth, eps)
        .expect("m2");
    assert_eq!(m2.mean_r, CheckedRat::new(1, 8).expect("1/8"));
    assert_ne!(m2.mean_r, p_grid_closed(2, 2).expect("5/8"));

    // Killed Mutation 3: dropping `4(N - 2) gamma` overlap covariance term
    // On `(2, 2, 3)`: dropped gives `15/192 = 5/64 != 17/192`; on `(2, 3, 4)`: `1/27 != 4/81`
    let exact_223 = enumerate_grid_tuples_moments(2, 2, 3, ComparabilityMode::DistinctWeak, eps)
        .expect("223")
        .var_r;
    let m3_223 = var_grid_dropped_overlap_mutant(2, 2, 3).expect("m3 223");
    assert_eq!(m3_223, CheckedRat::new(5, 64).expect("5/64"));
    assert_ne!(m3_223, exact_223);
    let exact_234 = enumerate_grid_tuples_moments(2, 3, 4, ComparabilityMode::DistinctWeak, eps)
        .expect("234")
        .var_r;
    let m3_234 = var_grid_dropped_overlap_mutant(2, 3, 4).expect("m3 234");
    assert_eq!(m3_234, CheckedRat::new(1, 27).expect("1/27"));
    assert_ne!(m3_234, exact_234);

    // Killed Mutation 4: claiming contracting null ray `(1, 1)` escapes `R = 2` forward under `(5/4, 3/4)`
    let rep = audit_escape_and_lattice(25, CheckedRat::from_i128(10)).expect("m4");
    assert!(!rep.contracting_escapes_forward_at_r2);
    assert!(rep.contracting_max_l1_le_2);

    // Typed refusal boundary checks (zero panics)
    assert_eq!(
        CheckedRat::new(1, 0),
        Err(Refused::DivisionByZero { op: "CheckedRat::new" })
    );
    assert_eq!(
        ck_add_i128(i128::MAX, 1, "test_add"),
        Err(Refused::Overflow { op: "test_add" })
    );
    assert_eq!(
        ck_mul_i128(i128::MAX, 2, "test_mul"),
        Err(Refused::Overflow { op: "test_mul" })
    );
    assert_eq!(
        ck_div_i128(1, 0, "test_div"),
        Err(Refused::DivisionByZero { op: "test_div" })
    );
    assert_eq!(
        enumerate_random_2d_order(MAX_RANDOM_2D_N + 1),
        Err(Refused::DomainBound {
            param: "n",
            given: MAX_RANDOM_2D_N + 1,
            max: MAX_RANDOM_2D_N,
        })
    );
    assert_eq!(
        iter_boost(
            CheckedRat::one(),
            CheckedRat::zero(),
            EventTx::origin(),
            MAX_BOOST_ITER_M + 1
        ),
        Err(Refused::DomainBound {
            param: "m",
            given: MAX_BOOST_ITER_M + 1,
            max: MAX_BOOST_ITER_M,
        })
    );
    assert_eq!(
        enumerate_grid_tuples_moments(10, 10, 4, ComparabilityMode::DistinctWeak, eps),
        Err(Refused::DomainBound {
            param: "total_tuples",
            given: 100_000_000,
            max: MAX_GRID_TUPLES,
        })
    );
    assert_eq!(
        audit_finite_boost_orbit(
            CheckedRat::one(),
            CheckedRat::zero(),
            EventTx::origin(),
            3
        ),
        Err(Refused::InvalidModel { reason: "doppler must be positive and != 1" })
    );

    // P2 work-budget regression: singleton grid (A=1, B=1) with N = 1_000_000 would have
    // total_tuples = 1 <= MAX_GRID_TUPLES yet O(N^2) pair comparisons; must refuse immediately.
    assert_eq!(
        enumerate_grid_tuples_moments(1, 1, 1_000_000, ComparabilityMode::DistinctWeak, eps),
        Err(Refused::DomainBound {
            param: "sample_size_n",
            given: 1_000_000,
            max: MAX_GRID_SAMPLE_N,
        })
    );

    // Separate semantic counterexample when `doppler != 1` is omitted (`M01` control)
    let id_ce = audit_identity_boost_nonzero_closed_counterexample().expect("id counterexample");
    assert!(id_ce.is_normalized);
    assert_eq!(id_ce.doppler_val, CheckedRat::one());
    assert!(id_ce.point_nonzero && id_ce.forward_closed);

    // Executable finite grid-to-rank equal-fibre bridge checks (DER-15032 -> DER-15033)
    for (a, b, n) in [(2usize, 2, 2), (3, 3, 2), (3, 4, 2), (3, 3, 3), (4, 4, 3)] {
        let rep = audit_no_tie_grid_to_rank_fibres(a, b, n).expect("no-tie fibres");
        assert!(
            rep.all_fibres_exact_size,
            "every S_{n} x S_{n} fibre must have exact size C({a},{n})*C({b},{n}) = {}",
            rep.expected_fibre_size
        );
        assert!(rep.rel_count_matches_on_all_no_tie);
        assert!(rep.discard_bound_holds);
        assert_eq!(rep.no_tie_mean_r, CheckedRat::new(1, 2).expect("1/2"));
        let expected_vr = CheckedRat::new(
            2 * (n as i128) + 5,
            18 * (n as i128) * ((n - 1) as i128),
        )
        .expect("expected vr");
        assert_eq!(rep.no_tie_var_r, expected_vr);
    }
}
