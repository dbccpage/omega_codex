//! Tests for Slice 4 / DER-27 orbit-decomposed automorphism-invariant L1 cochain weights,
//! and the finite models behind DER-28, DER-29 and DER-30. Each test is an exhaustive or
//! sampled comparison on the ranges written in it; none is a proof beyond those ranges.
use checks_g08::oq05_to_oq08 as checks;
use checks_g08::oq05_to_oq08::{Ev, FullWorld, HEv, HWorld};

fn triples(lo: i64, hi: i64) -> Vec<[i64; 3]> {
    let mut out = Vec::new();
    for a in lo..hi {
        for b in lo..hi {
            for c in lo..hi {
                out.push([a, b, c]);
            }
        }
    }
    out
}

#[test]
fn test_three_edge_symmetry_hierarchy_and_orbit_decomposition() {
    let valid_repairs: Vec<[i64; 3]> = triples(-3, 4).into_iter().filter(|v| v.iter().sum::<i64>() == 1).collect();
    for w in triples(1, 5) {
        let same23 = |v: &[i64; 3]| checks::weighted_l1(&w, &checks::swap_edge23(v)) == checks::weighted_l1(&w, v);
        let same12 = |v: &[i64; 3]| checks::weighted_l1(&w, &checks::swap_edge12(v)) == checks::weighted_l1(&w, v);
        let inv23 = valid_repairs.iter().all(same23);
        let inv12 = valid_repairs.iter().all(same12);
        let inv_both = valid_repairs.iter().all(|v| same12(v) && same23(v));
        assert_eq!(inv23, w[1] == w[2]);
        assert_eq!(inv12, w[0] == w[1]);
        assert_eq!(inv_both, w[0] == w[1] && w[1] == w[2]);
        if w[1] == w[2] {
            for v in &valid_repairs {
                assert_eq!(checks::weighted_l1(&w, v), w[0] * v[0].abs() + w[1] * (v[1].abs() + v[2].abs()));
            }
        }
    }
}

#[test]
fn test_general_n_edge_unit_cochain_orbit_constancy_and_transitive_factoring() {
    // Boundary case n = 0
    assert_eq!(checks::weighted_l1_gen(&[3, 5], &[1, -2], 0), 0);
    assert_eq!(checks::unweighted_l1_gen(&[1, -2], 0), 0);

    // Unit cochain extraction for e < n and vanishing for n <= e
    let w5 = [2, 7, 4, 9, 5];
    for e in 0..5 {
        let u = checks::unit_cochain(e, 5);
        for m in 0..=e {
            assert_eq!(checks::weighted_l1_gen(&w5, &u, m), 0);
        }
        for m in e + 1..6 {
            assert_eq!(checks::weighted_l1_gen(&w5, &u, m), w5[e]);
        }
    }

    // 5-edge 2-orbit permutation (3-cycle on {0,1,2} and 2-cycle on {3,4}) vs 5-cycle
    let n5 = 5;
    let sigma_two_orbits = [1, 2, 0, 4, 3];
    let sigma_five_cycle = [1, 2, 3, 4, 0];
    let unit_cost = |w: &[i64], e: usize| checks::weighted_l1_gen(w, &checks::unit_cochain(e, n5), n5);
    for bits in 0..32u32 {
        let w: Vec<i64> = (0..n5).map(|i| 1 + (bits >> (n5 - 1 - i) & 1) as i64).collect();
        let inv_2orb = (0..n5).all(|e| unit_cost(&w, sigma_two_orbits[e]) == unit_cost(&w, e));
        assert_eq!(inv_2orb, (w[0] == w[1] && w[1] == w[2]) && (w[3] == w[4]));
        let inv_5cyc = (0..n5).all(|e| unit_cost(&w, sigma_five_cycle[e]) == unit_cost(&w, e));
        assert_eq!(inv_5cyc, w.iter().all(|x| *x == w[0]));
        if inv_5cyc {
            for v in [[1, -2, 0, 3, -1], [0, 0, 0, 0, 0], [-1, -1, -1, -1, -1]] {
                assert_eq!(checks::weighted_l1_gen(&w, &v, n5), w[0] * checks::unweighted_l1_gen(&v, n5));
            }
        }
    }
}

fn hworld(toks: &[i64], reqs: &[(i64, i64)], views: &[i64], budget: i64) -> HWorld {
    HWorld { toks: toks.to_vec(), reqs: reqs.to_vec(), views: views.to_vec(), budget }
}

#[test]
fn test_der28_singleton_view_embedding_and_full_guard_replay() {
    // Boundary case: empty event trace
    let w0_full = FullWorld {
        sup: vec![],
        adm: vec![],
        views: vec![],
        ret: vec![],
        refusals: vec![],
        ledger: 1,
        aug_licensed: true,
        notes: vec![],
        receipts: 0,
    };
    assert_eq!(
        checks::proj_to_represented_world(&w0_full),
        checks::replay_represented_world(&[], &checks::proj_to_represented_world(&w0_full))
    );

    // Multi-step trace covering all 8 event constructors at costs (0, 0, 0, 1)
    let all_eight_trace = [
        Ev::AdmitTok(10),
        Ev::AdmitTok(20),
        Ev::Require(0, 1),
        Ev::SetBudget(2),
        Ev::AddView(vec![0]),
        Ev::Mark(vec![0], 1),
        Ev::Refuse(0, 1),
        Ev::Note(42),
        Ev::SetAugLicense(false),
    ];
    let mut wf = w0_full.clone();
    for ev in &all_eight_trace {
        wf = checks::step_full_wdp_world((0, 0, 0, 1), &wf, ev);
    }
    assert_eq!(
        checks::proj_to_represented_world(&wf),
        checks::replay_represented_world(&all_eight_trace, &checks::proj_to_represented_world(&w0_full))
    );
    // the trace is not inert: tokens, the requirement, the view and the note are all there
    assert_eq!((wf.adm.len(), wf.ret.len(), wf.views.len(), wf.notes.len()), (2, 1, 1, 1));

    // Singleton view carrier bound and membership equivalences (including the empty list)
    for n in 0..4i64 {
        for v in 0..4i64 {
            assert_eq!([v].iter().all(|p| *p < n), v < n);
        }
    }
    for vs in [vec![], vec![0], vec![1, 2], vec![0, 1, 2]] {
        let mapped: Vec<Vec<i64>> = vs.iter().map(|u| vec![*u]).collect();
        for v in 0..4i64 {
            assert_eq!(mapped.contains(&vec![v]), vs.contains(&v));
        }
    }

    // Event embedding and unconditional admitTok / require / setBudget commutation
    assert_eq!(checks::embed_hev(&HEv::AdmitTok(5)), Ev::AdmitTok(5));
    assert_eq!(checks::embed_hev(&HEv::Require(0, 1)), Ev::Require(0, 1));
    assert_eq!(checks::embed_hev(&HEv::AddView(2)), Ev::AddView(vec![2]));
    assert_eq!(checks::embed_hev(&HEv::SetBudget(3)), Ev::SetBudget(3));
    for hw_base in [hworld(&[], &[], &[], 0), hworld(&[10, 20], &[(0, 1)], &[0], 1)] {
        for licensed in [false, true] {
            for hev in [
                HEv::AdmitTok(10),  // duplicate token
                HEv::AdmitTok(30),  // novel token
                HEv::Require(0, 0), // diagonal self-pair rejected
                HEv::Require(0, 1), // valid or duplicate pair
                HEv::Require(0, 5), // out-of-bounds index rejected
                HEv::SetBudget(0),
                HEv::SetBudget(4),
            ] {
                assert_eq!(
                    checks::embed_hworld(&checks::step_hworld_guarded(&hw_base, &hev), licensed),
                    checks::step_represented_world(&checks::embed_hworld(&hw_base, licensed), &checks::embed_hev(&hev)),
                    "{hw_base:?} {hev:?}"
                );
            }
        }
    }

    // Novel, separating, licensed addView commutes even when budget == 0 or v >= len(toks)
    for budget in [0, 1, 2] {
        let hw = hworld(&[10, 20], &[(0, 1)], &[], budget);
        for v in [0, 1, 2] {
            if v < hw.toks.len() as i64 {
                assert!(checks::increase_b(hw.toks.len() as i64, &checks::embed_hworld(&hw, true).views, &[v]));
            }
            let lhs = checks::embed_hworld(&checks::step_hworld_guarded(&hw, &HEv::AddView(v)), true);
            let rhs = checks::step_represented_world(&checks::embed_hworld(&hw, true), &Ev::AddView(vec![v]));
            assert_eq!(lhs, rhs);
        }
    }

    // Exact iff characterization when budget >= 1 and v < len(toks)
    let hw_cases = [
        hworld(&[10], &[], &[], 1),             // singleton carrier: increase_b is false
        hworld(&[10, 20], &[(0, 1)], &[], 1),   // novel separating view
        hworld(&[10, 20], &[(0, 1)], &[0], 1),  // v=0 duplicate, v=1 no new separation
    ];
    for hw in &hw_cases {
        for licensed in [false, true] {
            for v in 0..hw.toks.len() as i64 {
                let lhs = checks::embed_hworld(&checks::step_hworld_guarded(hw, &HEv::AddView(v)), licensed);
                let rhs = checks::step_represented_world(&checks::embed_hworld(hw, licensed), &Ev::AddView(vec![v]));
                let expected = !hw.views.contains(&v)
                    && checks::increase_b(hw.toks.len() as i64, &checks::embed_hworld(hw, licensed).views, &[v])
                    && licensed;
                assert_eq!(lhs == rhs, expected, "{hw:?} {licensed} {v}");
            }
        }
    }
}

#[test]
fn test_der29_pair_quotient_multiplicity_and_symmetry_floor() {
    let pairs = [(false, false), (false, true), (true, false), (true, true)];
    let image = |f: fn((bool, bool)) -> u8| {
        let mut v: Vec<u8> = pairs.iter().map(|p| f(*p)).collect();
        v.sort();
        v.dedup();
        v
    };
    assert_eq!(image(checks::pair_to_fin3), [0, 1, 2]);
    assert_eq!(image(checks::pair_to_fin3_dual), [0, 1, 2]);
    for p in pairs {
        assert_eq!(checks::diag_swap(checks::diag_swap(p)), p);
        assert_ne!(checks::diag_swap(p), p);
        assert_eq!(checks::diag_swap(p).0 ^ checks::diag_swap(p).1, p.0 ^ p.1);
        assert_eq!(checks::transpose_pair(checks::transpose_pair(p)), p);
        assert_eq!(checks::transpose_pair(p) == p, !(p.0 ^ p.1));
        assert_eq!(checks::pair_to_fin3(checks::diag_swap(p)), checks::swap3(checks::pair_to_fin3(p)));
        assert_eq!(checks::pair_to_fin3(checks::transpose_pair(p)), checks::swap3(checks::pair_to_fin3(p)));
        assert_eq!(checks::offer12(checks::pair_to_fin3(p)), p.0 ^ p.1);
        assert_eq!(checks::pair_to_fin3_dual(checks::diag_swap(p)), checks::swap3(checks::pair_to_fin3_dual(p)));
        assert_eq!(checks::pair_to_fin3_dual(checks::transpose_pair(p)), checks::pair_to_fin3_dual(p));
        assert_eq!(checks::offer12(checks::pair_to_fin3_dual(p)), !(p.0 ^ p.1));
        for q in pairs {
            assert_eq!(
                checks::pair_to_fin3(p) == checks::pair_to_fin3(q),
                p == q || (!(p.0 ^ p.1) && !(q.0 ^ q.1))
            );
        }
    }
}

#[test]
fn test_der30_simplicial_cochain_exactness_and_primal_dual_l1_min() {
    let b3: Vec<(bool, bool, bool)> = (0..8u8).map(|k| (k & 4 != 0, k & 2 != 0, k & 1 != 0)).collect();
    // F2 triangle exactness on all 8 cochains
    for h in &b3 {
        let closed = !checks::d1_unsigned_f2(*h);
        assert_eq!(closed, checks::d0_unsigned_f2(checks::prim_triangle_f2(*h)) == *h);
        assert_eq!(closed, b3.iter().any(|c| checks::d0_unsigned_f2(*c) == *h));
    }

    // Z triangle exactness and primal-dual L1 minimum defect (zero, positive, negative curl)
    for h in [(0, 0, 0), (1, 1, 1), (-2, -3, 1), (3, -1, 2), (-1, 4, 3)] {
        let d1 = checks::d1_signed_cyc_int(h);
        assert_eq!(d1 == 0, checks::d0_signed_int(checks::prim_triangle_int(h)) == h);
        let res_prim = checks::residual_cochain1_int(h, checks::prim_triangle_int(h));
        assert_eq!(res_prim, (0, d1, 0));
        assert_eq!(checks::norm_l1(res_prim), d1.abs());
        for c in triples(-3, 4) {
            let res = checks::residual_cochain1_int(h, (c[0], c[1], c[2]));
            assert_eq!(checks::d1_signed_cyc_int(res), d1);
            assert!(d1.abs() <= checks::norm_l1(res));
        }
    }

    // Z tetrahedron 2-cochain exactness (ker d2 == im d1), on five samples
    for f in [[0, 0, 0, 0], [2, 3, 2, 1], [1, 1, 1, 1], [-2, 1, -1, 2], [5, 2, -1, 3]] {
        let d2 = checks::d2_tet_signed(&f);
        assert_eq!(d2 == 0, checks::d1_tet_signed(&checks::prim_tet1_int(&f)) == f);
        if d2 != 0 {
            for code in 0..729 {
                let mut h = [0i64; 6];
                let mut rest = code;
                for slot in h.iter_mut() {
                    *slot = rest % 3 - 1;
                    rest /= 3;
                }
                assert_ne!(checks::d1_tet_signed(&h), f);
            }
        }
    }
}
