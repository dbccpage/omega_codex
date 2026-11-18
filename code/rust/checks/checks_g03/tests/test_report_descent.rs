//! Milestone 10.3 (DER-13002, DER-13003): report descent, memory bounds and
//! additive transport, replayed in exact integers against the Lean fixtures of
//! `lean4/Reasoning/ReportDescent.lean` and `lean4/Reasoning/WalkHolonomy.lean`.

use omega_codex_kernels::spine::information::report_descent::{
    descent_check, exactness, joint_states_needed, memory_states_needed, reunion_graph,
    transport, walk_tally, DescentFailure, Link,
};

#[test]
fn reunion_report_fixtures() {
    // P1, P2, P3: P1 and P3 reported alike.
    let report = [0u8, 1, 0];
    assert!(descent_check(&report, &[0, 1, 0]).is_ok()); // separations descend
    assert_eq!(
        descent_check(&report, &[0, 0, 1]),
        Err(DescentFailure { first: 0, second: 2 })
    ); // the comparison of the people does not
    assert_eq!(memory_states_needed(&report, &[0, 0, 1]), 2); // reunion_needs_two_states
    assert_eq!(joint_states_needed(&report, &[0, 0, 1]), 3);
    assert!(descent_check(&[0u8, 0], &[0, 1]).is_err()); // two_records_one_report
}

/// Every report map and readout on up to 4 records with 3 report values and
/// readouts in -1..=1: descent holds exactly when fibres are constant, and the
/// memory needed is at most the bounded 2B+1 = 3.
#[test]
fn exhaustive_descent_census() {
    let mut cases = 0u64;
    let mut descending = 0u64;
    for n in 0..=4u32 {
        for qc in 0..3u32.pow(n) {
            for ac in 0..3u32.pow(n) {
                let q: Vec<u32> = (0..n).map(|i| qc / 3u32.pow(i) % 3).collect();
                let a: Vec<i64> = (0..n).map(|i| (ac / 3u32.pow(i) % 3) as i64 - 1).collect();
                let constant = (0..n as usize)
                    .all(|x| (0..n as usize).all(|y| q[x] != q[y] || a[x] == a[y]));
                let got = descent_check(&q, &a);
                assert_eq!(got.is_ok(), constant);
                if let Ok(abar) = got {
                    descending += 1;
                    assert!((0..n as usize).all(|x| abar[&q[x]] == a[x]));
                    assert!(memory_states_needed(&q, &a) <= 1);
                }
                assert!(memory_states_needed(&q, &a) <= 3);
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 1 + 9 + 81 + 729 + 6561);
    assert!(descending > 0 && descending < cases);
}

#[test]
fn reunion_scream_witness() {
    let g = reunion_graph();
    assert_eq!(walk_tally(&g, 0, &[(0, true), (1, true)]), Some((2, 2)));
    assert_eq!(walk_tally(&g, 0, &[(2, true)]), Some((2, 40)));
    // closed walk direct then back along the chain: 40 - 2 = 38.
    assert_eq!(walk_tally(&g, 0, &[(2, true), (1, false), (0, false)]), Some((0, 38)));
    let (root, closed, gap) = exactness(3, &g).unwrap_err();
    let (end, total) = walk_tally(&g, root, &closed).unwrap();
    assert_eq!(end, root);
    assert_ne!(total, 0);
    assert_eq!(gap.abs(), 38);
    // the chain alone is exact, with potential 0, 1, 2 (P1 and P3 differ).
    assert_eq!(exactness(3, &g[..2]), Ok(vec![0, 1, 2]));
    // separate participants on one link: each exact, comparison 39.
    let man = [Link { from: 0, to: 1, tally: 40 }];
    let woman = [Link { from: 0, to: 1, tally: 1 }];
    assert!(exactness(2, &man).is_ok() && exactness(2, &woman).is_ok());
    assert_eq!(transport(&man, 0, &[(0, true)], 0).unwrap() - transport(&woman, 0, &[(0, true)], 0).unwrap(), 39);
    // unchained walks are refused.
    assert_eq!(walk_tally(&g, 1, &[(0, true)]), None);
}

/// Census of the source: three-link DAG weights a, b, c in -2..=2 (125 cases),
/// 19 exact; parallel pair a, b (25 cases), 5 exact. Every non-exact case
/// returns a closed walk whose tally is nonzero.
#[test]
fn exactness_census() {
    let mut exact = 0;
    for a in -2..=2 {
        for b in -2..=2 {
            for c in -2..=2 {
                let g = [
                    Link { from: 0, to: 1, tally: a },
                    Link { from: 1, to: 2, tally: b },
                    Link { from: 0, to: 2, tally: c },
                ];
                match exactness(3, &g) {
                    Ok(phi) => {
                        exact += 1;
                        assert!(g.iter().all(|l| l.tally == phi[l.to] - phi[l.from]));
                    }
                    Err((root, w, _)) => {
                        let (end, t) = walk_tally(&g, root, &w).unwrap();
                        assert!(end == root && t != 0);
                    }
                }
            }
        }
    }
    assert_eq!(exact, 19);
    let mut par = 0;
    for a in -2..=2 {
        for b in -2..=2 {
            let g = [Link { from: 0, to: 1, tally: a }, Link { from: 0, to: 1, tally: b }];
            if exactness(2, &g).is_ok() {
                par += 1;
            }
        }
    }
    assert_eq!(par, 5);
}

/// Unbounded repeat: a loop of drift w != 0 read k + 1 times at one report
/// needs k + 1 memory states.
#[test]
fn unbounded_repeat() {
    for w in [-3i64, -1, 1, 2] {
        for k in 0..20usize {
            let report = vec![0u8; k + 1];
            let readout: Vec<i64> = (0..=k as i64).map(|i| 5 + i * w).collect();
            assert_eq!(memory_states_needed(&report, &readout), k + 1);
        }
    }
}
