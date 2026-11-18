//! Milestone 10.3 (DER-13002, DER-13003): report descent, memory bounds and
//! additive transport, replayed in exact integers against the Lean fixtures of
//! `lean4/Reasoning/ReportDescent.lean` and `lean4/Reasoning/WalkHolonomy.lean`.
//! The overflow regressions run under both overflow-check settings
//! (`cargo test` and `cargo test --release`).

use omega_codex_kernels::spine::information::report_descent::{
    descent_check, exactness, joint_states_needed, memory_states_needed, reunion_graph,
    transport, walk_tally, DescentFailure, DescentRefusal, Exactness, GraphRefusal, LengthMismatch, Link,
};

#[test]
fn reunion_report_fixtures() {
    // P1, P2, P3: P1 and P3 reported alike.
    let report = [0u8, 1, 0];
    assert!(descent_check(&report, &[0, 1, 0]).is_ok()); // separations descend
    assert_eq!(
        descent_check(&report, &[0, 0, 1]),
        Err(DescentRefusal::Differs(DescentFailure { first: 0, second: 2 }))
    ); // the comparison of the people does not
    assert_eq!(memory_states_needed(&report, &[0, 0, 1]), Ok(2)); // reunion_needs_two_states
    assert_eq!(joint_states_needed(&report, &[0, 0, 1]), Ok(3));
    assert!(descent_check(&[0u8, 0], &[0, 1]).is_err()); // two_records_one_report
}

/// Tables that break the common-record-domain term are refused, never sized.
#[test]
fn unequal_tables_refused() {
    let m = Err(LengthMismatch { report: 1, readout: 2 });
    assert_eq!(joint_states_needed(&[0u8], &[0, 1]), m);
    assert_eq!(memory_states_needed(&[0u8], &[0, 1]), m);
    assert_eq!(descent_check(&[0u8], &[0, 1]), Err(DescentRefusal::Shape(LengthMismatch { report: 1, readout: 2 })));
    assert_eq!(memory_states_needed::<u8>(&[], &[5]), Err(LengthMismatch { report: 0, readout: 1 }));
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
                    assert!(memory_states_needed(&q, &a).unwrap() <= 1);
                }
                assert!(memory_states_needed(&q, &a).unwrap() <= 3);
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
    assert_eq!(walk_tally(3, &g, 0, &[(0, true), (1, true)]), Ok((2, 2)));
    assert_eq!(walk_tally(3, &g, 0, &[(2, true)]), Ok((2, 40)));
    // closed walk direct then back along the chain: 40 - 2 = 38.
    assert_eq!(walk_tally(3, &g, 0, &[(2, true), (1, false), (0, false)]), Ok((0, 38)));
    let Ok(Exactness::Scream { root, walk, gap }) = exactness(3, &g) else { panic!("not a scream") };
    let (end, total) = walk_tally(3, &g, root, &walk).unwrap();
    assert_eq!(end, root);
    assert_ne!(total, 0);
    assert_eq!(gap.abs(), 38);
    // the chain alone is exact, with potential 0, 1, 2 (P1 and P3 differ).
    assert_eq!(exactness(3, &g[..2]), Ok(Exactness::Exact(vec![0, 1, 2])));
    // separate participants on one link: each exact, comparison 39.
    let man = [Link { from: 0, to: 1, tally: 40 }];
    let woman = [Link { from: 0, to: 1, tally: 1 }];
    assert!(matches!(exactness(2, &man), Ok(Exactness::Exact(_))));
    assert!(matches!(exactness(2, &woman), Ok(Exactness::Exact(_))));
    assert_eq!(transport(2, &man, 0, &[(0, true)], 0).unwrap() - transport(2, &woman, 0, &[(0, true)], 0).unwrap(), 39);
    // unchained walks and unknown links are refused.
    assert_eq!(walk_tally(3, &g, 1, &[(0, true)]), Err(GraphRefusal::NotChained { step: 0 }));
    assert_eq!(walk_tally(3, &g, 0, &[(9, true)]), Err(GraphRefusal::UnknownLink { step: 0 }));
}

/// Review regression (P1): tallies near i64::MAX cannot wrap into a false
/// certificate. The cycle MAX + MAX + 2 = 2^64 is not exact.
#[test]
fn overflow_cannot_certify_exactness() {
    let links = [
        Link { from: 0, to: 1, tally: i64::MAX },
        Link { from: 1, to: 2, tally: i64::MAX },
        Link { from: 2, to: 0, tally: 2 },
    ];
    let Ok(Exactness::Scream { root, walk, gap }) = exactness(3, &links) else { panic!("2^64 cycle certified") };
    assert_eq!(gap.abs(), 1i128 << 64);
    let (end, total) = walk_tally(3, &links, root, &walk).unwrap();
    assert_eq!((end, total.abs()), (root, 1i128 << 64));
    // reversing an i64::MIN link: its reverse is 2^63, not a panic or a wrap.
    let min = [Link { from: 0, to: 1, tally: i64::MIN }];
    assert_eq!(walk_tally(2, &min, 1, &[(0, false)]), Ok((0, 1i128 << 63)));
    assert_eq!(exactness(2, &min), Ok(Exactness::Exact(vec![0, i64::MIN as i128])));
}

/// Review regression (P2): a link outside the declared carrier is refused,
/// never dropped and never a panic.
#[test]
fn out_of_carrier_links_refused() {
    let off = [Link { from: 1, to: 1, tally: 1 }];
    assert_eq!(exactness(1, &off), Err(GraphRefusal::EndpointOutOfRange { link: 0 }));
    let half = [Link { from: 0, to: 1, tally: 1 }];
    assert_eq!(exactness(1, &half), Err(GraphRefusal::EndpointOutOfRange { link: 0 }));
    assert_eq!(exactness(0, &half), Err(GraphRefusal::EndpointOutOfRange { link: 0 }));
    assert_eq!(walk_tally(1, &half, 0, &[]), Err(GraphRefusal::EndpointOutOfRange { link: 0 }));
    assert_eq!(exactness(0, &[]), Ok(Exactness::Exact(vec![])));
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
                match exactness(3, &g).unwrap() {
                    Exactness::Exact(phi) => {
                        exact += 1;
                        assert!(g.iter().all(|l| l.tally as i128 == phi[l.to] - phi[l.from]));
                    }
                    Exactness::Scream { root, walk, .. } => {
                        let (end, t) = walk_tally(3, &g, root, &walk).unwrap();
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
            if matches!(exactness(2, &g), Ok(Exactness::Exact(_))) {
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
            assert_eq!(memory_states_needed(&report, &readout), Ok(k + 1));
        }
    }
}
