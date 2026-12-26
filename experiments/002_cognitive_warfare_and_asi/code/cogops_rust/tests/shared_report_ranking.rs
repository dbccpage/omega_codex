use inquiry_boundary::shared_report_ranking::{rank_traces, verify_shared_ranking, SharedRanking};
use std::collections::HashMap;

#[test]
fn every_pair_of_traces_can_rank_while_the_family_cycles() {
    let traces: [&[usize]; 3] = [&[0, 1], &[1, 2], &[2, 0]];
    for j in 0..3 {
        let pair = [traces[j], traces[(j + 1) % 3]];
        let result = rank_traces(&pair);
        assert!(matches!(result, SharedRanking::Rank(_)));
        assert!(verify_shared_ranking(&pair, &result));
    }
    let result = rank_traces(&traces);
    assert!(matches!(result, SharedRanking::Cycle(_)));
    assert!(verify_shared_ranking(&traces, &result));
    assert!(!verify_shared_ranking(
        &traces,
        &SharedRanking::Cycle(vec![&0, &2, &1])
    ));
    assert!(!verify_shared_ranking(
        &traces,
        &SharedRanking::Cycle(vec![])
    ));
}

#[test]
fn solvability_and_replay_match_exhaustive_three_report_graphs() {
    let edges: Vec<_> = (0..3).flat_map(|a| (0..3).map(move |b| [a, b])).collect();
    for mask in 0..512 {
        let traces: Vec<_> = edges
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, edge)| edge.as_slice())
            .collect();
        let expected = (0..27).any(|digits| {
            let r = [digits % 3, digits / 3 % 3, digits / 9];
            traces.iter().all(|p| r[p[0]] < r[p[1]])
        });
        let result = rank_traces(&traces);
        assert_eq!(
            expected,
            matches!(result, SharedRanking::Rank(_)),
            "mask {mask}"
        );
        assert!(verify_shared_ranking(&traces, &result), "mask {mask}");
    }
}

#[test]
fn ranks_count_longest_paths_and_cover_isolated_reports() {
    let traces: [&[usize]; 4] = [&[1, 2, 3], &[0, 3, 4], &[1, 2], &[5]];
    let result = rank_traces(&traces);
    let SharedRanking::Rank(rank) = &result else {
        panic!("acyclic constraints")
    };
    assert_eq!(
        *rank,
        HashMap::from([(&0, 0), (&1, 0), (&2, 1), (&3, 2), (&4, 3), (&5, 0)])
    );
    assert!(verify_shared_ranking(&traces, &result));
}
