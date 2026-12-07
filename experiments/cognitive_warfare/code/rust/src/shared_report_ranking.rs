use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::Hash;

#[derive(Debug)]
pub enum SharedRanking<'a, R> {
    Rank(HashMap<&'a R, usize>),
    /// A nonempty sequence of vertices with a directed edge from each
    /// vertex to the next, including the last vertex back to the first.
    Cycle(Vec<&'a R>),
}

/// Combine consecutive comparisons from every trace. Acyclic constraints get
/// longest-path ranks. Otherwise return a directed cycle of required comparisons.
pub fn rank_traces<'a, R: Eq + Hash>(traces: &[&'a [R]]) -> SharedRanking<'a, R> {
    let mut index = HashMap::new();
    let mut reports = Vec::new();
    for report in traces.iter().flat_map(|trace| trace.iter()) {
        index.entry(report).or_insert_with(|| {
            let id = reports.len();
            reports.push(report);
            id
        });
    }

    let mut successors = vec![Vec::new(); reports.len()];
    let mut incoming = vec![0; reports.len()];
    for pair in traces.iter().flat_map(|trace| trace.windows(2)) {
        let (from, to) = (index[&pair[0]], index[&pair[1]]);
        successors[from].push(to);
        incoming[to] += 1;
    }
    let mut ready: VecDeque<_> = (0..reports.len()).filter(|&id| incoming[id] == 0).collect();
    let mut rank = vec![0; reports.len()];
    while let Some(from) = ready.pop_front() {
        for &to in &successors[from] {
            rank[to] = rank[to].max(rank[from] + 1);
            incoming[to] -= 1;
            if incoming[to] == 0 {
                ready.push_back(to);
            }
        }
    }
    let Some(start) = incoming.iter().position(|&count| count > 0) else {
        return SharedRanking::Rank(reports.into_iter().zip(rank).collect());
    };

    // Every residual vertex has a residual predecessor. Following
    // predecessors reaches a repeated vertex and traverses a cycle backward.
    let mut predecessor = vec![None; reports.len()];
    for (from, edges) in successors
        .iter()
        .enumerate()
        .filter(|(id, _)| incoming[*id] > 0)
    {
        for &to in edges {
            predecessor[to] = Some(from);
        }
    }
    let mut walk = Vec::new();
    let mut seen = HashMap::new();
    let mut here = start;
    loop {
        if let Some(&offset) = seen.get(&here) {
            return SharedRanking::Cycle(
                walk[offset..].iter().rev().map(|&id| reports[id]).collect(),
            );
        }
        seen.insert(here, walk.len());
        walk.push(here);
        here = predecessor[here].expect("remaining incoming edge has a remaining predecessor");
    }
}

/// Replay a ranking or check every comparison in a claimed cycle against the traces.
pub fn verify_shared_ranking<R: Eq + Hash>(traces: &[&[R]], result: &SharedRanking<'_, R>) -> bool {
    match result {
        SharedRanking::Rank(rank) => traces
            .iter()
            .all(|trace| crate::report_grounded_ranking::verify_trace_rank(trace, rank)),
        SharedRanking::Cycle(cycle) => {
            let edges: HashSet<_> = traces
                .iter()
                .flat_map(|trace| trace.windows(2))
                .map(|pair| (&pair[0], &pair[1]))
                .collect();
            !cycle.is_empty()
                && cycle
                    .iter()
                    .zip(cycle.iter().cycle().skip(1))
                    .all(|(&from, &to)| edges.contains(&(from, to)))
        }
    }
}
