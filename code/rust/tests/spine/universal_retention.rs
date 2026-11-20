//! Independent oracle for OWE-9010. Enumerate equality partitions of record,
//! query, later report and summary, including the empty carrier.
use omega_codex_kernels::spine::information::sequential_retention::{
    adequate, jointly_determined, least_universal_summary, State,
};

fn partitions(n: usize) -> Vec<Vec<u32>> {
    let mut rows = vec![Vec::new()];
    for _ in 0..n {
        rows = rows.into_iter().flat_map(|row| {
            let fresh = row.iter().max().map_or(0, |c| c + 1);
            (0..=fresh).map(move |c| {
                let mut next = row.clone();
                next.push(c);
                next
            })
        }).collect();
    }
    rows
}

fn width(row: &[u32]) -> usize {
    row.iter().max().map_or(0, |c| *c as usize + 1)
}

#[test]
fn universal_retention_matches_all_reports_and_summaries_on_four_states() {
    let mut checked = 0;
    for n in 0..=4 {
        let rows = partitions(n);
        for record in &rows {
            let summaries = partitions(width(record));
            for query in &rows {
                let reports: Vec<Vec<State>> = rows.iter().map(|later| {
                    (0..n).map(|i| State {
                        record: record[i], query: query[i], later: later[i],
                    }).collect()
                }).filter(|xs: &Vec<State>| jointly_determined(xs)).collect();
                let expected = summaries.iter().filter(|s| {
                    reports.iter().all(|xs| adequate(xs, &|b| s[b as usize]))
                }).map(|s| width(s)).min().unwrap();
                assert_eq!(least_universal_summary(&reports[0]), expected,
                    "record {record:?}, query {query:?}");
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 256); // 1² + 1² + 2² + 5² + 15²
}

#[test]
fn mixed_fibres_and_equal_pure_queries_have_different_costs() {
    let pairs = [(12,1),(12,7),(50,7),(50,1),(70,1),(99,1),(40,7),(40,7)];
    let states: Vec<_> = pairs.into_iter().map(|(record, query)| State { record, query, later: 0 }).collect();
    assert_eq!(least_universal_summary(&states), 4);
}
