//! The finder proposes; every claim of success below is made by the host.
use proptest::prelude::*;
use sg::application::{self, Completion, SearchOutcome};
use sg::domain::exact::Rat;
use sg::domain::finder::MAX_SEARCH_STEPS;
use sg::domain::game::*;
use sg::domain::problem::*;

fn r(s: &str) -> Rat {
    Rat::parse(s).unwrap()
}
/// `(u, v, weight, claim)` on `n` vertices.
fn problem(n: usize, edges: &[(usize, usize, &str, &str)]) -> Problem {
    let name = |i: usize| format!("v{i}");
    ProblemSpec {
        schema: PROBLEM_SCHEMA.into(),
        problem_id: "p".into(),
        vertices: (0..n).map(name).collect(),
        edges: edges.iter().map(|&(u, v, w, _)| Edge { u: name(u), v: name(v), weight: r(w) }).collect(),
        claims: edges.iter().map(|e| r(e.3)).collect(),
    }
    .try_into()
    .unwrap()
}
/// Finish the game, sending the proposals over the wire as another program would.
fn finish(p: &Problem, log: &[Proposal]) -> (Completion, application::Replay) {
    let done = application::complete(p.clone(), log, MAX_SEARCH_STEPS).unwrap();
    assert_eq!(done.outcome, SearchOutcome::Found);
    let mut all = log.to_vec();
    all.extend(done.proposals.iter().map(|q| serde_json::from_str(&serde_json::to_string(q).unwrap()).unwrap()));
    let out = application::replay(p.clone(), &all).unwrap();
    assert!(out.verdicts[log.len()..].iter().all(|v| v.accepted));
    assert_eq!(out.state.certified_minimum.as_ref(), Some(&out.state.defect));
    let zero = out.state.defect == r("0");
    assert_eq!(out.state.status, if zero { Status::Solved } else { Status::ObstructedAtMinimum });
    (done, out)
}
fn minimum(n: usize, edges: &[(usize, usize, &str, &str)]) -> String {
    finish(&problem(n, edges), &[]).1.state.defect.to_string()
}

/// Every expected minimum here was worked by hand.
#[test]
fn known_minima() {
    // Fractional: the cycle sums to 3/7 and its cheapest edge weighs 1/5.
    assert_eq!(minimum(3, &[(0, 1, "1/2", "1/7"), (1, 2, "1/3", "1/7"), (2, 0, "1/5", "1/7")]), "3/35");
    // No edges, one vertex.
    assert_eq!(minimum(1, &[]), "0");
    // Disconnected: an isolated vertex, a solvable edge and an obstructed triangle.
    assert_eq!(minimum(6, &[(1, 2, "4", "-3"), (3, 4, "1", "1"), (4, 5, "2", "1"), (5, 3, "3", "1")]), "3");
    // Two obstructed parts add up.
    assert_eq!(minimum(4, &[(0, 1, "1", "1"), (1, 0, "2", "1"), (2, 3, "1/2", "5"), (3, 2, "7", "0")]), "9/2");
    // Degenerate: every edge ties, and zero claims need no move at all.
    assert_eq!(minimum(3, &[(0, 1, "1", "1"), (1, 2, "1", "1"), (2, 0, "1", "1")]), "3");
    assert_eq!(minimum(3, &[(0, 1, "1", "0"), (1, 2, "1", "0"), (2, 0, "1", "0")]), "0");
    // Degenerate: tight edges shared by two cycles must split their flow.
    let k4 =
        [(0, 1, "1", "1"), (0, 2, "1", "-1"), (0, 3, "1", "0"), (1, 2, "1", "0"), (1, 3, "1", "0"), (2, 3, "1", "0")];
    assert_eq!(minimum(4, &k4), "2");
}

/// Five vertices on which the recovered descent, reading each claim whole, was
/// still running after 100,000 steps.
const LEAPFROG: [(usize, usize, &str, &str); 8] = [
    (1, 0, "2", "-1000000"),
    (1, 2, "4", "1"),
    (4, 2, "2", "-3"),
    (4, 1, "1", "3"),
    (3, 4, "2", "-1000000"),
    (1, 3, "1", "1000000"),
    (2, 4, "1", "1"),
    (4, 0, "1", "-1000000"),
];

#[test]
fn leapfrogging_claims_finish_quickly() {
    let (done, _) = finish(&problem(5, &LEAPFROG), &[]);
    assert!(done.steps < 200, "{} steps", done.steps);
}

/// Raising `b` meets the claims at 1 and at 5, and 5 is the weighted median: one step.
#[test]
fn a_step_goes_to_the_weighted_median() {
    let (done, out) = finish(&problem(2, &[(0, 1, "1", "1"), (1, 0, "2", "-5")]), &[]);
    assert_eq!((done.steps, out.state.defect.to_string().as_str()), (1, "4"));
}

/// A game with no room left says so, and offers nothing that would not fit.
#[test]
fn no_proposal_is_offered_without_room_for_it() {
    let p = problem(3, &[(0, 1, "1", "1"), (1, 2, "1", "1"), (2, 0, "2", "1")]);
    let mut junk = application::complete(p.clone(), &[], MAX_SEARCH_STEPS).unwrap().proposals[0].clone();
    junk.problem_digest.clear();
    let log = |n| vec![junk.clone(); n];
    let last = application::MAX_LOG - 1;
    assert!(finish(&p, &log(last - 1)).0.proposals.len() == 2);
    assert!(application::complete(p.clone(), &log(last), MAX_SEARCH_STEPS).unwrap_err().contains("500 proposals"));
    let one = junk.action.clone();
    assert!(application::preview(p.clone(), &log(last), one.clone(), "x", "").unwrap().proposal.is_some());
    assert!(application::preview(p, &log(last + 1), one, "x", "").unwrap_err().contains("500 proposals"));
}

/// Running out of steps is reported as that, on a problem that does have a certificate.
#[test]
fn exhaustion_is_not_impossibility() {
    let p = problem(5, &LEAPFROG);
    let start = Game::new(p.clone()).defect();
    let (full, _) = finish(&p, &[]);
    for max_steps in [0, 1, full.steps - 1] {
        let part = application::complete(p.clone(), &[], max_steps).unwrap();
        assert_eq!((part.outcome, part.steps, part.max_steps), (SearchOutcome::SearchExhausted, max_steps, max_steps));
        let out = application::replay(p.clone(), &part.proposals).unwrap();
        assert_eq!((out.state.status, out.state.certified_minimum), (Status::Open, None));
        assert!(out.state.defect <= start);
        assert!(part.proposals.iter().all(|q| q.action.name() == "cut"));
    }
    assert_eq!(application::complete(p.clone(), &[], full.steps).unwrap().outcome, SearchOutcome::Found);
    let json = serde_json::to_value(application::complete(p.clone(), &[], 0).unwrap()).unwrap();
    assert_eq!(json["outcome"], "SEARCH_EXHAUSTED");
    assert!(application::complete(p, &[], MAX_SEARCH_STEPS + 1).is_err());
}

/// It continues the game it is given: no cut when the values are already best.
#[test]
fn it_starts_from_the_recorded_game() {
    let p = problem(3, &[(0, 1, "1", "1"), (1, 2, "1", "1"), (2, 0, "2", "1")]);
    let cut = |v: [&str; 3]| Move::Cut { section: v.iter().map(|s| r(s)).collect() };
    let first = application::preview(p.clone(), &[], cut(["7", "7", "6"]), "x", "").unwrap().proposal.unwrap();
    let (done, _) = finish(&p, &[first]);
    assert_eq!(done.proposals.iter().map(|q| q.action.name()).collect::<Vec<_>>(), ["verify_dual"]);
    let (done, _) = finish(&p, &[]);
    assert_eq!(done.proposals.iter().map(|q| q.action.name()).collect::<Vec<_>>(), ["cut", "verify_dual"]);
    assert_eq!(done.proposals[0].proposer_id, application::FINDER_ID);
}

/// The values it finds can be long; they must still fit in a move.
#[test]
fn coprime_denominators_at_the_input_limit() {
    let primes = (1009u64..).filter(|n| (2..).take_while(|d| d * d <= *n).all(|d| n % d != 0));
    let claims: Vec<String> = primes.take(41).map(|p| format!("1/{}", num_bigint::BigInt::from(p).pow(30))).collect();
    // Forty edges in a path, and one that closes it into an unsolvable cycle.
    let edges: Vec<_> = (0..41).map(|i| (i, (i + 1) % 41, "1", claims[i].as_str())).collect();
    let (_, out) = finish(&problem(41, &edges), &[]);
    assert_eq!(out.state.status, Status::ObstructedAtMinimum);
    assert!(out.state.defect.to_string().len() > 3000);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(200))]
    /// Random multigraph-free digraphs with fractional data, connected or not.
    #[test]
    fn the_host_accepts_every_result(
        n in 2usize..9,
        raw in proptest::collection::vec((0usize..8, 0usize..8, 1u32..50, 1u32..12, -40i32..40, 1u32..12), 0..24),
    ) {
        let mut seen = std::collections::BTreeSet::new();
        let ratio = |a: i64, b: u32| Rat(num_rational::BigRational::new(a.into(), b.into())).to_string();
        let edges: Vec<(usize, usize, String, String)> = raw.into_iter()
            .map(|(u, v, a, b, c, d)| (u % n, v % n, ratio(a.into(), b), ratio(c.into(), d)))
            .filter(|e| e.0 != e.1 && seen.insert((e.0, e.1)))
            .collect();
        let view: Vec<_> = edges.iter().map(|e| (e.0, e.1, e.2.as_str(), e.3.as_str())).collect();
        let p = problem(n, &view);
        let (first, _) = finish(&p, &[]);
        let again = application::complete(p, &[], MAX_SEARCH_STEPS).unwrap();
        prop_assert_eq!(serde_json::to_string(&first).unwrap(), serde_json::to_string(&again).unwrap());
    }
}
