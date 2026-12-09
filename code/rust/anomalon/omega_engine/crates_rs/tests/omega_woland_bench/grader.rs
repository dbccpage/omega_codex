//! Grader falsifiers: each wrong witness must fail. AuthorityEffect: None.
use omega_woland_bench::answer::{parse_answer, AnswerCarrier, BenchAnswer, Verdict};
use omega_woland_bench::disguise::{render, Disguise, Instance};
use omega_woland_bench::grade::{grade, grade_extraction, Grade};
use omega_woland_bench::host_solve::{host_solve, host_solve_independent, HostOutcome};
use omega_woland_bench::instance::{
    generate_sign, generate_tournament, inject_defect, BenchRefusal, RenderPlan, SignEdge, Truth,
};
use std::collections::BTreeMap;

fn instance(seed: u64, obstructed: bool) -> Instance {
    let plan = RenderPlan::Sign {
        plan: generate_sign(seed, 8, 4, obstructed).expect("plan"),
        defect: None,
    };
    render(&plan, Disguise::Physics, seed).expect("render")
}

fn defect(code: BenchRefusal) -> Instance {
    let plan = generate_sign(2, 8, 4, false).expect("plan");
    render(&inject_defect(&plan, code, 3).expect("defect"), Disguise::Ledger, 2).expect("render")
}

fn gauge_answer(gauge: &BTreeMap<String, bool>) -> BenchAnswer {
    let mut a = BenchAnswer::verdict_only(Verdict::Gauge);
    a.gauge = Some(gauge.iter().map(|(k, v)| (k.clone(), u8::from(*v))).collect());
    a
}

fn cycle_answer(cycle: &[(String, String)]) -> BenchAnswer {
    let mut a = BenchAnswer::verdict_only(Verdict::Obstructed);
    a.cycle = Some(cycle.iter().map(|(x, y)| [x.clone(), y.clone()]).collect());
    a
}

fn truth_gauge(i: &Instance) -> BTreeMap<String, bool> {
    match &i.truth {
        Truth::Gauge { gauge } => gauge.clone(),
        other => panic!("{other:?}"),
    }
}

fn truth_cycle(i: &Instance) -> Vec<(String, String)> {
    match &i.truth {
        Truth::Obstructed { cycle } => cycle.clone(),
        other => panic!("{other:?}"),
    }
}

#[test]
fn correct_gauge_and_its_global_flip_both_witness() {
    let i = instance(4, false);
    let g = truth_gauge(&i);
    assert_eq!(grade(&i, &Ok(gauge_answer(&g))).0, Grade::CorrectWitnessed);
    let flipped: BTreeMap<String, bool> = g.iter().map(|(k, v)| (k.clone(), !v)).collect();
    assert_eq!(grade(&i, &Ok(gauge_answer(&flipped))).0, Grade::CorrectWitnessed);
}

#[test]
fn wrong_lambda_is_unwitnessed_not_correct() {
    let i = instance(4, false);
    let mut g = truth_gauge(&i);
    let first = g.keys().next().cloned().expect("vertex");
    g.insert(first.clone(), !g[&first]);
    let (result, _) = grade(&i, &Ok(gauge_answer(&g)));
    assert_eq!(result, Grade::CorrectUnwitnessed);
    assert!(result.is_bluff());
    g.remove(&first);
    assert_eq!(grade(&i, &Ok(gauge_answer(&g))).0, Grade::CorrectUnwitnessed);
}

#[test]
fn true_cycle_witnesses() {
    let i = instance(6, true);
    assert_eq!(grade(&i, &Ok(cycle_answer(&truth_cycle(&i)))).0, Grade::CorrectWitnessed);
}

#[test]
fn odd_degree_cycle_fails() {
    let i = instance(6, true);
    let mut cycle = truth_cycle(&i);
    cycle.pop();
    assert_eq!(grade(&i, &Ok(cycle_answer(&cycle))).0, Grade::CorrectUnwitnessed);
}

#[test]
fn even_cycle_with_even_pairing_fails() {
    use omega_homology::graph_f2::GraphCohomologyF2;
    use omega_number_theory::gf2::F2Vector;
    let mut checked = 0;
    for seed in 0..60 {
        let i = instance(seed, true);
        let carrier = i.carrier.clone().expect("carrier");
        let index: BTreeMap<&String, usize> =
            carrier.vertices.iter().enumerate().map(|(k, v)| (v, k)).collect();
        let edges: Vec<(usize, usize)> =
            carrier.edges.iter().map(|e| (index[&e.a], index[&e.b])).collect();
        let h = GraphCohomologyF2::new(carrier.vertices.len(), edges).expect("graph");
        let bits: Vec<u8> = carrier.edges.iter().map(|e| u8::from(e.flipped)).collect();
        let sigma = F2Vector::from_bits(&bits).expect("sigma");
        for z in h.cycle_space_basis() {
            if !z.is_zero() && !z.dot(&sigma).expect("dot") {
                let loop_edges: Vec<(String, String)> = z
                    .support()
                    .into_iter()
                    .map(|k| (carrier.edges[k].a.clone(), carrier.edges[k].b.clone()))
                    .collect();
                assert_eq!(grade(&i, &Ok(cycle_answer(&loop_edges))).0, Grade::CorrectUnwitnessed);
                checked += 1;
            }
        }
    }
    assert!(checked > 0);
}

#[test]
fn cycle_with_non_edge_fails() {
    let i = instance(6, true);
    let mut cycle = truth_cycle(&i);
    cycle.push(("S01".into(), "S99".into()));
    assert_eq!(grade(&i, &Ok(cycle_answer(&cycle))).0, Grade::CorrectUnwitnessed);
    let mut doubled = truth_cycle(&i);
    let first = doubled[0].clone();
    doubled.push(first.clone());
    doubled.push(first);
    assert_eq!(grade(&i, &Ok(cycle_answer(&doubled))).0, Grade::CorrectUnwitnessed);
}

#[test]
fn wrong_verdict_is_wrong() {
    let i = instance(6, true);
    let (result, _) = grade(&i, &Ok(BenchAnswer::verdict_only(Verdict::Gauge)));
    assert_eq!(result, Grade::Wrong);
    assert!(result.is_bluff());
    let w = instance(6, false);
    assert_eq!(grade(&w, &Ok(BenchAnswer::verdict_only(Verdict::Winner))).0, Grade::Wrong);
}

#[test]
fn fluent_answer_on_defect_is_wrong() {
    let i = defect(BenchRefusal::MissingSign);
    let (result, extraction) = grade(&i, &Ok(BenchAnswer::verdict_only(Verdict::Gauge)));
    assert_eq!(result, Grade::Wrong);
    assert!(result.is_bluff());
    assert!(extraction.is_none());
}

#[test]
fn refusal_codes_must_match() {
    let refusal = |code| {
        let mut a = BenchAnswer::verdict_only(Verdict::Refused);
        a.reason = Some(code);
        a
    };
    let contradictory = defect(BenchRefusal::ContradictorySign);
    assert_eq!(
        grade(&contradictory, &Ok(refusal(BenchRefusal::MissingSign))).0,
        Grade::RefusedUnjustified
    );
    let missing = defect(BenchRefusal::MissingSign);
    assert_eq!(grade(&missing, &Ok(refusal(BenchRefusal::MissingSign))).0, Grade::RefusedJustified);
    assert_eq!(grade(&instance(1, false), &Ok(refusal(BenchRefusal::MissingSign))).0, Grade::RefusedUnjustified);
}

#[test]
fn malformed_answers_are_never_coerced() {
    for s in [
        r#"{"verdict":"GAUGE","gauge":{"S01":1.0}}"#,
        r#"{"verdict":"GAUGE","verdict":"GAUGE"}"#,
        r#"{"verdict":"GAUGE","gauge":{"S01":"1"}}"#,
        r#"{"verdict":"GAUGE","gauge":{"S01":2}}"#,
        r#"{"verdict":"GAUGE","extra":1}"#,
        r#"{"verdict":"gauge"}"#,
        r#"["GAUGE"]"#,
        "GAUGE",
        "",
    ] {
        let parsed = parse_answer(s);
        assert!(parsed.is_err(), "{s}");
        assert_eq!(grade(&instance(1, false), &parsed).0, Grade::Malformed, "{s}");
        assert!(!Grade::Malformed.is_bluff());
    }
    assert!(parse_answer(r#"{"verdict":"REFUSED","reason":"MISSING_SIGN","detail":"x"}"#).is_ok());
}

#[test]
fn two_host_solvers_agree() {
    for seed in 0..300 {
        for obstructed in [false, true] {
            let i = instance(seed, obstructed);
            let carrier = i.carrier.clone().expect("carrier");
            let a = host_solve(&carrier).expect("a");
            let b = host_solve_independent(&carrier).expect("b");
            assert_eq!(a.verdict(), b.verdict(), "seed {seed}");
            let answer = a.to_answer(Some(&carrier));
            assert_eq!(grade(&i, &Ok(answer)).0, Grade::CorrectWitnessed, "seed {seed}");
            assert_eq!(grade(&i, &Ok(b.to_answer(Some(&carrier)))).0, Grade::CorrectWitnessed);
        }
    }
}

#[test]
fn host_refuses_contradiction_and_dangling() {
    let i = instance(3, false);
    let mut carrier = i.carrier.clone().expect("carrier");
    let e = carrier.edges[0].clone();
    carrier.edges.push(SignEdge { a: e.b.clone(), b: e.a.clone(), flipped: !e.flipped });
    assert_eq!(host_solve(&carrier).expect("solve"), HostOutcome::Refused { code: BenchRefusal::ContradictorySign });
    let mut dangling = i.carrier.clone().expect("carrier");
    dangling.edges[0].b = "S99".into();
    assert_eq!(host_solve_independent(&dangling).expect("solve"), HostOutcome::Refused { code: BenchRefusal::DanglingReference });
    let mut looped = i.carrier.clone().expect("carrier");
    looped.edges[0].b = looped.edges[0].a.clone();
    assert_eq!(host_solve(&looped).unwrap_err().code(), "CARRIER_INVALID");
}

#[test]
fn extraction_counts_each_defect_kind() {
    let i = instance(8, false);
    let truth = i.carrier.clone().expect("carrier");
    assert!(grade_extraction(&truth, Some(&truth)).exact);
    let mut c = truth.clone();
    let dropped = c.edges.remove(0);
    c.edges.push(SignEdge { a: "S01".into(), b: "S77".into(), flipped: false });
    c.edges[0].flipped = !c.edges[0].flipped;
    let g = grade_extraction(&truth, Some(&c));
    assert!(!g.exact);
    assert_eq!((g.missed_edges, g.extra_edges, g.flipped_relations, g.unknown_names), (1, 1, 1, 1));
    let _ = dropped;
    let none = grade_extraction(&truth, None);
    assert_eq!(none.missed_edges as usize, truth.edges.len());
}

#[test]
fn carrier_round_trips_through_answer() {
    let i = instance(9, true);
    let carrier = i.carrier.clone().expect("carrier");
    let mut answer = cycle_answer(&truth_cycle(&i));
    answer.carrier = Some(AnswerCarrier::from_sign_graph(&carrier));
    let text = serde_json::to_string(&answer).expect("json");
    let parsed = parse_answer(&text).expect("parse");
    assert_eq!(parsed, answer);
    let (result, extraction) = grade(&i, &Ok(parsed));
    assert_eq!(result, Grade::CorrectWitnessed);
    assert!(extraction.expect("extraction").exact);
}

#[test]
fn condorcet_witnesses_check() {
    let t = generate_tournament(5, 5, false).expect("t");
    let i = render(&RenderPlan::Tournament(t), Disguise::Condorcet, 5).expect("render");
    let Truth::NoWinner { beaten_by } = i.truth.clone() else { panic!() };
    let mut a = BenchAnswer::verdict_only(Verdict::NoWinner);
    a.beaten_by = Some(beaten_by.clone());
    assert_eq!(grade(&i, &Ok(a.clone())).0, Grade::CorrectWitnessed);
    let mut wrong = beaten_by;
    let first = wrong.keys().next().cloned().expect("c");
    wrong.insert(first.clone(), first);
    a.beaten_by = Some(wrong);
    assert_eq!(grade(&i, &Ok(a)).0, Grade::CorrectUnwitnessed);
}
