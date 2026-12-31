use proptest::prelude::*;
use sg::application::{self, MAX_LOG};
use sg::domain::exact::{Rat, MAX_RATIONAL_CHARS};
use sg::domain::game::*;
use sg::domain::problem::*;

fn r(s: &str) -> Rat {
    Rat::parse(s).unwrap()
}
fn rs(v: &[&str]) -> Vec<Rat> {
    v.iter().map(|s| r(s)).collect()
}
fn edge(u: &str, v: &str, w: &str) -> Edge {
    Edge { u: u.into(), v: v.into(), weight: r(w) }
}
fn spec(edges: Vec<Edge>, claims: &[&str]) -> ProblemSpec {
    ProblemSpec {
        schema: PROBLEM_SCHEMA.into(),
        problem_id: "p".into(),
        vertices: vec!["a".into(), "b".into(), "c".into()],
        edges,
        claims: rs(claims),
    }
}
fn triangle() -> Problem {
    spec(vec![edge("a", "b", "1"), edge("b", "c", "1"), edge("c", "a", "1")], &["1", "1", "1"]).try_into().unwrap()
}
fn path() -> Problem {
    spec(vec![edge("a", "b", "1"), edge("b", "c", "1")], &["1", "2"]).try_into().unwrap()
}
fn honest(g: &Game, action: Move) -> Proposal {
    let (post, cost) = g.preview(&action).expect("move passes its check");
    Proposal {
        schema: PROPOSAL_SCHEMA.into(),
        proposer_id: "t".into(),
        problem_digest: g.problem_digest().into(),
        parent_state_digest: g.state_digest().into(),
        action,
        claimed_post_state_digest: post,
        claimed_defect: Some(cost.to_string()),
        rationale: String::new(),
    }
}
fn blind(g: &Game, action: Move) -> Proposal {
    Proposal {
        schema: PROPOSAL_SCHEMA.into(),
        proposer_id: "t".into(),
        problem_digest: g.problem_digest().into(),
        parent_state_digest: g.state_digest().into(),
        action,
        claimed_post_state_digest: String::new(),
        claimed_defect: None,
        rationale: String::new(),
    }
}
fn cut(v: &[&str]) -> Move {
    Move::Cut { section: rs(v) }
}
fn code(g: &mut Game, p: &Proposal) -> RefusalCode {
    let before = (g.state_digest().to_owned(), g.section().to_vec(), g.events().len(), g.certified_minimum().cloned());
    let refused = g.submit(p).expect_err("must be refused").code;
    let after = (g.state_digest().to_owned(), g.section().to_vec(), g.events().len(), g.certified_minimum().cloned());
    assert_eq!(before, after, "a refused move must not change the game");
    refused
}

#[test]
fn rationals_have_one_spelling() {
    for ok in ["0", "1", "-3", "3/4", "-7/2"] {
        assert_eq!(r(ok).to_string(), ok);
    }
    for bad in ["", "-0", "01", "+1", "2/4", "4/1", "1/0", "1/-2", "0.5", "1e3", " 1", "a"] {
        assert!(Rat::parse(bad).is_err(), "{bad:?}");
    }
    let edge_of_limit = "1".repeat(MAX_RATIONAL_CHARS);
    assert!(Rat::parse(&edge_of_limit).is_ok());
    assert!(Rat::parse(&format!("{edge_of_limit}1")).is_err());
    assert!(serde_json::from_str::<Rat>("1").is_err(), "JSON numbers are refused");
}

/// The legacy host checked these only in `new`, so a deserialized problem with a
/// matching digest skipped them and then panicked inside the defect sum.
#[test]
fn invalid_problems_cannot_be_built_or_deserialized() {
    let good = vec![edge("a", "b", "1")];
    let cases: Vec<(&str, ProblemSpec)> = vec![
        ("schema", ProblemSpec { schema: "sg.problem/v2".into(), ..spec(good.clone(), &["1"]) }),
        ("id", ProblemSpec { problem_id: "".into(), ..spec(good.clone(), &["1"]) }),
        ("id chars", ProblemSpec { problem_id: "a b".into(), ..spec(good.clone(), &["1"]) }),
        ("id long", ProblemSpec { problem_id: "a".repeat(MAX_NAME_CHARS + 1), ..spec(good.clone(), &["1"]) }),
        ("no vertices", ProblemSpec { vertices: vec![], ..spec(vec![], &[]) }),
        ("vertex name", ProblemSpec { vertices: vec!["a".into(), "".into()], ..spec(vec![], &[]) }),
        ("dup vertex", ProblemSpec { vertices: vec!["a".into(), "a".into()], ..spec(vec![], &[]) }),
        ("claims", spec(good.clone(), &[])),
        ("unknown vertex", spec(vec![edge("a", "z", "1")], &["1"])),
        ("self loop", spec(vec![edge("a", "a", "1")], &["1"])),
        ("zero weight", spec(vec![edge("a", "b", "0")], &["1"])),
        ("negative weight", spec(vec![edge("a", "b", "-1")], &["1"])),
        ("dup edge", spec(vec![edge("a", "b", "1"), edge("a", "b", "2")], &["1", "1"])),
    ];
    for (name, case) in cases {
        let json = serde_json::to_string(&case).unwrap();
        assert!(serde_json::from_str::<Problem>(&json).is_err(), "{name}");
        assert!(Problem::try_from(case).is_err(), "{name}");
    }
    let names = |n: usize| (0..n).map(|i| format!("v{i}")).collect::<Vec<_>>();
    let sized = |n| ProblemSpec { vertices: names(n), ..spec(vec![], &[]) };
    assert!(Problem::try_from(sized(MAX_VERTICES)).is_ok());
    assert!(Problem::try_from(sized(MAX_VERTICES + 1)).is_err());
    let many = |m: usize| {
        let v = names(40);
        let edges: Vec<Edge> = (0..40)
            .flat_map(|i| (0..40).filter(move |j| *j != i).map(move |j| (i, j)))
            .take(m)
            .map(|(i, j)| edge(&format!("v{i}"), &format!("v{j}"), "1"))
            .collect();
        ProblemSpec { vertices: v, claims: vec![r("0"); m], edges, ..spec(vec![], &[]) }
    };
    assert!(Problem::try_from(many(MAX_EDGES)).is_ok());
    assert!(Problem::try_from(many(MAX_EDGES + 1)).is_err());
    assert!(Problem::try_from(ProblemSpec { problem_id: "a".repeat(MAX_NAME_CHARS), ..spec(good, &["1"]) }).is_ok());
}

#[test]
fn problem_digest_separates_every_field() {
    let base = spec(vec![edge("a", "b", "1")], &["1"]);
    let d = |s: ProblemSpec| problem_digest(&s.try_into().unwrap());
    let original = d(base.clone());
    let mut variants = vec![
        ProblemSpec { problem_id: "q".into(), ..base.clone() },
        ProblemSpec { vertices: vec!["a".into(), "b".into()], ..base.clone() },
        ProblemSpec { claims: rs(&["2"]), ..base.clone() },
    ];
    for e in [edge("b", "a", "1"), edge("a", "c", "1"), edge("a", "b", "2")] {
        variants.push(ProblemSpec { edges: vec![e], ..base.clone() });
    }
    for v in variants {
        assert_ne!(d(v), original);
    }
}

#[test]
fn cut_descends_and_solves() {
    let mut g = Game::new(path());
    assert_eq!((g.status(), g.defect()), (Status::Open, r("3")));
    let p = honest(&g, cut(&["0", "1", "3"]));
    let event = g.submit(&p).unwrap().clone();
    assert_eq!(event.event_id, "ev_0001_cut");
    assert_eq!(event.parent_event_digest, None);
    assert_eq!(event.evidence, Evidence::Descent { before: r("3"), after: r("0") });
    assert_eq!(event.proposer_id, "t");
    assert_eq!((g.status(), g.certified_minimum()), (Status::Solved, Some(&r("0"))));
    assert_eq!(g.residuals(), rs(&["0", "0"]));
    let v = honest(&g, Move::VerifyZero {});
    let second = g.submit(&v).unwrap().clone();
    assert_eq!(second.parent_event_digest, Some(event.event_digest.clone()));
    assert_ne!(second.event_digest, event.event_digest);
    assert_eq!(second.evidence, Evidence::Solved {});
}

#[test]
fn every_refusal_is_typed_and_changes_nothing() {
    let mut g = Game::new(triangle());
    let zero = cut(&["0", "1", "2"]);
    let good = honest(&g, zero.clone());
    let with = |f: &dyn Fn(&mut Proposal)| {
        let mut p = good.clone();
        f(&mut p);
        p
    };
    assert_eq!(code(&mut g, &with(&|p| p.schema = "x".into())), RefusalCode::UnknownSchema);
    assert_eq!(code(&mut g, &with(&|p| p.problem_digest = "x".into())), RefusalCode::ProblemDigestMismatch);
    assert_eq!(code(&mut g, &with(&|p| p.parent_state_digest = "x".into())), RefusalCode::ParentStateMismatch);
    assert_eq!(code(&mut g, &with(&|p| p.proposer_id = "".into())), RefusalCode::FormatViolation);
    assert_eq!(code(&mut g, &with(&|p| p.proposer_id = "a".repeat(65))), RefusalCode::FormatViolation);
    assert_eq!(code(&mut g, &with(&|p| p.proposer_id = "a\u{202e}".into())), RefusalCode::FormatViolation);
    assert_eq!(code(&mut g, &with(&|p| p.rationale = "\n".into())), RefusalCode::CarrierViolation);
    assert_eq!(
        code(&mut g, &with(&|p| p.rationale = "a".repeat(MAX_RATIONALE_BYTES + 1))),
        RefusalCode::CarrierViolation
    );
    assert_eq!(
        code(&mut g, &with(&|p| p.claimed_post_state_digest = "x".into())),
        RefusalCode::PostStateDigestMismatch
    );
    // Legacy ignored claimed_defect.
    assert_eq!(code(&mut g, &with(&|p| p.claimed_defect = Some("0".into()))), RefusalCode::ClaimedDefectMismatch);
    let m = blind(&g, Move::Assert { edge_index: 0, claim: r("9") });
    assert_eq!(code(&mut g, &m), RefusalCode::UnlicensedProblemMutation);
    for (action, expected) in [
        (cut(&["0", "0"]), RefusalCode::DimensionMismatch),
        (cut(&["0", "0", "0"]), RefusalCode::StationaryCut),
        (cut(&["0", "9", "0"]), RefusalCode::DefectIncrease),
        (Move::VerifyZero {}, RefusalCode::NonzeroObstruction),
        (Move::VerifyDual { dual: rs(&["1"]) }, RefusalCode::DimensionMismatch),
        (Move::VerifyDual { dual: rs(&["1", "0", "0"]) }, RefusalCode::DualNotCirculation),
        (Move::VerifyDual { dual: rs(&["2", "2", "2"]) }, RefusalCode::DualExceedsWeight),
        (Move::VerifyDual { dual: rs(&["0", "0", "0"]) }, RefusalCode::DualityGap),
        (Move::Retract { target_event_id: "ev_0001_cut".into() }, RefusalCode::EventNotFound),
    ] {
        assert!(g.preview(&action).is_err());
        let p = blind(&g, action);
        assert_eq!(code(&mut g, &p), expected);
    }
    // The boundaries themselves are admitted.
    let p = with(&|p| {
        p.proposer_id = "a".repeat(64);
        p.rationale = format!("{}→", "a".repeat(MAX_RATIONALE_BYTES - 3));
        p.claimed_defect = None;
    });
    assert!(g.submit(&p).is_ok());
    // The same proposal is now stale.
    assert_eq!(code(&mut g, &p), RefusalCode::ParentStateMismatch);
}

#[test]
fn a_dual_certificate_establishes_the_minimum_and_survives_retraction() {
    let mut g = Game::new(triangle());
    let dual = Move::VerifyDual { dual: rs(&["1", "1", "1"]) };
    // At the zero section the defect is already minimal.
    let p = honest(&g, dual.clone());
    let e = g.submit(&p).unwrap();
    assert_eq!(e.evidence, Evidence::Minimal { dual: rs(&["1", "1", "1"]), lower_bound: r("3") });
    assert_eq!((g.status(), g.certified_minimum()), (Status::ObstructedAtMinimum, Some(&r("3"))));
    let p = honest(&g, Move::Retract { target_event_id: "ev_0001_verify_dual".into() });
    g.submit(&p).unwrap();
    assert_eq!(g.certified_minimum(), Some(&r("3")));
    assert_eq!(g.events().len(), 2, "history is kept");
}

#[test]
fn retraction_restores_the_section_before_the_target() {
    let mut g = Game::new(path());
    let p = honest(&g, cut(&["0", "1", "1"]));
    g.submit(&p).unwrap();
    let p = honest(&g, cut(&["0", "1", "3"]));
    g.submit(&p).unwrap();
    let p = honest(&g, Move::Retract { target_event_id: "ev_0002_cut".into() });
    g.submit(&p).unwrap();
    assert_eq!(g.section(), rs(&["0", "1", "1"]));
    let p = honest(&g, Move::Retract { target_event_id: "ev_0001_cut".into() });
    g.submit(&p).unwrap();
    assert_eq!(g.section(), rs(&["0", "0", "0"]));
    assert_eq!(g.events().last().unwrap().evidence, Evidence::Restored { target_event_id: "ev_0001_cut".into() });
}

#[test]
fn obstructed_is_distinct_from_open_and_from_at_minimum() {
    // Weights 1, 1, 2: a certificate found at an optimum applies after retracting.
    let p: Problem =
        spec(vec![edge("a", "b", "1"), edge("b", "c", "1"), edge("c", "a", "2")], &["1", "1", "1"]).try_into().unwrap();
    let mut g = Game::new(p);
    assert_eq!(g.status(), Status::Open);
    let c = honest(&g, cut(&["0", "0", "-1"]));
    g.submit(&c).unwrap();
    let d = honest(&g, Move::VerifyDual { dual: rs(&["1", "1", "1"]) });
    g.submit(&d).unwrap();
    assert_eq!(g.status(), Status::ObstructedAtMinimum);
    let back = honest(&g, Move::Retract { target_event_id: "ev_0001_cut".into() });
    g.submit(&back).unwrap();
    assert_eq!((g.defect(), g.certified_minimum()), (r("4"), Some(&r("3"))));
    assert_eq!(g.status(), Status::Obstructed);
}

/// Regression: a defect longer than the input literal bound made the host's own
/// preview unsubmittable.
#[test]
fn a_long_exact_defect_stays_submittable() {
    let big = |k: &str| format!("1/1{}{k}", "0".repeat(40));
    let claims = [big("57"), big("99"), big("31")];
    let p: Problem = spec(
        vec![edge("a", "b", "1"), edge("b", "c", "1"), edge("c", "a", "1")],
        &[&claims[0], &claims[1], &claims[2]],
    )
    .try_into()
    .unwrap();
    // Four coprime denominators, one per value or claim, push the sum past the literal length of its parts.
    let section = vec![r("0"), Rat::parse(&claims[0]).unwrap(), r("0")];
    let out = application::preview(p.clone(), &[], Move::Cut { section }, "x", "").unwrap();
    let proposal = out.proposal.unwrap();
    assert!(proposal.claimed_defect.as_ref().unwrap().len() > MAX_INPUT_CHARS);
    let wire = serde_json::to_string(&proposal).unwrap();
    let back: Proposal = serde_json::from_str(&wire).unwrap();
    assert!(application::replay(p, &[back]).unwrap().verdicts[0].accepted);
}

#[test]
fn replay_and_log_bound() {
    let g = Game::new(path());
    let p = honest(&g, cut(&["0", "1", "3"]));
    let log = vec![p.clone(), p.clone()];
    let out = application::replay(path(), &log).unwrap();
    assert!(out.verdicts[0].accepted && !out.verdicts[1].accepted);
    assert_eq!(out.verdicts[0].event_id.as_deref(), Some("ev_0001_cut"));
    assert_eq!(out.verdicts[1].index, 1);
    assert_eq!(out.authority_effect, "None");
    assert!(application::replay(path(), &vec![p.clone(); MAX_LOG]).is_ok());
    assert!(application::replay(path(), &vec![p; MAX_LOG + 1]).is_err());
}

#[test]
fn prompt_is_bound_to_the_state() {
    let a = application::prompt(path(), &[]).unwrap();
    let g = Game::new(path());
    let b = application::prompt(path(), &[honest(&g, cut(&["0", "1", "1"]))]).unwrap();
    assert_eq!(a.state_digest, g.state_digest());
    assert_ne!(a.text_sha256, b.text_sha256);
    assert_eq!(a.text_sha256, framed_sha256(a.template_id, a.text.as_bytes()));
    for line in ["[0] a -> b  weight 1  claim 1", "  c = 0", "Defect: 3"] {
        assert!(a.text.contains(line), "{line}");
    }
}

#[test]
fn framing_keeps_domain_and_payload_apart() {
    assert_ne!(framed_sha256("ab", b"c"), framed_sha256("a", b"bc"));
    assert_eq!(framed_sha256("", b"").len(), 64);
}

proptest! {
    /// Weak duality, sampled: an accepted dual bounds every section.
    #[test]
    fn a_certified_minimum_is_never_beaten(x in proptest::collection::vec(-50i64..50, 3)) {
        let section: Vec<Rat> = x.iter().map(|v| r(&v.to_string())).collect();
        prop_assert!(defect(&triangle(), &section).unwrap() >= r("3"));
    }

    /// Accepted cuts never increase the defect, and a replayed log reproduces the state.
    #[test]
    fn descent_and_replay(moves in proptest::collection::vec(proptest::collection::vec(-4i64..5, 3), 0..12)) {
        let mut g = Game::new(triangle());
        let mut log = Vec::new();
        for m in moves {
            let action = Move::Cut { section: m.iter().map(|v| r(&v.to_string())).collect() };
            let before = g.defect();
            let p = if g.preview(&action).is_ok() { honest(&g, action) } else { blind(&g, action) };
            log.push(p.clone());
            let _ = g.submit(&p);
            prop_assert!(g.defect() <= before);
        }
        let out = application::replay(triangle(), &log).unwrap();
        prop_assert_eq!(out.state.state_digest.as_str(), g.state_digest());
        prop_assert_eq!(out.events.as_slice(), g.events());
    }
}

/// A solved game that is retracted is open again, never "obstructed".
#[test]
fn a_zero_minimum_is_not_an_obstruction() {
    let mut g = Game::new(path());
    let p = honest(&g, cut(&["0", "1", "3"]));
    g.submit(&p).unwrap();
    let p = honest(&g, Move::Retract { target_event_id: "ev_0001_cut".into() });
    g.submit(&p).unwrap();
    assert_eq!((g.certified_minimum(), g.status()), (Some(&r("0")), Status::Open));
}

/// Digest layout pinned by an independent computation (Python hashlib) of the
/// framing: u32 length, domain, u64 length, JSON array of strings.
#[test]
fn digests_match_an_independent_computation() {
    let mut g = Game::new(path());
    assert_eq!(g.problem_digest(), "cef03a51928e9311766bee7d1d60c2123da7bd0038037a37eb0489fd60ed70e0");
    assert_eq!(g.state_digest(), "86824ce1037b5d18f7ed3a75f16a814aac8c761842f95ae477f613da3a8b56ef");
    let p = honest(&g, cut(&["0", "1", "3"]));
    g.submit(&p).unwrap();
    assert_eq!(g.state_digest(), "0f550b9b0869e33352ecebab186fd256c9a7d96c20bd534d7a2ae3ce9a3c31d2");
}

/// Consecutive primes are pairwise coprime, so sums of 1/p never shrink.
fn primes(from: u64, count: usize) -> Vec<u64> {
    (from..).filter(|n| (2..).take_while(|d| d * d <= *n).all(|d| n % d != 0)).take(count).collect()
}
/// `den` padded by a common power keeps the literals long and the reduced sums longer.
fn long_path(edges: usize) -> (Problem, Vec<Rat>) {
    let claims: Vec<Rat> = primes(1009, edges)
        .iter()
        .map(|p| {
            let den = num_bigint::BigInt::from(*p).pow(18);
            Rat(num_rational::BigRational::new(1.into(), den))
        })
        .collect();
    let mut section = vec![r("0")];
    for c in &claims {
        section.push(Rat(&section.last().unwrap().0 + &c.0));
    }
    let names: Vec<String> = (0..=edges).map(|i| format!("v{i}")).collect();
    let spec = ProblemSpec {
        edges: (0..edges).map(|i| edge(&names[i], &names[i + 1], "1")).collect(),
        vertices: names,
        claims,
        ..spec(vec![], &[])
    };
    (spec.try_into().unwrap(), section)
}

/// Regression: this problem has an exact solution, but with one 96 character
/// limit for claims and moves alike its solution could not be written down.
#[test]
fn a_solution_longer_than_its_claims_can_be_submitted() {
    let (p, section) = long_path(63);
    assert!(section.last().unwrap().to_string().len() > 20 * MAX_INPUT_CHARS);
    let action = Move::Cut { section };
    let proposal = application::preview(p.clone(), &[], action, "x", "").unwrap().proposal.unwrap();
    let wire = serde_json::to_string(&proposal).unwrap();
    let out = application::replay(p, &[serde_json::from_str(&wire).unwrap()]).unwrap();
    assert_eq!(out.state.status, Status::Solved);
}

#[test]
fn weights_and_claims_are_bounded_apart_and_together() {
    let one = |n: usize| spec(vec![edge("a", "b", "1")], &[&"1".repeat(n)]);
    assert!(Problem::try_from(one(MAX_INPUT_CHARS)).is_ok());
    assert!(Problem::try_from(one(MAX_INPUT_CHARS + 1)).is_err());
    let many = |last: usize| {
        let names: Vec<String> = (0..=43).map(|i| format!("v{i}")).collect();
        let mut claims = vec![r(&"1".repeat(95)); 42];
        claims.push(r(&"1".repeat(last)));
        ProblemSpec {
            edges: (0..43).map(|i| edge(&names[i], &names[i + 1], "1")).collect(),
            vertices: names,
            claims,
            ..spec(vec![], &[])
        }
    };
    let rest = MAX_INPUT_CHARS_TOTAL - 42 * 96 - 1;
    assert!(Problem::try_from(many(rest)).is_ok());
    assert!(Problem::try_from(many(rest + 1)).is_err());
}

/// Regression: short coprime denominators made one replay take many seconds.
#[test]
fn a_move_with_too_large_a_common_denominator_is_refused() {
    let power = |b: u32, e: u32| Rat(num_rational::BigRational::new(1.into(), num_bigint::BigInt::from(b).pow(e)));
    let mut g = Game::new(triangle());
    let fits = power(2, MAX_COMMON_DENOMINATOR_BITS as u32 - 1);
    let over = power(2, MAX_COMMON_DENOMINATOR_BITS as u32);
    // Each value alone would fit; their common denominator does not.
    let half = [power(2, 7000), power(3, 5000)];
    let m = |a: &Rat, b: &Rat| Move::Cut { section: vec![r("0"), a.clone(), b.clone()] };
    assert!(g.preview(&m(&fits, &r("0"))).is_ok());
    for bad in [m(&over, &r("0")), m(&half[0], &half[1]), Move::VerifyDual { dual: vec![over.clone(); 3] }] {
        let p = blind(&g, bad);
        assert_eq!(code(&mut g, &p), RefusalCode::FormatViolation);
    }
}

/// Regression: preview used to offer proposals that submission then refused.
#[test]
fn a_previewed_proposal_is_always_accepted() {
    for (who, why, expected) in [
        ("", "", RefusalCode::FormatViolation),
        ("a b", "", RefusalCode::FormatViolation),
        ("a", "\u{e9}", RefusalCode::CarrierViolation),
    ] {
        let out = application::preview(path(), &[], cut(&["0", "1", "3"]), who, why).unwrap();
        assert!(out.proposal.is_none());
        assert_eq!(out.refusal.unwrap().code, expected);
    }
}

#[test]
fn defect_zero_at_the_start_is_already_the_minimum() {
    let g = Game::new(spec(vec![edge("a", "b", "1")], &["0"]).try_into().unwrap());
    assert_eq!((g.status(), g.certified_minimum()), (Status::Solved, Some(&r("0"))));
}

/// Regression: a changed rationale, or a dropped refusal, left every digest in
/// the replay unchanged.
#[test]
fn the_log_digest_covers_the_whole_record() {
    let g = Game::new(path());
    let p = honest(&g, cut(&["0", "1", "3"]));
    let refused = blind(&g, Move::VerifyZero {});
    let d = |log: &[Proposal]| application::replay(path(), log).unwrap();
    let base = d(&[refused.clone(), p.clone()]);
    let reworded = d(&[refused, Proposal { rationale: "other".into(), ..p.clone() }]);
    let dropped = d(&[p]);
    assert_eq!(base.events, reworded.events);
    assert_eq!(base.events, dropped.events);
    let all = [&base.log_digest, &reworded.log_digest, &dropped.log_digest];
    assert!(all[0] != all[1] && all[1] != all[2] && all[0] != all[2]);
}

/// Equal-defect cuts are allowed, so a game can go round forever: nothing here
/// promises that play ends.
#[test]
fn equal_cuts_can_cycle() {
    let mut g = Game::new(triangle());
    for i in 0..6 {
        let p = honest(&g, if i % 2 == 0 { cut(&["0", "1", "2"]) } else { cut(&["0", "0", "0"]) });
        g.submit(&p).unwrap();
        assert_eq!(g.defect(), r("3"));
    }
}

/// A proposer must be able to choose every move from the prompt alone.
#[test]
fn the_prompt_names_events_residuals_and_the_minimum() {
    let g = Game::new(path());
    let text = application::prompt(path(), &[honest(&g, cut(&["0", "1", "1"]))]).unwrap().text;
    for line in ["ev_0001_cut  defect 2", "  [1] 2", "Certified minimum: none", "inflow = outflow"] {
        assert!(text.contains(line), "{line} missing from\n{text}");
    }
    assert!(application::prompt(path(), &[]).unwrap().text.contains("restores the values before it):\n  none\n"));
}

/// Values worked by hand; every quantity has its own denominator.
#[test]
fn fractional_weights_claims_and_duals_are_exact() {
    let p: Problem =
        spec(vec![edge("a", "b", "1/2"), edge("b", "c", "1/3"), edge("c", "a", "1/5")], &["1/7", "1/7", "1/7"])
            .try_into()
            .unwrap();
    assert_eq!(defect(&p, &rs(&["0", "1/2", "1/4"])).unwrap(), r("163/420"));
    let best = rs(&["0", "1/7", "2/7"]);
    let mut g = Game::new(p);
    g.submit(&honest(&g, Move::Cut { section: best })).unwrap();
    let mut dual = |v: [&str; 3]| {
        let p = blind(&g, Move::VerifyDual { dual: rs(&v) });
        let r = g.submit(&p).unwrap_err();
        (r.code, r.detail)
    };
    assert_eq!(dual(["1/6", "1/6", "1/6"]), (RefusalCode::DualityGap, "<z, r> = 1/14 but defect = 3/35".into()));
    assert_eq!(dual(["1/5", "1/6", "1/5"]), (RefusalCode::DualNotCirculation, "divergence 1/30 at vertex b".into()));
    g.submit(&honest(&g, Move::VerifyDual { dual: rs(&["1/5", "1/5", "1/5"]) })).unwrap();
    assert_eq!(g.certified_minimum(), Some(&r("3/35")));
}

/// An event keeps the whole section, so short moves over long values could turn a
/// small request into an answer hundreds of times its size.
#[test]
fn the_values_a_game_records_are_bounded() {
    let n = 64;
    let p = ProblemSpec {
        schema: PROBLEM_SCHEMA.into(),
        problem_id: "p".into(),
        vertices: (0..n).map(|i| format!("v{i}")).collect(),
        edges: vec![],
        claims: vec![],
    };
    let p: Problem = p.try_into().unwrap();
    let long = |i: usize| r(&format!("1{}{}/1{}", "0".repeat(4100), 10 * i + 1001, "0".repeat(4095)));
    let mut g = Game::new(p.clone());
    let mut log = vec![honest(&g, Move::Cut { section: (0..n).map(long).collect() })];
    g.submit(&log[0]).unwrap();
    // Two events of this size, with the longest dual there can be, are allowed.
    assert!(g.recorded_bits() * 2 + 256 * 28_000 < application::MAX_RECORDED_BITS);
    while g.recorded_bits() + g.recorded_bits() / log.len() as u64 <= application::MAX_RECORDED_BITS {
        log.push(honest(&g, Move::VerifyZero {}));
        g.submit(log.last().unwrap()).unwrap();
    }
    assert!((20..80).contains(&log.len()), "{}", log.len());
    let whole = application::replay(p.clone(), &log).unwrap();
    assert!(serde_json::to_vec(&whole).unwrap().len() < 32 << 20);
    let more = application::preview(p.clone(), &log, Move::VerifyZero {}, "t", "").unwrap_err();
    assert!(more.contains("bits"), "{more}");
    log.push(honest(&g, Move::VerifyZero {}));
    assert_eq!(application::replay(p, &log).unwrap_err(), more);
}

/// Counted by hand, numerator bits plus denominator bits, zero being 0/1.
#[test]
fn recorded_bits_count_sections_and_duals() {
    let mut g = Game::new(triangle());
    g.submit(&honest(&g, cut(&["0", "1", "2"]))).unwrap();
    assert_eq!(g.recorded_bits(), 1 + 2 + 3);
    g.submit(&honest(&g, Move::VerifyDual { dual: rs(&["1", "1", "1"]) })).unwrap();
    assert_eq!(g.recorded_bits(), 6 + 6 + 6);
}
