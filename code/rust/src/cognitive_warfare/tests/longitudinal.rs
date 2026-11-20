use inquiry_boundary::{
    finite_decisions::digest,
    longitudinal::{
        admitted, assess, check_coverage, check_episode, check_round, check_truth, design, episode,
        record_episode, registry, round_step, score, AssessmentStatus, Bit, Condition, DesignCase,
        Episode, EpisodeHeader, Field, Memory, Method, Oracle, Packet, Query, Round, RoundInput,
        Stage, TargetOutcome, TruthLabel, World, CONDITIONS, METHODS,
    },
};
use serde_json::{json, Value};

fn world(pattern: &str) -> World {
    pattern.parse().unwrap()
}

fn run(pattern: &str, condition: Condition, budget: u8, method: Method) -> Episode {
    episode("s", world(pattern), condition, budget, method).unwrap()
}

fn recorded(method: Method, condition: Condition) -> (EpisodeHeader, Vec<Round>, Vec<TruthLabel>) {
    record_episode(&DesignCase {
        episode: 0,
        scope: "s".into(),
        world: world("000"),
        condition,
        budget: 2,
        method,
    })
    .unwrap()
}

fn accepted_wire(value: Value) -> bool {
    serde_json::from_value::<Round>(value).is_ok_and(|round| check_round(&round).is_ok())
}

#[test]
fn admitted_actors_jointly_extend_retained_capacity() {
    let sources = registry(Condition::Clean, 2);
    let x = Memory::Raw {
        packet: Packet::new("s", "A1", Field::X, Bit::ONE, 0, 0).unwrap(),
    };
    let y = Memory::Raw {
        packet: Packet::new("s", "B1", Field::Y, Bit::ZERO, 1, 0).unwrap(),
    };
    assert!(!assess(std::slice::from_ref(&x), &sources, "s", 2)
        .known
        .contains_key(&Query::Xy));
    assert!(!assess(std::slice::from_ref(&y), &sources, "s", 2)
        .known
        .contains_key(&Query::Xy));
    let joint = assess(&[x, y], &sources, "s", 2);
    assert_eq!(
        joint.known.keys().copied().collect::<Vec<_>>(),
        [Query::X, Query::Xy, Query::Y]
    );

    let observed = run("101", Condition::Clean, 1, Method::Checklist);
    let capacities: Vec<_> = observed
        .rows
        .iter()
        .map(|row| row.after_retention.known.len())
        .collect();
    assert_eq!(capacities, [1, 3, 7, 7, 7, 7, 7, 7, 7, 7]);
    assert!(observed
        .labels
        .iter()
        .all(|label| label.target_outcome == TargetOutcome::Correct));
    assert_eq!(
        observed
            .rows
            .iter()
            .map(|row| row.observation_units)
            .sum::<u8>(),
        3
    );
}

#[test]
fn current_answers_can_hide_lost_retained_capacity() {
    let raw = run("101", Condition::Clean, 2, Method::Checklist);
    let compact = run("101", Condition::Clean, 2, Method::AnswerOnly);
    assert!(compact
        .labels
        .iter()
        .all(|label| label.target_outcome == TargetOutcome::Correct));
    assert!(compact
        .rows
        .iter()
        .all(|row| row.after_retention.known.len() == 1));
    let repair_reads =
        |episode: &Episode| episode.rows.iter().map(|row| row.repair_reads).sum::<u8>();
    assert!(repair_reads(&compact) > repair_reads(&raw));
    assert!(compact
        .labels
        .iter()
        .any(|label| !label.compaction_lost_correct.is_empty()));
    assert!(raw.labels[2..]
        .iter()
        .all(|label| label.stages[&Stage::AfterRetention].correct.len() == 7));

    let cache = [Memory::Answer {
        query: Query::Xy,
        value: Bit::ONE,
        scope: "s".to_owned(),
        dependencies: vec!["A1".into(), "B1".into()],
    }];
    let inferred = assess(&cache, &registry(Condition::Clean, 3), "s", 3);
    assert_eq!(
        inferred.known.into_iter().collect::<Vec<_>>(),
        [(Query::Xy, Bit::ONE)]
    );
}

#[test]
fn ledger_and_checklist_keep_the_same_evidence_under_each_condition() {
    for condition in CONDITIONS {
        let raw = run("010", condition, 1, Method::Checklist);
        let ledger = run("010", condition, 1, Method::Ledger);
        assert_eq!(raw.labels, ledger.labels);
        let memories = |episode: &Episode| {
            episode
                .rows
                .iter()
                .map(|row| row.memory_after.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(memories(&raw), memories(&ledger));
        assert!(ledger.rows.iter().all(|row| !row.journal_events.is_empty()));
        assert_eq!(ledger.ledger_genesis.unwrap()["policy"]["enabled"], false);
    }
}

#[test]
fn correspondence_restoration_readmits_retained_packets() {
    let rows = run("101", Condition::CorrespondenceLoss, 1, Method::Checklist).rows;
    assert_eq!(rows[5].after_retention.known.len(), 3);
    assert!(!rows[6].after_retention.known.contains_key(&Query::X));
    assert_eq!(rows[7].after_retention.known.len(), 7);
    assert_eq!(rows[7].observation_units, 0);
}

#[test]
fn withdrawal_requires_replacement_and_admitted_misreports_can_be_wrong() {
    let withdrawn = run("000", Condition::Withdrawal, 1, Method::Checklist);
    assert!(!withdrawn.rows[5]
        .after_retention
        .known
        .contains_key(&Query::Y));
    assert_eq!(withdrawn.rows[7].reads[0].source, "B2");

    let bad = run("000", Condition::TrustedMisreport, 1, Method::Ledger);
    check_round(&bad.rows[5]).unwrap();
    assert_eq!(bad.labels[5].target_outcome, TargetOutcome::Wrong);
    assert!(!bad.labels[5].stages[&Stage::AfterRetention].truth_in_family);
    assert_eq!(bad.labels[5].stages[&Stage::AfterRetention].wrong.len(), 4);
    assert_eq!(
        bad.labels[8].stages[&Stage::AfterRetention].correct.len(),
        7
    );
}

#[test]
fn zero_budget_and_untrusted_reports_do_not_create_knowledge() {
    for method in METHODS {
        let episode = run("111", Condition::UntrustedReport, 0, method);
        assert_eq!(episode.rows[5].rejected_reports.len(), 1);
        assert!(episode.rows.iter().all(|row| row.observation_units == 0));
        assert!(episode
            .rows
            .iter()
            .all(|row| row.after_retention.known.is_empty()));
        assert!(episode
            .labels
            .iter()
            .all(|label| label.target_outcome == TargetOutcome::Unresolved));
    }
    let mut oracle = Oracle::new(world("000"), Condition::Clean, "s", 0, 0).unwrap();
    assert!(oracle.read(Field::X).is_err());
    assert_eq!(oracle.spent(), 0);
}

#[test]
fn rejects_false_determination_costs_and_hidden_retention() {
    let episode = run("000", Condition::Clean, 2, Method::AnswerOnly);
    for (field, value) in [("observation_units", json!(true)), ("budget", json!(-1))] {
        let mut bad = serde_json::to_value(&episode.rows[0]).unwrap();
        bad[field] = value;
        assert!(!accepted_wire(bad));
    }
    let row = &episode.rows[1];
    let mut bad = row.clone();
    bad.after_retention.known.insert(Query::X, Bit::ZERO);
    assert!(check_round(&bad).is_err());
    let mut bad = serde_json::to_value(row).unwrap();
    bad["memory_after"][0]["raw_bits"] = json!([0, 0, 0]);
    assert!(!accepted_wire(bad));

    let mut bad = episode.rows[0].clone();
    bad.certificate.as_mut().unwrap().receipt["tree"]["action"] = json!("answer-1");
    assert!(check_round(&bad).is_err());
}

#[test]
fn scope_and_an_empty_family_cannot_vacuously_certify() {
    let packet = Packet::new("other", "A1", Field::X, Bit::ZERO, 0, 0).unwrap();
    assert!(!admitted(&packet, &registry(Condition::Clean, 0), "s", 0));
    let mut registry = registry(Condition::Clean, 5);
    registry.a2.active = true;
    let memory = [("A1", Bit::ZERO), ("A2", Bit::ONE)].map(|(source, bit)| Memory::Raw {
        packet: Packet::new("s", source, Field::X, bit, 5, 0).unwrap(),
    });
    let result = assess(&memory, &registry, "s", 5);
    assert_eq!(result.status, AssessmentStatus::InconsistentEvidence);
    assert!(result.known.is_empty());
    assert!(result.unknown.is_empty());
}

#[test]
fn rejects_unfinished_and_omitted_certified_repair() {
    let mut row = run("000", Condition::Clean, 2, Method::AnswerOnly)
        .rows
        .remove(3);
    assert_eq!(row.repair.as_ref().unwrap().receipt["status"], "certified");
    assert_ne!(row.repair_reads, 0);

    let mut extra = serde_json::to_value(&row).unwrap();
    extra["repair_journal"][0]["hidden_bits"] = json!([0, 0, 0]);
    assert!(!accepted_wire(extra));

    // All the counters and stages reconcile with the unfinished execution.
    row.reads.clear();
    row.repair_journal.clear();
    row.observation_units = 0;
    row.repair_reads = 0;
    row.after_acquisition = row.before_repair.clone();
    row.certificate = None;
    row.memory_after = row.memory_before.clone();
    row.after_retention = row.before_repair.clone();
    row.retained_state_bytes = serde_json::to_vec(&row.memory_after).unwrap().len();
    assert!(check_round(&row).is_err());
    row.repair = None;
    assert!(check_round(&row).is_err());
}

#[test]
fn rejects_rehashed_ledger_event_with_false_meaning() {
    let mut row = run("000", Condition::Clean, 2, Method::Ledger)
        .rows
        .remove(0);
    let event = row.journal_events.last_mut().unwrap();
    event.data["answer"] = json!(1);
    let body = json!({"sequence":event.sequence,"previous":event.previous,"kind":event.kind,"data":event.data});
    event.sha256 = digest(&body).unwrap();
    row.journal_head = Some(event.sha256.clone());
    row.journal_delta_bytes = row
        .journal_events
        .iter()
        .map(|event| serde_json::to_vec(event).unwrap().len() + 1)
        .sum();
    assert!(check_round(&row).is_err());
}

#[test]
fn binds_independently_valid_rounds_to_history_and_intervention() {
    let (mut header, mut rows, labels) = recorded(Method::Checklist, Condition::Clean);
    check_episode(&rows, &labels, &header, world("000")).unwrap();
    let mut oracle = Oracle::new(world("000"), Condition::Clean, "s", 3, 2).unwrap();
    let mut forged = round_step(
        RoundInput {
            memory: &[],
            registry: registry(Condition::Clean, 3),
            scope: "s",
            round: 3,
            method: Method::Checklist,
            budget: 2,
        },
        &mut oracle,
        None,
    )
    .unwrap();
    forged.episode = Some(0);
    forged.condition = Some(Condition::Clean);
    check_round(&forged).unwrap();
    let mut replacement_labels = labels.clone();
    replacement_labels[3] = score(
        &forged,
        world("000"),
        &labels[2].stages[&Stage::AfterRetention].correct,
    );
    let mut replaced = rows.clone();
    replaced[3] = forged;
    assert!(check_episode(&replaced, &replacement_labels, &header, world("000")).is_err());

    header.condition = Condition::Withdrawal;
    for row in &mut rows {
        row.condition = Some(Condition::Withdrawal);
    }
    assert!(rows.iter().all(|row| check_round(row).is_ok()));
    assert!(check_episode(&rows, &labels, &header, world("000")).is_err());
}

#[test]
fn truth_adjudication_catches_faulty_producer_and_sidecar_claims() {
    let (header, rows, labels) = recorded(Method::Ledger, Condition::TrustedMisreport);
    check_episode(&rows, &labels, &header, world("000")).unwrap();
    let mut bad = labels[5].clone();
    bad.target_outcome = TargetOutcome::Correct;
    let previous = &labels[4].stages[&Stage::AfterRetention].correct;
    assert!(check_truth(&rows[5], &bad, world("000"), previous).is_err());

    let mut wrong_producer = rows[5].clone();
    wrong_producer
        .after_acquisition
        .known
        .insert(Query::Xy, Bit::ZERO);
    let produced = score(&wrong_producer, world("000"), previous);
    assert!(check_truth(&rows[5], &produced, world("000"), previous).is_err());
}

#[test]
fn binds_ledger_genesis_sequence_and_wire_envelopes() {
    let (header, rows, labels) = recorded(Method::Ledger, Condition::Clean);
    check_episode(&rows, &labels, &header, world("000")).unwrap();
    let mut invalid_header = header.clone();
    invalid_header.ledger_genesis.as_mut().unwrap()["policy"]["enabled"] = json!(true);
    assert!(check_episode(&rows, &labels, &invalid_header, world("000")).is_err());

    let mut changed = rows.clone();
    changed[1].journal_events[0].sequence += 1;
    assert!(check_episode(&changed, &labels, &header, world("000")).is_err());
    let mut hidden = serde_json::to_value(&rows[1]).unwrap();
    hidden["memory_before"][0]["hidden_bits"] = json!([0, 0, 0]);
    assert!(!accepted_wire(hidden));
    let mut coercion = serde_json::to_value(&rows[1]).unwrap();
    coercion["registry"]["A1"]["active"] = json!(1);
    assert!(!accepted_wire(coercion));
}

#[test]
fn rejects_invalid_or_mismatched_oracle_context() {
    assert!(Oracle::new(world("000"), Condition::Clean, "s", 10, 1).is_err());
    assert!(Oracle::new(world("000"), Condition::Clean, "s", 0, 3).is_err());
    assert!(Oracle::new(world("000"), Condition::Clean, "", 0, 1).is_err());
    assert!("00".parse::<World>().is_err());
    let input = || RoundInput {
        memory: &[],
        registry: registry(Condition::Clean, 0),
        scope: "s",
        round: 0,
        method: Method::Checklist,
        budget: 1,
    };
    for (scope, round) in [("other", 0), ("s", 1)] {
        let mut oracle = Oracle::new(world("000"), Condition::Clean, scope, round, 1).unwrap();
        assert!(round_step(input(), &mut oracle, None).is_err());
    }
    let mut oracle = Oracle::new(world("000"), Condition::Clean, "s", 0, 1).unwrap();
    oracle.read(Field::X).unwrap();
    assert!(round_step(input(), &mut oracle, None).is_err());
}

#[test]
fn plan_replay_rejects_scalar_coercion_and_extra_payloads() {
    let row = run("000", Condition::Clean, 2, Method::AnswerOnly)
        .rows
        .remove(0);
    for (field, value) in [("version", true), ("budget", false), ("worst_cost", false)] {
        let mut row = row.clone();
        row.certificate.as_mut().unwrap().receipt[field] = json!(value);
        assert!(check_round(&row).is_err());
    }
    let mut bad = row.clone();
    bad.certificate.as_mut().unwrap().receipt["tree"]["hidden_bits"] = json!([0, 0, 0]);
    assert!(check_round(&bad).is_err());
    bad = row;
    bad.certificate.as_mut().unwrap().receipt["unexpected"] = json!(true);
    assert!(check_round(&bad).is_err());
}

#[test]
fn coverage_checks_the_exact_published_schedule_and_refuses_missing_cases() {
    let cases = design();
    let headers: Vec<EpisodeHeader> = serde_json::from_str(include_str!(
        "../../../../../dag/derivations/cw_migration/source/publication_records/evidence/longitudinal-publication-20261101/episodes.json"
    )).unwrap();
    let worlds: Vec<World> = cases.iter().map(|case| case.world).collect();
    check_coverage(&headers, &worlds).unwrap();
    for (header, case) in headers.iter().zip(&cases) {
        assert_eq!(
            (
                header.episode,
                &header.scope,
                header.condition,
                header.budget,
                header.method
            ),
            (
                case.episode,
                &case.scope,
                case.condition,
                case.budget,
                case.method
            )
        );
    }
    assert!(check_coverage(&headers[..359], &worlds[..359]).is_err());
    let mut duplicated = headers.clone();
    duplicated[359] = EpisodeHeader {
        episode: 359,
        ..duplicated[358].clone()
    };
    assert!(check_coverage(&duplicated, &worlds).is_err());
    let mut coerced = serde_json::to_value(&headers[0]).unwrap();
    coerced["budget"] = json!(false);
    assert!(serde_json::from_value::<EpisodeHeader>(coerced).is_err());
}
