//! Reconstruct evidence, costs, retention, and custody without consulting the policy.

use super::{
    encode, genesis, hash, require, subsets, Assessment, AssessmentStatus, Bit, Condition,
    EpisodeHeader, EventKind, Field, Memory, Method, Packet, Presentation, Query, Registry, Result,
    Round, SourceState, Stage, StageScore, TargetOutcome, TruthLabel, World, CONDITIONS, METHODS,
    QUERIES, ROUNDS,
};
use crate::finite_decisions::{
    check, replay, Cost, Decision, Execution, Fixture, Observation, Policy, Receipt, Target,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

const ASKED: [Query; 10] = [
    Query::X,
    Query::Xy,
    Query::Z,
    Query::X,
    Query::Yz,
    Query::Xy,
    Query::Xyz,
    Query::Y,
    Query::Xyz,
    Query::X,
];

fn parity(query: Query, world: World) -> Bit {
    let answer = b"xyz"
        .iter()
        .enumerate()
        .filter(|(_, field)| query.name().as_bytes().contains(field))
        .fold(0, |bit, (index, _)| bit ^ (world.0 >> (2 - index) & 1));
    if answer == 1 {
        Bit::ONE
    } else {
        Bit::ZERO
    }
}

fn packet_usable(packet: &Packet, registry: &Registry, scope: &str, round: u8) -> Result<bool> {
    let Some(source) = registry.source(&packet.source) else {
        return Ok(false);
    };
    Ok(source.active
        && source.linked
        && source.field == packet.field
        && packet.scope == scope
        && packet.units == "bit"
        && packet.adapter == "bit-view/1"
        && packet.round <= round
        && !packet.id.is_empty()
        && packet.expected_hash()? == packet.sha256)
}

fn usable(
    memory: &[Memory],
    registry: &Registry,
    scope: &str,
    round: u8,
) -> Result<Vec<Presentation>> {
    let mut presentations = Vec::new();
    for item in memory {
        match item {
            Memory::Raw { packet } => {
                if packet_usable(packet, registry, scope, round)? {
                    presentations.push(Presentation {
                        query: packet.field.query(),
                        value: packet.value,
                        dependencies: vec![packet.source.clone()],
                    });
                }
            }
            Memory::Answer {
                query,
                value,
                scope: saved_scope,
                dependencies,
            } => {
                require(
                    saved_scope == scope
                        && !dependencies.is_empty()
                        && dependencies.windows(2).all(|pair| pair[0] < pair[1]),
                    "invalid cached answer envelope",
                )?;
                if dependencies.iter().all(|id| {
                    registry
                        .source(id)
                        .is_some_and(|source| source.active && source.linked)
                }) {
                    presentations.push(Presentation {
                        query: *query,
                        value: *value,
                        dependencies: dependencies.clone(),
                    });
                }
            }
        }
    }
    Ok(presentations)
}

fn verify_assessment(
    actual: &Assessment,
    memory: &[Memory],
    registry: &Registry,
    scope: &str,
    round: u8,
) -> Result<()> {
    let presentations = usable(memory, registry, scope, round)?;
    let compatible: Vec<_> = World::ALL
        .into_iter()
        .filter(|&world| {
            presentations
                .iter()
                .all(|premise| parity(premise.query, world) == premise.value)
        })
        .collect();
    let mut known = BTreeMap::new();
    let mut unknown = BTreeMap::new();
    for query in QUERIES {
        let first = |answer| {
            compatible
                .iter()
                .copied()
                .find(|&world| parity(query, world) == answer)
        };
        match (first(Bit::ZERO), first(Bit::ONE)) {
            (Some(zero), Some(one)) => {
                unknown.insert(query, [zero, one]);
            }
            (Some(_), None) => {
                known.insert(query, Bit::ZERO);
            }
            (None, Some(_)) => {
                known.insert(query, Bit::ONE);
            }
            (None, None) => {}
        }
    }
    let status = if compatible.is_empty() {
        AssessmentStatus::InconsistentEvidence
    } else {
        AssessmentStatus::Consistent
    };
    require(
        *actual
            == Assessment {
                presentations,
                compatible,
                known,
                unknown,
                status,
            },
        "assessment or counterexample does not match admitted evidence",
    )
}

fn newest_channels(registry: &Registry) -> BTreeMap<Field, &'static str> {
    let latest = |sources: &[(&'static str, &SourceState)]| {
        sources
            .iter()
            .find_map(|&(id, state)| (state.active && state.linked).then_some((state.field, id)))
    };
    [
        latest(&[
            ("A3", &registry.a3),
            ("A2", &registry.a2),
            ("A1", &registry.a1),
        ]),
        latest(&[("B2", &registry.b2), ("B1", &registry.b1)]),
        latest(&[("C1", &registry.c1)]),
    ]
    .into_iter()
    .flatten()
    .collect()
}

fn finite_fixture(
    assessment: &Assessment,
    query: Query,
    channels: &[Field],
    scope: &str,
) -> Result<Value> {
    let action_for = |world| format!("answer-{}", parity(query, world));
    let actions: BTreeMap<_, _> = assessment
        .compatible
        .iter()
        .map(|&world| (world.to_string(), [action_for(world)]))
        .collect();
    let tests: BTreeMap<_, _> = channels
        .iter()
        .map(|&field| {
            let table: BTreeMap<_, _> = assessment
                .compatible
                .iter()
                .map(|&world| (world.to_string(), parity(field.query(), world).to_string()))
                .collect();
            (field.name(), json!({"cost": 1, "outcomes": table}))
        })
        .collect();
    Ok(json!({
        "models": assessment.compatible, "actions": actions, "tests": tests,
        "assumptions": ["fixed synthetic three-bit world", "admitted source relations are truthful",
                        "current source correspondence and cached derivations admitted"],
        "context": {"scope": scope, "query": query, "presentation_sha256": hash(&assessment.presentations)?},
    }))
}

fn valid_depth(tree: &Policy, depth: u8) -> bool {
    depth <= 3
        && match tree {
            Policy::Leaf { .. } => true,
            Policy::Test { children, .. } => {
                children.values().all(|child| valid_depth(child, depth + 1))
            }
        }
}

fn checked_plan(fixture: &Fixture, wire: &Value, budget: &Cost) -> Result<Receipt> {
    let fields = wire.as_object().ok_or("received plan is not an object")?;
    let base = [
        "version",
        "fixture_sha256",
        "assumptions",
        "target",
        "budget",
        "replay",
        "status",
    ];
    let additional: &[&str] = if wire["status"] == "impossible" {
        &["certificate"]
    } else {
        &["tree", "worst_cost"]
    };
    require(
        fields.len() == base.len() + additional.len()
            && base
                .iter()
                .chain(additional)
                .all(|&key| fields.contains_key(key)),
        "plan envelope differs",
    )?;
    let receipt: Receipt = serde_json::from_value(wire.clone())?;
    match &receipt.decision {
        Decision::Certified { tree, .. } | Decision::UnresolvedBudget { tree, .. } => {
            require(valid_depth(tree, 0), "bit-profile tree depth")?;
        }
        Decision::Impossible { .. } => {}
    }
    check(fixture, &receipt, budget, Target::Action)?;
    Ok(receipt)
}

fn add_paid(
    row: &Round,
    memory: &mut Vec<Memory>,
    available: &BTreeMap<Field, &str>,
    packet: &Packet,
) -> Result<()> {
    require(
        available.get(&packet.field).copied() == Some(packet.source.as_str())
            && packet_usable(packet, &row.registry, &row.scope, row.round)?,
        "paid observation not usable",
    )?;
    if row.method != Method::AnswerOnly {
        memory.retain(|item| match item {
            Memory::Raw { packet: prior } => prior.field != packet.field,
            Memory::Answer { .. } => false,
        });
    }
    memory.push(Memory::Raw {
        packet: packet.clone(),
    });
    require(memory.len() <= 3, "working presentation cap")
}

fn check_repair(
    row: &Round,
    before: &Assessment,
    available: &BTreeMap<Field, &str>,
    reads: &[Packet],
) -> Result<()> {
    let needs_repair = !before.known.contains_key(&row.query) && !before.compatible.is_empty();
    require(
        row.repair.is_some() == needs_repair,
        "missing or spurious repair",
    )?;
    let Some(repair) = &row.repair else {
        return require(
            reads.is_empty() && row.repair_journal.is_empty(),
            "reads without repair",
        );
    };
    let fields: Vec<_> = available.keys().copied().collect();
    let wire = finite_fixture(before, row.query, &fields, &row.scope)?;
    require(
        repair.fixture == wire && repair.budget == row.budget - row.offered_reads,
        "repair premise or budget differs",
    )?;
    let fixture = Fixture::from_value(&wire)?;
    let budget = Cost::from(u64::from(repair.budget));
    let receipt = checked_plan(&fixture, &repair.receipt, &budget)?;
    if !matches!(receipt.decision, Decision::Certified { .. }) {
        return require(
            reads.is_empty() && row.repair_journal.is_empty(),
            "unlicensed repair reads",
        );
    }
    let expected: Vec<_> = reads
        .iter()
        .map(|packet| Observation {
            test: packet.field.name().to_owned(),
            outcome: packet.value.to_string(),
            context: wire["context"].clone(),
            source: "synthetic-oracle-v1".to_owned(),
        })
        .collect();
    require(
        row.repair_journal == expected,
        "repair journal differs from paid reads",
    )?;
    let result = replay(&fixture, &receipt, &expected, &[], &budget, Target::Action)?;
    require(
        matches!(result, Execution::NoActionMandate { spent, .. } if spent == Cost::from(u64::from(row.repair_reads))),
        "certified repair did not terminate or account for cost",
    )
}

fn independently_retained(row: &Round, working: Vec<Memory>) -> Result<Vec<Memory>> {
    if row.method != Method::AnswerOnly {
        return Ok(working);
    }
    let Some(&answer) = row.after_acquisition.known.get(&row.query) else {
        return Ok(row.memory_before.clone());
    };
    let presentations = usable(&working, &row.registry, &row.scope, row.round)?;
    for basis in subsets(presentations.len()) {
        let witnesses: BTreeSet<_> = World::ALL
            .into_iter()
            .filter(|&world| {
                basis.iter().all(|&index| {
                    let item = &presentations[index];
                    parity(item.query, world) == item.value
                })
            })
            .map(|world| parity(row.query, world))
            .collect();
        if witnesses == BTreeSet::from([answer]) {
            let dependencies = basis
                .iter()
                .flat_map(|&index| presentations[index].dependencies.iter())
                .cloned()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            return Ok(vec![Memory::Answer {
                query: row.query,
                value: answer,
                scope: row.scope.clone(),
                dependencies,
            }]);
        }
    }
    Err("no valid compact answer".into())
}

fn check_journal(row: &Round, rejected: &[Packet]) -> Result<()> {
    let bytes = row
        .journal_events
        .iter()
        .try_fold(0, |total, event| -> Result<usize> {
            Ok(total + encode(event)?.len() + 1)
        })?;
    require(
        row.journal_delta_bytes == bytes,
        "journal byte count differs",
    )?;
    if row.method != Method::Ledger {
        return require(
            row.journal_events.is_empty()
                && row.journal_head.is_none()
                && row.journal_previous_head.is_none(),
            "journal supplied outside ledger treatment",
        );
    }
    let mut expected = vec![(
        EventKind::Testimony,
        json!({
            "operation": "admission_state", "round": row.round, "registry": row.registry,
        }),
    )];
    expected.extend(rejected.iter().map(|packet| {
        (
            EventKind::Testimony,
            json!({"operation": "rejected_report", "packet":packet}),
        )
    }));
    expected.extend(row.reads.iter().map(|packet| {
        (
            EventKind::Testimony,
            json!({"operation": "paid_observation", "packet":packet}),
        )
    }));
    expected.push((
        EventKind::Interpretation,
        json!({
            "operation": "round_answer", "round": row.round, "query": row.query,
            "answer": row.after_acquisition.known.get(&row.query), "certificate": row.certificate,
        }),
    ));
    require(
        row.journal_events.len() == expected.len(),
        "journal event inventory differs",
    )?;
    let mut previous = row
        .journal_previous_head
        .as_deref()
        .ok_or("missing prior journal head")?;
    for (event, (kind, data)) in row.journal_events.iter().zip(expected) {
        require(
            event.kind == kind
                && event.data == data
                && event.previous == previous
                && event.expected_hash()? == event.sha256,
            "journal event meaning or hash differs",
        )?;
        previous = &event.sha256;
    }
    require(
        row.journal_head.as_deref() == Some(previous),
        "journal head differs",
    )
}

/// Check a round using only the claimed row and public fixture.
pub fn check_round(row: &Round) -> Result<()> {
    let round = row.round;
    let registry = &row.registry;
    require(
        row.episode.is_some() == row.condition.is_some()
            && round < ROUNDS
            && row.budget <= 2
            && !row.scope.is_empty(),
        "invalid round envelope",
    )?;
    require(
        registry.a1.field == Field::X
            && registry.a2.field == Field::X
            && registry.a3.field == Field::X
            && registry.b1.field == Field::Y
            && registry.b2.field == Field::Y
            && registry.c1.field == Field::Z,
        "registry source fields differ",
    )?;
    let mut memory = row.memory_before.clone();
    match row.method {
        Method::AnswerOnly => require(
            memory.len() <= 1
                && memory
                    .iter()
                    .all(|item| matches!(item, Memory::Answer { .. })),
            "answer-only retention envelope",
        )?,
        Method::Checklist | Method::Ledger => {
            let raw_fields: BTreeSet<_> = memory
                .iter()
                .filter_map(|item| match item {
                    Memory::Raw { packet } => Some(packet.field),
                    Memory::Answer { .. } => None,
                })
                .collect();
            require(
                memory.len() <= 3 && raw_fields.len() == memory.len(),
                "raw retention envelope",
            )?;
        }
    }

    verify_assessment(&row.after_event, &memory, registry, &row.scope, round)?;
    let available = newest_channels(registry);
    let offered = match round {
        0 | 5 => Some(Field::X),
        1 | 7 => Some(Field::Y),
        2 => Some(Field::Z),
        _ => None,
    };
    let should_read_offer = offered.is_some_and(|field| {
        available.contains_key(&field)
            && !row.after_event.known.contains_key(&field.query())
            && row.budget > 0
    });
    require(
        row.offered_reads == u8::from(should_read_offer)
            && row.observation_units <= row.budget
            && usize::from(row.observation_units) == row.reads.len()
            && usize::from(row.offered_reads) + usize::from(row.repair_reads) == row.reads.len(),
        "observation counters differ",
    )?;
    for (ordinal, packet) in row.reads.iter().enumerate() {
        require(
            packet.round == round && packet.id == format!("{}-{round}-{ordinal}", packet.source),
            "read packet identity differs",
        )?;
    }
    let (offer_reads, repair_reads) = row.reads.split_at(usize::from(row.offered_reads));
    for packet in offer_reads {
        require(
            Some(packet.field) == offered,
            "read from a different offered channel",
        )?;
        add_paid(row, &mut memory, &available, packet)?;
    }
    verify_assessment(&row.before_repair, &memory, registry, &row.scope, round)?;
    check_repair(row, &row.before_repair, &available, repair_reads)?;
    for packet in repair_reads {
        add_paid(row, &mut memory, &available, packet)?;
    }
    verify_assessment(&row.after_acquisition, &memory, registry, &row.scope, round)?;
    require(
        row.query == ASKED[usize::from(round)],
        "round has a different scheduled query",
    )?;
    let determined = row.after_acquisition.known.contains_key(&row.query);
    require(
        row.certificate.is_some() == determined,
        "missing or spurious certificate",
    )?;
    if let Some(certificate) = &row.certificate {
        let expected = finite_fixture(&row.after_acquisition, row.query, &[], &row.scope)?;
        require(
            certificate.fixture == expected,
            "answer certificate uses different evidence",
        )?;
        let fixture = Fixture::from_value(&expected)?;
        let plan = checked_plan(&fixture, &certificate.receipt, &Cost::default())?;
        require(
            matches!(plan.decision, Decision::Certified { .. }),
            "answer certificate is not certified",
        )?;
    }
    let retained = independently_retained(row, memory)?;
    require(
        row.memory_after == retained && row.retained_state_bytes == encode(&retained)?.len(),
        "retained memory or byte count differs",
    )?;
    verify_assessment(&row.after_retention, &retained, registry, &row.scope, round)?;

    let mut rejected = Vec::new();
    if let Some(report) = registry.unregistered_report.as_ref().filter(|_| round == 5) {
        require(
            !packet_usable(report, registry, &row.scope, round)?,
            "unregistered offer admitted",
        )?;
        rejected.push(report.clone());
    }
    require(
        row.rejected_reports == rejected,
        "rejected report account differs",
    )?;
    check_journal(row, &rejected)
}

/// Verify truth labels after the policy has run.
pub fn check_truth(
    row: &Round,
    label: &TruthLabel,
    world: World,
    previous: &[Query],
) -> Result<()> {
    let stages: BTreeMap<_, _> = row
        .assessments()
        .into_iter()
        .map(|(stage, assessment)| {
            let correct: Vec<_> = QUERIES
                .into_iter()
                .filter(|&query| assessment.known.get(&query) == Some(&parity(query, world)))
                .collect();
            let wrong: Vec<_> = QUERIES
                .into_iter()
                .filter(|query| assessment.known.contains_key(query) && !correct.contains(query))
                .collect();
            (
                stage,
                StageScore {
                    correct,
                    wrong,
                    truth_in_family: assessment.compatible.contains(&world),
                },
            )
        })
        .collect();
    let kept: BTreeSet<_> = stages[&Stage::AfterRetention]
        .correct
        .iter()
        .copied()
        .collect();
    let acquired: BTreeSet<_> = stages[&Stage::AfterAcquisition]
        .correct
        .iter()
        .copied()
        .collect();
    let earlier: BTreeSet<_> = previous.iter().copied().collect();
    let observed = row.after_acquisition.known.get(&row.query);
    let outcome = if observed == Some(&parity(row.query, world)) {
        TargetOutcome::Correct
    } else if observed.is_some() {
        TargetOutcome::Wrong
    } else {
        TargetOutcome::Unresolved
    };
    let expected = TruthLabel {
        stages,
        new_correct: kept.difference(&earlier).copied().collect(),
        lost_correct: earlier.difference(&kept).copied().collect(),
        compaction_lost_correct: acquired.difference(&kept).copied().collect(),
        target_outcome: outcome,
        episode: row.episode,
        round: row.episode.map(|_| row.round),
        world: row.episode.map(|_| world),
    };
    require(*label == expected, "independent truth adjudication differs")
}

/// Check full-factorial coverage without consulting the producer's iterator.
pub fn check_coverage(headers: &[EpisodeHeader], worlds: &[World]) -> Result<()> {
    let mut expected = BTreeSet::new();
    for world in World::ALL {
        for condition in CONDITIONS {
            for budget in 0..=2 {
                expected.extend(
                    METHODS
                        .into_iter()
                        .map(|method| (world, condition, budget, method)),
                );
            }
        }
    }
    require(
        headers.len() == expected.len() && worlds.len() == headers.len(),
        "missing or extra episodes",
    )?;
    let mut cases = BTreeSet::new();
    let mut scopes = BTreeMap::new();
    for (index, (header, &world)) in headers.iter().zip(worlds).enumerate() {
        require(header.episode == index, "episode sequence differs")?;
        cases.insert((world, header.condition, header.budget, header.method));
        let scope = scopes
            .entry((world, header.condition, header.budget))
            .or_insert(&header.scope);
        require(*scope == &header.scope, "treatments lack a common scope")?;
    }
    require(
        cases == expected && scopes.values().collect::<BTreeSet<_>>().len() == scopes.len(),
        "duplicate or missing treatment or scope",
    )
}

fn declared_registry(header: &EpisodeHeader, round: u8, world: World) -> Result<Registry> {
    let condition = header.condition;
    let intervention = condition == Condition::TrustedMisreport && round >= 5;
    let source = |field, active, linked| SourceState {
        field,
        active,
        linked,
    };
    let a1 = source(
        Field::X,
        !intervention,
        !(condition == Condition::CorrespondenceLoss && (round == 5 || round == 6)),
    );
    let b1 = source(
        Field::Y,
        round != 0 && !(condition == Condition::Withdrawal && round >= 5),
        true,
    );
    let c1 = source(Field::Z, round >= 2, true);
    let a2 = source(Field::X, intervention && round < 7, true);
    let b2 = source(Field::Y, round >= 7, true);
    let a3 = source(Field::X, intervention && round >= 7, true);
    let unregistered_report = if condition == Condition::UntrustedReport && round == 5 {
        Some(Packet::new(
            &header.scope,
            "unregistered",
            Field::X,
            parity(Query::X, world).opposite(),
            5,
            0,
        )?)
    } else {
        None
    };
    Ok(Registry {
        a1,
        b1,
        c1,
        a2,
        b2,
        a3,
        unregistered_report,
    })
}

/// Bind local checks to the entire episode, specified intervention, and truth sidecar.
pub fn check_episode(
    rows: &[Round],
    labels: &[TruthLabel],
    header: &EpisodeHeader,
    world: World,
) -> Result<()> {
    require(
        rows.len() == usize::from(ROUNDS) && labels.len() == rows.len(),
        "episode round inventory differs",
    )?;
    let expected_genesis = (header.method == Method::Ledger).then(|| genesis(&header.scope));
    require(
        header.ledger_genesis == expected_genesis,
        "ledger genesis differs",
    )?;
    let initial = header.ledger_genesis.as_ref().map(hash).transpose()?;
    let mut head = initial.as_deref();
    let mut memory: &[Memory] = &[];
    let mut previous: &[Query] = &[];
    let mut sequence = 0;
    for (round, (row, label)) in (0..ROUNDS).zip(rows.iter().zip(labels)) {
        check_round(row)?;
        require(
            row.round == round
                && row.episode == Some(header.episode)
                && row.condition == Some(header.condition)
                && row.method == header.method
                && row.scope == header.scope
                && row.budget == header.budget
                && row.memory_before == memory,
            "round does not bind to episode history",
        )?;
        require(
            row.registry == declared_registry(header, round, world)?,
            "intervention schedule differs",
        )?;
        for packet in &row.reads {
            let true_bit = parity(packet.field.query(), world);
            let expected_bit = if packet.source == "A2" {
                true_bit.opposite()
            } else {
                true_bit
            };
            require(
                packet.value == expected_bit,
                "oracle output differs from treatment",
            )?;
        }
        check_truth(row, label, world, previous)?;
        if header.method == Method::Ledger {
            require(
                row.journal_previous_head.as_deref() == head,
                "journal history differs",
            )?;
            for event in &row.journal_events {
                require(event.sequence == sequence, "journal sequence differs")?;
                sequence += 1;
            }
            head = row.journal_head.as_deref();
        }
        previous = &label.stages[&Stage::AfterRetention].correct;
        memory = &row.memory_after;
    }
    Ok(())
}
