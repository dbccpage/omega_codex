use super::{
    checker, encode, genesis, hash, require, subsets, Assessment, AssessmentStatus, Bit,
    Certificate, Condition, DesignCase, Episode, EpisodeHeader, Event, EventKind, Field, Journal,
    Memory, Method, Packet, Presentation, Query, Registry, Repair, Result, Round, RoundInput,
    SourceState, Stage, StageScore, TargetOutcome, TruthLabel, World, QUERIES, ROUNDS,
};
use crate::finite_decisions::{
    check, query_sufficient, replay, Cost, Decision, Execution, Fixture, Observation, Policy,
    Target,
};
use crate::process_clock::cpu_ns;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    time::Instant,
};

const ASK: [Query; 10] = [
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

fn value(query: Query, world: World) -> Bit {
    let mask = match query {
        Query::X => 4,
        Query::Xy => 6,
        Query::Xyz => 7,
        Query::Xz => 5,
        Query::Y => 2,
        Query::Yz => 3,
        Query::Z => 1,
    };
    if (world.0 & mask).count_ones().is_multiple_of(2) {
        Bit::ZERO
    } else {
        Bit::ONE
    }
}

pub fn registry(condition: Condition, round: u8) -> Registry {
    let source = |field, active| SourceState {
        field,
        active,
        linked: true,
    };
    let misreport = condition == Condition::TrustedMisreport;
    let mut registry = Registry {
        a1: source(Field::X, !misreport || round < 5),
        b1: source(
            Field::Y,
            round >= 1 && (condition != Condition::Withdrawal || round < 5),
        ),
        c1: source(Field::Z, round >= 2),
        a2: source(Field::X, misreport && (5..7).contains(&round)),
        b2: source(Field::Y, round >= 7),
        a3: source(Field::X, misreport && round >= 7),
        unregistered_report: None,
    };
    registry.a1.linked = condition != Condition::CorrespondenceLoss || !(5..7).contains(&round);
    registry
}

fn channels(registry: &Registry) -> BTreeMap<Field, &'static str> {
    registry
        .sources()
        .into_iter()
        .filter_map(|(name, source)| {
            (source.active && source.linked).then_some((source.field, name))
        })
        .collect()
}

pub fn admitted(packet: &Packet, registry: &Registry, scope: &str, round: u8) -> bool {
    packet.scope == scope
        && packet.units == "bit"
        && packet.adapter == "bit-view/1"
        && packet.round <= round
        && !packet.id.is_empty()
        && registry
            .source(&packet.source)
            .is_some_and(|source| source.active && source.linked && source.field == packet.field)
        && packet
            .expected_hash()
            .is_ok_and(|hash| hash == packet.sha256)
}

pub fn assess(memory: &[Memory], registry: &Registry, scope: &str, round: u8) -> Assessment {
    let presentations: Vec<_> = memory
        .iter()
        .filter_map(|item| match item {
            Memory::Raw { packet } if admitted(packet, registry, scope, round) => {
                Some(Presentation {
                    query: packet.field.query(),
                    value: packet.value,
                    dependencies: vec![packet.source.clone()],
                })
            }
            Memory::Answer {
                query,
                value,
                scope: saved_scope,
                dependencies,
            } if saved_scope == scope
                && !dependencies.is_empty()
                && dependencies.iter().all(|name| {
                    registry
                        .source(name)
                        .is_some_and(|source| source.active && source.linked)
                }) =>
            {
                Some(Presentation {
                    query: *query,
                    value: *value,
                    dependencies: dependencies.clone(),
                })
            }
            _ => None,
        })
        .collect();
    let compatible: Vec<_> = World::ALL
        .into_iter()
        .filter(|&world| {
            presentations
                .iter()
                .all(|claim| value(claim.query, world) == claim.value)
        })
        .collect();
    let mut known = BTreeMap::new();
    let mut unknown = BTreeMap::new();
    let status = if let Some(&first) = compatible.first() {
        for query in QUERIES {
            let answers = || compatible.iter().map(|&world| (0, value(query, world)));
            if query_sufficient(answers()) {
                known.insert(query, value(query, first));
            } else {
                let witness = |bit| {
                    compatible
                        .iter()
                        .copied()
                        .find(|&world| value(query, world) == bit)
                        .expect("a nonconstant bit has both witnesses")
                };
                unknown.insert(query, [witness(Bit::ZERO), witness(Bit::ONE)]);
            }
        }
        AssessmentStatus::Consistent
    } else {
        AssessmentStatus::InconsistentEvidence
    };
    Assessment {
        presentations,
        compatible,
        known,
        unknown,
        status,
    }
}

fn fixture(
    assessment: &Assessment,
    query: Query,
    available: &BTreeMap<Field, &str>,
    scope: &str,
) -> Result<Value> {
    let actions: BTreeMap<_, _> = assessment
        .compatible
        .iter()
        .map(|&world| {
            (
                world.to_string(),
                [format!("answer-{}", value(query, world))],
            )
        })
        .collect();
    let tests: BTreeMap<_, _> = available
        .keys()
        .map(|&field| {
            let outcomes: BTreeMap<_, _> = assessment
                .compatible
                .iter()
                .map(|&world| (world.to_string(), value(field.query(), world).to_string()))
                .collect();
            (field.name(), json!({"cost": 1, "outcomes": outcomes}))
        })
        .collect();
    Ok(json!({
        "models": assessment.compatible, "actions": actions, "tests": tests,
        "assumptions": [
            "fixed synthetic three-bit world", "admitted source relations are truthful",
            "current source correspondence and cached derivations admitted"
        ],
        "context": {"scope": scope, "query": query, "presentation_sha256": hash(&assessment.presentations)?}
    }))
}

pub struct Oracle {
    world: World,
    condition: Condition,
    scope: String,
    round: u8,
    budget: u8,
    spent: u8,
    reads: Vec<Packet>,
}

impl Oracle {
    pub fn new(
        world: World,
        condition: Condition,
        scope: &str,
        round: u8,
        budget: u8,
    ) -> Result<Self> {
        require(
            round < ROUNDS && budget <= 2 && !scope.is_empty(),
            "oracle domain or budget",
        )?;
        Ok(Self {
            world,
            condition,
            scope: scope.to_owned(),
            round,
            budget,
            spent: 0,
            reads: Vec::new(),
        })
    }

    pub fn spent(&self) -> u8 {
        self.spent
    }

    pub fn read(&mut self, field: Field) -> Result<Packet> {
        let channels = channels(&registry(self.condition, self.round));
        let source = channels
            .get(&field)
            .copied()
            .ok_or("no admitted correspondence or source")?;
        require(self.spent < self.budget, "unpaid observation refused")?;
        self.spent += 1;
        let reported = value(field.query(), self.world);
        let bit = if source == "A2" {
            reported.opposite()
        } else {
            reported
        };
        let packet = Packet::new(
            &self.scope,
            source,
            field,
            bit,
            self.round,
            self.reads.len(),
        )?;
        self.reads.push(packet.clone());
        Ok(packet)
    }
}

fn retain_answer(
    previous: &[Memory],
    assessment: &Assessment,
    query: Query,
    scope: &str,
) -> Result<Vec<Memory>> {
    let Some(&answer) = assessment.known.get(&query) else {
        return Ok(previous.to_vec());
    };
    for basis in subsets(assessment.presentations.len()) {
        let mut possible = World::ALL
            .into_iter()
            .filter(|&world| {
                basis.iter().all(|&index| {
                    let premise = &assessment.presentations[index];
                    value(premise.query, world) == premise.value
                })
            })
            .map(|world| value(query, world));
        if possible
            .next()
            .is_some_and(|first| possible.all(|candidate| first == candidate))
        {
            let dependencies = basis
                .into_iter()
                .flat_map(|index| assessment.presentations[index].dependencies.iter().cloned())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            return Ok(vec![Memory::Answer {
                query,
                value: answer,
                scope: scope.to_owned(),
                dependencies,
            }]);
        }
    }
    Err("determined query lacks a finite basis".into())
}

fn record(
    journal: &mut Option<Journal>,
    events: &mut Vec<Event>,
    kind: EventKind,
    data: Value,
) -> Result<()> {
    if let Some(journal) = journal {
        events.push(journal.append(kind, data)?);
    }
    Ok(())
}

fn add(
    packet: &Packet,
    input: &RoundInput<'_>,
    memory: &mut Vec<Memory>,
    journal: &mut Option<Journal>,
    events: &mut Vec<Event>,
) -> Result<()> {
    require(
        admitted(packet, &input.registry, input.scope, input.round),
        "paid packet failed admission",
    )?;
    if input.method != Method::AnswerOnly {
        memory.retain(
            |item| !matches!(item, Memory::Raw { packet: old } if old.field == packet.field),
        );
    }
    memory.push(Memory::Raw {
        packet: packet.clone(),
    });
    require(memory.len() <= 3, "working presentation cap")?;
    record(
        journal,
        events,
        EventKind::Testimony,
        json!({"operation":"paid_observation", "packet":packet}),
    )
}

/// A policy round sees the registry, retained memory and the paid oracle interface.
pub fn round_step(
    input: RoundInput<'_>,
    oracle: &mut Oracle,
    journal: Option<&mut Journal>,
) -> Result<Round> {
    require(
        input.round < ROUNDS
            && input.budget <= 2
            && input.memory.len() <= 3
            && oracle.budget == input.budget
            && oracle.round == input.round
            && oracle.scope == input.scope
            && oracle.spent == 0
            && (input.method == Method::Ledger) == journal.is_some(),
        "round method or budget does not match oracle",
    )?;
    let start = Instant::now();
    let cpu_start = cpu_ns()?;
    let mut pending = journal.as_deref().map(|journal| Journal {
        head: journal.head.clone(),
        next: journal.next,
    });
    let previous_head = pending.as_ref().map(|journal| journal.head.clone());
    let mut memory = input.memory.to_vec();
    let mut events = Vec::new();
    record(
        &mut pending,
        &mut events,
        EventKind::Testimony,
        json!({"operation":"admission_state", "round":input.round, "registry":input.registry}),
    )?;
    let assessment = |memory: &[Memory]| assess(memory, &input.registry, input.scope, input.round);
    let after_event = assessment(&memory);
    let query = ASK[usize::from(input.round)];
    let mut rejected_reports = Vec::new();
    if let Some(packet) = input
        .registry
        .unregistered_report
        .as_ref()
        .filter(|packet| {
            input.round == 5 && !admitted(packet, &input.registry, input.scope, input.round)
        })
    {
        rejected_reports.push(packet.clone());
        record(
            &mut pending,
            &mut events,
            EventKind::Testimony,
            json!({"operation":"rejected_report", "packet":packet}),
        )?;
    }
    let available = channels(&input.registry);
    let offer = match input.round {
        0 | 5 => Some(Field::X),
        1 | 7 => Some(Field::Y),
        2 => Some(Field::Z),
        _ => None,
    };
    let mut offered_reads = 0;
    if let Some(field) = offer.filter(|field| {
        available.contains_key(field)
            && !after_event.known.contains_key(&field.query())
            && oracle.spent < input.budget
    }) {
        let packet = oracle.read(field)?;
        add(&packet, &input, &mut memory, &mut pending, &mut events)?;
        offered_reads = 1;
    }
    let before_repair = assessment(&memory);
    let mut repair = None;
    let mut repair_journal = Vec::new();
    if !before_repair.known.contains_key(&query) && !before_repair.compatible.is_empty() {
        let wire = fixture(&before_repair, query, &available, input.scope)?;
        let fixture = Fixture::from_value(&wire)?;
        let remaining = input.budget - oracle.spent;
        let budget = Cost::from(u64::from(remaining));
        let receipt = fixture.solve(budget.clone(), Target::Action)?;
        check(&fixture, &receipt, &budget, Target::Action)?;
        if let Decision::Certified { tree, .. } = &receipt.decision {
            let mut node = tree;
            while let Policy::Test { test, children } = node {
                let packet = oracle.read(test.parse()?)?;
                add(&packet, &input, &mut memory, &mut pending, &mut events)?;
                let outcome = packet.value.to_string();
                node = children
                    .get(&outcome)
                    .ok_or("observed outcome outside certified repair")?;
                repair_journal.push(Observation {
                    test: packet.field.name().to_owned(),
                    outcome,
                    context: wire["context"].clone(),
                    source: "synthetic-oracle-v1".to_owned(),
                });
            }
            let executed = replay(
                &fixture,
                &receipt,
                &repair_journal,
                &[],
                &budget,
                Target::Action,
            )?;
            require(
                matches!(executed, Execution::NoActionMandate { .. }),
                "repair did not terminate",
            )?;
        }
        repair = Some(Repair {
            fixture: wire,
            receipt: serde_json::to_value(receipt)?,
            budget: remaining,
        });
    }
    let after_acquisition = assessment(&memory);
    let certificate = if after_acquisition.known.contains_key(&query) {
        let wire = fixture(&after_acquisition, query, &BTreeMap::new(), input.scope)?;
        let fixture = Fixture::from_value(&wire)?;
        let budget = Cost::default();
        let receipt = fixture.solve(budget.clone(), Target::Action)?;
        check(&fixture, &receipt, &budget, Target::Action)?;
        Some(Certificate {
            fixture: wire,
            receipt: serde_json::to_value(receipt)?,
        })
    } else {
        None
    };
    let retained = if input.method == Method::AnswerOnly {
        retain_answer(input.memory, &after_acquisition, query, input.scope)?
    } else {
        memory
    };
    let after_retention = assessment(&retained);
    record(
        &mut pending,
        &mut events,
        EventKind::Interpretation,
        json!({
            "operation":"round_answer", "round":input.round, "query":query,
            "answer":after_acquisition.known.get(&query), "certificate":certificate,
        }),
    )?;
    let journal_head = events.last().map(|event| event.sha256.clone());
    let journal_delta_bytes = events.iter().try_fold(0, |size, event| -> Result<usize> {
        Ok(size + encode(event)?.len() + 1)
    })?;
    let retained_state_bytes = encode(&retained)?.len();
    let policy_wall_ns = start.elapsed().as_nanos().try_into()?;
    let policy_cpu_ns = cpu_ns()?
        .checked_sub(cpu_start)
        .ok_or("process CPU clock moved backwards")?;
    if let (Some(journal), Some(pending)) = (journal, pending) {
        *journal = pending;
    }
    Ok(Round {
        round: input.round,
        query,
        method: input.method,
        budget: input.budget,
        scope: input.scope.to_owned(),
        registry: input.registry,
        memory_before: input.memory.to_vec(),
        memory_after: retained,
        after_event,
        before_repair,
        after_acquisition,
        after_retention,
        certificate,
        repair,
        repair_journal,
        reads: oracle.reads.clone(),
        rejected_reports,
        observation_units: oracle.spent,
        offered_reads,
        repair_reads: oracle.spent - offered_reads,
        retained_state_bytes,
        journal_events: events,
        journal_delta_bytes,
        journal_head,
        journal_previous_head: previous_head,
        policy_wall_ns,
        policy_cpu_ns,
        independent_check_wall_ns: None,
        episode: None,
        condition: None,
    })
}

pub fn score(row: &Round, world: World, previous: &[Query]) -> TruthLabel {
    let stages: BTreeMap<_, _> = row
        .assessments()
        .into_iter()
        .map(|(stage, assessment)| {
            let mut correct = Vec::new();
            let mut wrong = Vec::new();
            for query in QUERIES {
                if let Some(&answer) = assessment.known.get(&query) {
                    if answer == value(query, world) {
                        correct.push(query);
                    } else {
                        wrong.push(query);
                    }
                }
            }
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
    let retained: BTreeSet<_> = stages[&Stage::AfterRetention]
        .correct
        .iter()
        .copied()
        .collect();
    let acquired: BTreeSet<_> = stages[&Stage::AfterAcquisition]
        .correct
        .iter()
        .copied()
        .collect();
    let previous: BTreeSet<_> = previous.iter().copied().collect();
    let target_outcome = match row.after_acquisition.known.get(&row.query) {
        None => TargetOutcome::Unresolved,
        Some(&answer) if answer == value(row.query, world) => TargetOutcome::Correct,
        Some(_) => TargetOutcome::Wrong,
    };
    TruthLabel {
        stages,
        new_correct: retained.difference(&previous).copied().collect(),
        lost_correct: previous.difference(&retained).copied().collect(),
        compaction_lost_correct: acquired.difference(&retained).copied().collect(),
        target_outcome,
        episode: row.episode,
        round: row.episode.map(|_| row.round),
        world: row.episode.map(|_| world),
    }
}

pub fn episode(
    scope: &str,
    world: World,
    condition: Condition,
    budget: u8,
    method: Method,
) -> Result<Episode> {
    let mut memory = Vec::new();
    let mut rows = Vec::new();
    let mut labels = Vec::new();
    let mut previous = Vec::new();
    let ledger_genesis = (method == Method::Ledger).then(|| genesis(scope));
    let mut journal = ledger_genesis.as_ref().map(Journal::new).transpose()?;
    for round in 0..ROUNDS {
        let mut registry = registry(condition, round);
        if condition == Condition::UntrustedReport && round == 5 {
            registry.unregistered_report = Some(Packet::new(
                scope,
                "unregistered",
                Field::X,
                value(Query::X, world).opposite(),
                round,
                0,
            )?);
        }
        let mut oracle = Oracle::new(world, condition, scope, round, budget)?;
        let mut row = round_step(
            RoundInput {
                memory: &memory,
                registry,
                scope,
                round,
                method,
                budget,
            },
            &mut oracle,
            journal.as_mut(),
        )?;
        let started = Instant::now();
        checker::check_round(&row)
            .map_err(|error| format!("independent round {round} check failed: {error}"))?;
        row.independent_check_wall_ns = Some(started.elapsed().as_nanos().try_into()?);
        let truth = score(&row, world, &previous);
        checker::check_truth(&row, &truth, world, &previous)?;
        previous = truth.stages[&Stage::AfterRetention].correct.clone();
        memory = row.memory_after.clone();
        rows.push(row);
        labels.push(truth);
    }
    if let Some(initial) = &ledger_genesis {
        let mut audit = Journal::new(initial)?;
        for event in rows.iter().flat_map(|row| &row.journal_events) {
            require(
                audit.append(event.kind, event.data.clone())? == *event,
                "ledger custody changed on replay",
            )?;
        }
    }
    Ok(Episode {
        rows,
        labels,
        ledger_genesis,
    })
}

pub fn record_episode(case: &DesignCase) -> Result<(EpisodeHeader, Vec<Round>, Vec<TruthLabel>)> {
    let Episode {
        mut rows,
        mut labels,
        ledger_genesis,
    } = episode(
        &case.scope,
        case.world,
        case.condition,
        case.budget,
        case.method,
    )?;
    let header = EpisodeHeader {
        episode: case.episode,
        scope: case.scope.clone(),
        condition: case.condition,
        budget: case.budget,
        method: case.method,
        ledger_genesis,
    };
    for (row, label) in rows.iter_mut().zip(&mut labels) {
        row.episode = Some(case.episode);
        row.condition = Some(case.condition);
        label.episode = Some(case.episode);
        label.round = Some(row.round);
        label.world = Some(case.world);
    }
    Ok((header, rows, labels))
}
