#[path = "support/strict_flags_v1.rs"]
mod strict_flags_v1;
#[path = "support/time_v1.rs"]
mod time_v1;
use omega_woland::authorization::AuthorizationTime;
use omega_woland::evidence::ObstructionMeasurement;
use omega_woland::residual_ledger::{execute_act6_residual_ledger, ResidualLedgerInput};
use omega_woland::stage::ddc::DdcStep;
use omega_woland::stage::emission::{
    AntibodySink, Clock, DdcSink, EmitterSuite, IntelligenceEvent, PacketSink, SgtSink, UnsSink,
    UtsSink,
};
use omega_woland::stage::genealogy::{AntibodyEntry, CemeteryHeadstone};
use omega_woland::stage::packets::Challenge;
use omega_woland::stage::ports::Refusal;
use serde_json::{json, Value};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

struct FrozenClock;
impl Clock for FrozenClock {
    fn timestamp_utc(&self) -> String {
        "2026-10-04T12:00:00.000000Z".into()
    }
}
struct History {
    calls: Rc<RefCell<Vec<Value>>>,
    failed: usize,
    count: usize,
}
impl AntibodySink for History {
    fn record_failure(&mut self, pattern: &str, rule: &str) -> Result<String, Refusal> {
        self.calls
            .borrow_mut()
            .push(json!({"sink":"history","failure_pattern":pattern,"constraint_rule":rule}));
        self.count += 1;
        if self.count == self.failed {
            let mut error = Refusal::new("FIXTURE_HISTORY_REFUSED", "history unavailable");
            error.locus = "fixture".into();
            Err(error)
        } else {
            Ok("recorded".into())
        }
    }
    fn load_antibodies(&mut self, _context: &str) -> Result<Vec<AntibodyEntry>, Refusal> {
        panic!("Act VI must not load antibodies")
    }
}
struct Sink {
    name: &'static str,
    calls: Rc<RefCell<Vec<Value>>>,
    failed: String,
}
impl Sink {
    fn result(&self) -> Result<String, Refusal> {
        if self.name == self.failed {
            let mut error = Refusal::new("FIXTURE_SINK_REFUSED", format!("{} refused", self.name));
            error.locus = "fixture".into();
            Err(error)
        } else {
            Ok("recorded".into())
        }
    }
}
impl UtsSink for Sink {
    fn record_event(&mut self, event: &IntelligenceEvent, raw: &[u8]) -> Result<String, Refusal> {
        self.calls
            .borrow_mut()
            .push(json!({"sink":self.name,"event":event,"raw_bytes":raw}));
        self.result()
    }
}
impl DdcSink for Sink {
    fn record_step(&mut self, step: &DdcStep) -> Result<String, Refusal> {
        self.calls
            .borrow_mut()
            .push(json!({"sink":self.name,"step":step}));
        self.result()
    }
}
impl PacketSink for Sink {
    fn record_packet(&mut self, _raw: &[u8]) -> Result<String, Refusal> {
        panic!("Act VI must not emit SGT")
    }
}
impl UnsSink for Sink {
    fn record_narrative(&mut self, _session: &str, _text: &str) -> Result<String, Refusal> {
        panic!("Act VI must not emit UNS")
    }
}

fn verify_residual_row(index: usize, row: &Value) -> Result<bool, Box<dyn std::error::Error>> {
    let wire = &row["input"];
    let dead = wire["dead_candidates"]
        .as_array()
        .unwrap()
        .iter()
        .map(CemeteryHeadstone::from_json)
        .collect::<Result<Vec<_>, _>>()?;
    let critiques: Vec<Challenge> = serde_json::from_value(wire["critiques"].clone())?;
    let verdicts: BTreeMap<String, String> =
        serde_json::from_value(wire["critique_verdicts"].clone())?;
    let measurement = ObstructionMeasurement::from_json(&wire["measurement"])?;
    let input = ResidualLedgerInput {
        dead_candidates: &dead,
        critiques: &critiques,
        critique_verdicts: &verdicts,
        measurement: &measurement,
        ablation_flags: wire["ablation_flags"].as_object(),
        run_key: wire["run_key"].as_str().unwrap(),
        now_utc: wire["now_utc"].as_str().unwrap(),
    };
    let calls = Rc::new(RefCell::new(Vec::new()));
    let mut history = History {
        calls: calls.clone(),
        failed: row["history_failure"].as_u64().unwrap() as usize,
        count: 0,
    };
    let failed = row["failed"].as_str().unwrap();
    let mut uts = Sink {
        name: "uts",
        calls: calls.clone(),
        failed: failed.into(),
    };
    let mut ddc = Sink {
        name: "ddc",
        calls: calls.clone(),
        failed: failed.into(),
    };
    let mut sgt = Sink {
        name: "sgt",
        calls: calls.clone(),
        failed: failed.into(),
    };
    let mut uns = Sink {
        name: "uns",
        calls: calls.clone(),
        failed: failed.into(),
    };
    let mut suite = EmitterSuite {
        uts: Some(&mut uts),
        ddc: Some(&mut ddc),
        sgt: Some(SgtSink::Packet(&mut sgt)),
        uns: Some(&mut uns),
        antibodies: (row["history"] == true).then_some(&mut history as &mut dyn AntibodySink),
        ..EmitterSuite::default()
    };
    let result = execute_act6_residual_ledger(
        &input,
        (row["emit"] == true).then_some(&mut suite),
        &AuthorizationTime {
            event_clock: &FrozenClock,
            dda_timestamp: "2026-10-04T12:00:00.000000Z",
        },
    );
    let actual = match result {
        Ok(value) => {
            assert_eq!(
                value.residual_ledger(),
                &row["expected"]["ok"]["residual_ledger"]
            );
            assert_eq!(
                json!(value.antibodies_recorded()),
                row["expected"]["ok"]["antibodies_recorded"]
            );
            assert_eq!(value.narrative(), &row["expected"]["ok"]["narrative"]);
            json!({"ok":value.to_dict()})
        }
        Err(error) => json!({"error":error}),
    };
    let strict = strict_flags_v1::expected_for("residual", index, &row["input"])?;
    let expected = strict.clone().unwrap_or_else(|| row["expected"].clone());
    assert_eq!(actual, expected, "residual vector {index}");
    // A WH-01 refusal happens before any port or emitter is called.
    let calls_expected = if strict.is_some() { json!([]) } else { row["calls"].clone() };
    assert_eq!(json!(*calls.borrow()), calls_expected, "residual trace {index}");
    Ok(strict.is_some())
}

#[test]
fn frozen_python_residual_declaration_ordered_history_and_i_step_witness(
) -> Result<(), Box<dyn std::error::Error>> {
    let fixture: Value =
        serde_json::from_str(include_str!("fixtures/python_residual_ledger_v1.json"))?;
    let rows = fixture["vectors"].as_array().ok_or("vectors")?;
    assert_eq!(rows.len(), 34);
    let mut strict = 0;
    let mut hit = std::collections::BTreeSet::new();
    for (index, row) in rows.iter().enumerate() {
        for variant in time_v1::variants(row, "/input/now_utc") {
            if verify_residual_row(index, &variant)? {
                strict += 1;
                hit.insert(index);
            }
        }
    }
    // Rows whose recorded Python result came from a truthy non-boolean flag (WH-01),
    // exactly the rows the pin names.
    assert_eq!(strict, 3, "WH-01 strict-flag rows");
    strict_flags_v1::assert_pinned_rows_hit("residual", &hit);
    Ok(())
}

// Origin: omega_engine/crates_rs/tests/omega_woland/residual_parity.rs
// Claim: urn:omega:crates_rs:tests:residual-parity:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

// Review finding 3 on #1621: the WH-01 expectation comes from the pin, never
// from the actual refusal, so neither a wrong refusal nor a stray nested field
// can become its own oracle.
#[test]
fn wh01_pin_refuses_an_altered_refusal_and_a_stray_nested_flag(
) -> Result<(), Box<dyn std::error::Error>> {
    let fixture: Value =
        serde_json::from_str(include_str!("fixtures/python_residual_ledger_v1.json"))?;
    let rows = fixture["vectors"].as_array().ok_or("vectors")?;
    let pinned = *strict_flags_v1::pinned_indices("residual").first().ok_or("pinned row")?;
    let input = &rows[pinned]["input"];
    let expected = strict_flags_v1::expected_for("residual", pinned, input)?.ok_or("pinned")?;

    // An actual refusal that names another flag, or another JSON type, differs
    // from the pinned expectation.
    let row = strict_flags_v1::pinned_row("residual", pinned).ok_or("row")?;
    for altered in [
        strict_flags_v1::PinnedRow { flag: "no_gauge_change".into(), ..row.clone() },
        strict_flags_v1::PinnedRow { kind: "string".into(), ..row.clone() },
    ] {
        assert_ne!(strict_flags_v1::refusal(&altered), expected);
    }

    // The pinned row with its flag made boolean and a malformed copy hidden in
    // a nested subtree: the pin no longer matches, so the row cannot pass as WH-01.
    let mut stray = input.clone();
    let parent = row.pointer.rsplit_once('/').ok_or("pointer")?.0;
    let leaf = row.pointer.rsplit_once('/').ok_or("pointer")?.1;
    stray.pointer_mut(parent).ok_or("parent")?[leaf] = json!(true);
    stray["nested"] = json!({ leaf: {"truthy": 1} });
    assert!(strict_flags_v1::expected_for("residual", pinned, &stray).is_err());

    // An unpinned row with the same stray field gets no WH-01 expectation; its
    // recorded vector stands, so a refusal there fails parity.
    let unpinned = (0..rows.len())
        .find(|index| strict_flags_v1::pinned_row("residual", *index).is_none())
        .ok_or("unpinned row")?;
    let mut stray = rows[unpinned]["input"].clone();
    stray["nested"] = json!({ leaf: {"truthy": 1} });
    assert_eq!(strict_flags_v1::expected_for("residual", unpinned, &stray)?, None);
    Ok(())
}
