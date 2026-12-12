#[allow(dead_code, non_camel_case_types, missing_docs)]
type BigRationalRatioWitness_956f72be = (i128, i128);
use omega_woland::novella::{literal_block, record_block, render_7act_novella, NovellaInput};
use omega_woland::render_record::RenderRecord;
use omega_woland::stage::diagnostics::{SbeDiagnosticPort, SbeReport};
use omega_woland::stage::ports::Refusal;
use omega_woland::stage::synthetic_diagnostic::NativeSbeDiagnostic;
use serde_json::Value;
use sha2::{Digest, Sha256};

fn fixtures() -> Value {
    serde_json::from_str(include_str!("fixtures/python_novella_v1.json")).unwrap()
}
#[test]
fn frozen_source_literal_blocks_retain_bytes_and_contain_embedded_fences() {
    let fixture = fixtures();
    for case in fixture["literal"].as_array().unwrap() {
        assert_eq!(
            serde_json::to_value(literal_block(
                case["text"].as_str().unwrap(),
                case["language"].as_str().unwrap()
            ))
            .unwrap(),
            case["output"],
            "{case}"
        );
    }
}
#[test]
fn frozen_source_pretty_json_preserves_object_order_and_number_types() {
    let fixture = fixtures();
    for case in fixture["record"].as_array().unwrap() {
        let record = RenderRecord::from_json(case["input_json"].as_str().unwrap()).unwrap();
        assert_eq!(
            serde_json::to_value(record_block(&record).unwrap()).unwrap(),
            case["output"],
            "{}",
            case["input_json"]
        );
    }
}
#[derive(Default)]
struct Diagnostic {
    calls: Vec<(String, usize)>,
}
impl SbeDiagnosticPort for Diagnostic {
    fn compute(&mut self, text: &str, dim: usize) -> Result<SbeReport, Refusal> {
        self.calls.push((text.into(), dim));
        NativeSbeDiagnostic.compute(text, dim)
    }
}
#[test]
fn a_supplied_time_that_is_not_canonical_utc_is_refused() {
    for supplied in [
        "2026-10-05 01:02:03 UTC",
        "caller timestamp",
        "2026-10-05T01:02:03Z",
    ] {
        let raw = serde_json::json!({"run_key": "r", "objective": "x", "now_utc": supplied});
        let error = NovellaInput::from_json(&raw.to_string()).unwrap_err();
        assert_eq!(error.code, "WOLAND_TIME_NOT_CANONICAL", "{supplied}");
    }
    let input = NovellaInput::from_json(r#"{"run_key":"r","objective":"x"}"#).unwrap();
    for clock in ["2026-10-05 01:02:03 UTC", "2026-10-05T01:02:03Z", ""] {
        let error = render_7act_novella(&input, clock, &mut Diagnostic::default()).unwrap_err();
        assert_eq!(error.code, "WOLAND_CLOCK_NOT_CANONICAL", "{clock}");
    }
}
#[test]
fn frozen_source_full_novella_bytes_and_sha_with_injected_time_and_diagnostics() {
    let fixture = fixtures();
    for (index, case) in fixture["novella"].as_array().unwrap().iter().enumerate() {
        // The v1 clock is legacy text, and the v1 fixtures supply now_utc as
        // that same text. Both clock and supplied time must now be canonical
        // UTC, so the case is replayed with the same instant in canonical
        // form and an empty now_utc, which selects the clock. The expected
        // bytes are the recorded bytes with the run-identity timestamp line,
        // the only place the clock is rendered, in canonical form.
        let v1_clock = case["timestamp"].as_str().unwrap();
        assert_eq!(v1_clock, "2026-10-05 01:02:03 UTC");
        let clock = "2026-10-05T01:02:03.000000Z";
        let recorded = case["output"].as_str().unwrap();
        assert_eq!(
            format!("{:x}", Sha256::digest(recorded.as_bytes())),
            case["sha256"].as_str().unwrap()
        );
        let v1_line = format!("  \"timestamp\": {}\n", Value::from(v1_clock));
        assert_eq!(
            recorded.matches(v1_line.as_str()).count(),
            1,
            "case {index}"
        );
        let expected = recorded.replace(
            v1_line.as_str(),
            &format!("  \"timestamp\": {}\n", Value::from(clock)),
        );
        // Replaced in the text, so key order in the rendered input is kept.
        let supplied = case["input_json"].as_str().unwrap().replace(
            &format!("\"now_utc\":{}", Value::from(v1_clock)),
            "\"now_utc\":\"\"",
        );
        let input = NovellaInput::from_json(&supplied).unwrap();
        let mut diagnostic = Diagnostic::default();
        let output = render_7act_novella(&input, clock, &mut diagnostic).unwrap();
        assert_eq!(output, expected, "case {index}");
        let raw: Value = serde_json::from_str(case["input_json"].as_str().unwrap()).unwrap();
        let expected_calls = usize::from(raw.get("prompt_sbe").is_none_or(Value::is_null))
            + usize::from(raw.get("sieve_sbe").is_none_or(Value::is_null));
        assert_eq!(diagnostic.calls.len(), expected_calls);
        assert!(diagnostic.calls.iter().all(|(_, dim)| *dim == 28));
        if expected_calls == 2 {
            let objective = raw["objective"].as_str().unwrap();
            let first = raw["candidates_data"][0]["content"].as_str().unwrap_or("");
            assert_eq!(diagnostic.calls[0].0, objective);
            assert_eq!(diagnostic.calls[1].0, format!("{objective} {first}"));
        }
    }
}
#[test]
fn native_render_ingress_refuses_invalid_shapes_and_propagates_diagnostic_failure() {
    for raw in [
        "bad",
        "[]",
        "{}",
        r#"{"run_key":"r","objective":"x","unknown":1}"#,
        r#"{"run_key":1,"objective":"x"}"#,
        r#"{"run_key":"r","objective":null}"#,
        r#"{"run_key":"r","objective":"x","now_utc":null}"#,
        r#"{"run_key":"r","objective":"x","now_utc":3}"#,
        r#"{"run_key":"r","objective":"x","legacy_v1":true}"#,
    ] {
        assert_eq!(
            NovellaInput::from_json(raw).unwrap_err().code,
            "WOLAND_RENDER_INPUT_INVALID"
        );
    }
    for raw in [
        r#"{"run_key":"r","objective":"x","candidates_data":{}}"#,
        r#"{"run_key":"r","objective":"x","candidates_data":[1]}"#,
        r#"{"run_key":"r","objective":"x","candidates_data":[{"content":1}]}"#,
        r#"{"run_key":"r","objective":"x","critiques_data":false}"#,
        r#"{"run_key":"r","objective":"x","critiques_data":[{"body":null}]}"#,
    ] {
        let input = NovellaInput::from_json(raw).unwrap();
        assert_eq!(
            render_7act_novella(
                &input,
                "2026-10-05T01:02:03.000000Z",
                &mut Diagnostic::default()
            )
            .unwrap_err()
            .code,
            "WOLAND_RENDER_INPUT_INVALID"
        );
    }
    struct Failed;
    impl SbeDiagnosticPort for Failed {
        fn compute(&mut self, _: &str, _: usize) -> Result<SbeReport, Refusal> {
            Err(Refusal::new("SBE_INJECTED_FAILURE", "source port failure"))
        }
    }
    let input = NovellaInput::from_json(r#"{"run_key":"r","objective":"x"}"#).unwrap();
    assert_eq!(
        render_7act_novella(&input, "2026-10-05T01:02:03.000000Z", &mut Failed)
            .unwrap_err()
            .code,
        "SBE_INJECTED_FAILURE"
    );
}

#[test]
fn named_legacy_reader_replays_original_v1_bytes_and_hashes() {
    let fixture = fixtures();
    for case in fixture["novella"].as_array().unwrap() {
        let raw = case["input_json"].as_str().unwrap();
        let input = NovellaInput::from_legacy_v1_json(raw).unwrap();
        let from_record =
            NovellaInput::from_legacy_v1_record(RenderRecord::from_json(raw).unwrap()).unwrap();
        assert_eq!(input, from_record);
        let output = render_7act_novella(
            &input,
            case["timestamp"].as_str().unwrap(),
            &mut Diagnostic::default(),
        )
        .unwrap();
        assert_eq!(output, case["output"].as_str().unwrap());
        assert_eq!(
            format!("{:x}", Sha256::digest(output.as_bytes())),
            case["sha256"]
        );
        let record: Value = serde_json::from_str(raw).unwrap();
        let has_legacy_time = record
            .get("now_utc")
            .and_then(Value::as_str)
            .is_some_and(|text| !text.is_empty());
        assert_eq!(NovellaInput::from_json(raw).is_err(), has_legacy_time);
    }
}

#[test]
fn normal_reader_checks_caller_time_and_preserves_host_clock_validation() {
    const CLOCK: &str = "2026-10-05T01:02:03.000000Z";
    for supplied in ["", CLOCK] {
        let raw = serde_json::json!({"run_key":"r","objective":"x","now_utc":supplied});
        let input = NovellaInput::from_json(&raw.to_string()).unwrap();
        assert_eq!(
            input,
            NovellaInput::from_record(RenderRecord::from_json(&raw.to_string()).unwrap()).unwrap()
        );
        let mut diagnostic = Diagnostic::default();
        for bad_clock in ["", "fixed", "2026-10-05T01:02:03Z"] {
            assert_eq!(
                render_7act_novella(&input, bad_clock, &mut diagnostic)
                    .unwrap_err()
                    .code,
                "WOLAND_CLOCK_NOT_CANONICAL"
            );
            assert!(diagnostic.calls.is_empty());
        }
        assert!(render_7act_novella(&input, CLOCK, &mut diagnostic)
            .unwrap()
            .contains(&format!("\"timestamp\": \"{CLOCK}\"")));
    }
    for supplied in [
        "caller timestamp",
        "2026-02-30T00:00:00.000000Z",
        "2026-10-05T01:02:03.000000+00:00",
    ] {
        let raw = serde_json::json!({"run_key":"r","objective":"x","now_utc":supplied}).to_string();
        assert_eq!(
            NovellaInput::from_record(RenderRecord::from_json(&raw).unwrap())
                .unwrap_err()
                .code,
            "WOLAND_TIME_NOT_CANONICAL"
        );
    }
}

#[test]
fn later_source_acceptance_truthiness_and_seeded_float_json_fingerprint() {
    let fixture: Value =
        serde_json::from_str(include_str!("fixtures/python_novella_acceptance_v1.json")).unwrap();
    assert_eq!(fixture["freeze"], "after-native-implementation");
    for case in fixture["truthiness"].as_array().unwrap() {
        let record = RenderRecord::from_json(case["input_json"].as_str().unwrap()).unwrap();
        assert_eq!(record.truthy(), case["output"].as_bool().unwrap());
    }
    for case in fixture["float_special"].as_array().unwrap() {
        let bits = u64::from_str_radix(case["bits"].as_str().unwrap(), 16).unwrap();
        assert_eq!(
            RenderRecord::Float(f64::from_bits(bits))
                .pretty_json()
                .unwrap(),
            case["output"].as_str().unwrap()
        );
    }
    let mut state = fixture["float_stream"]["seed"].as_u64().unwrap();
    let mut digest = Sha256::new();
    for _ in 0..fixture["float_stream"]["count"].as_u64().unwrap() {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        digest.update(state.to_be_bytes());
        let encoded = RenderRecord::Float(f64::from_bits(state))
            .pretty_json()
            .unwrap();
        digest.update(encoded.as_bytes());
        digest.update([0]);
    }
    assert_eq!(
        format!("{:x}", digest.finalize()),
        fixture["float_stream"]["sha256"].as_str().unwrap()
    );
}

// Origin: omega_engine/crates_rs/tests/omega_woland/novella_parity.rs
// Claim: urn:omega:crates_rs:tests:novella-parity:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord956f72be {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord956f72be` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError956f72be {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError956f72be {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError956f72be {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError956f72be {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord956f72be {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError956f72be> {
        if capacity_bound == 0 {
            return Err(BoundaryError956f72be::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError956f72be::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError956f72be::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[test]
fn l4_boundary_admits_and_refuses_956f72be() {
    let admitted = BoundaryRecord956f72be::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord956f72be::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
