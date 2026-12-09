//! How the frozen Python v1 fixtures' times are replayed.
//!
//! The Python source wrote two clock texts that are not canonical UTC:
//! - the DDA step clock, `2026-10-04 12:00:00 UTC`;
//! - the event clock, `2026-10-04T12:00:00Z`.
//!
//! It also took the caller's `now_utc` as a free label, in three shapes:
//! - empty, so the act uses the DDA clock;
//! - the same text as that clock;
//! - free text such as `caller timestamp`.
//!
//! The Rust acts now admit only canonical UTC text for both clocks and for a
//! supplied time (`omega_woland::supplied_time`), and each DDC step records
//! `timestamp_source`. The fixtures stay byte-identical. Each row is replayed
//! with the test clocks at `CLOCK` and is compared after `adapt`, which
//! changes named fields only, never text inside other values:
//! - `ts_utc` equal to the v1 event clock becomes `CLOCK`;
//! - a recorded `step.timestamp` equal to the v1 DDA clock becomes `CLOCK`,
//!   with `timestamp_source` `composition_clock`;
//! - a recorded `step.timestamp` equal to `CALLER` gains `caller_supplied`.
//!
//! The supplied time is replayed as follows:
//! - empty: as recorded;
//! - equal to the DDA clock: empty, which selects the same clock;
//! - anything else: refused with `WOLAND_TIME_NOT_CANONICAL` before any port
//!   call, then replayed with `CALLER`. Only the supplied field and each
//!   recorded step timestamp equal to the supplied text change.

use omega_woland::supplied_time;
use serde_json::{json, Map, Value};

pub const V1_DDA_CLOCK: &str = "2026-10-04 12:00:00 UTC";
pub const V1_EVENT_CLOCK: &str = "2026-10-04T12:00:00Z";
/// Both test clocks: the same instant as the v1 clocks, in canonical form.
pub const CLOCK: &str = "2026-10-04T12:00:00.000000Z";
/// A canonical caller time, distinct from `CLOCK` so the source is visible.
pub const CALLER: &str = "2026-10-05T01:02:03.000000Z";

/// The rows to replay for one fixture row. `pointer` names its supplied time.
pub fn variants(row: &Value, pointer: &str) -> Vec<Value> {
    let supplied = row
        .pointer(pointer)
        .and_then(Value::as_str)
        .unwrap_or_else(|| panic!("fixture row has no text at {pointer}"));
    if supplied.is_empty() {
        return vec![adapt(row)];
    }
    if supplied == V1_DDA_CLOCK {
        let mut replay = row.clone();
        *replay.pointer_mut(pointer).unwrap() = json!("");
        return vec![adapt(&replay)];
    }
    let refusal =
        supplied_time::admit(supplied).expect_err("v1 fixtures supply no canonical UTC text");
    // Written here, not read from the module under test.
    assert_eq!(refusal.code, "WOLAND_TIME_NOT_CANONICAL");
    let mut refused = row.clone();
    refused["expected"] = json!({ "error": refusal });
    refused["calls"] = json!([]);
    vec![
        adapt(&refused),
        adapt(&with_caller_time(row, pointer, supplied)),
    ]
}

fn with_caller_time(row: &Value, pointer: &str, supplied: &str) -> Value {
    let mut replay = row.clone();
    *replay.pointer_mut(pointer).unwrap() = json!(CALLER);
    if let Some(calls) = replay.get_mut("calls").and_then(Value::as_array_mut) {
        for call in calls {
            if let Some(stamp) = call.pointer_mut("/step/timestamp") {
                if stamp == supplied {
                    *stamp = json!(CALLER);
                }
            }
        }
    }
    replay
}

/// The v1 record as the canonical clocks write it (see the module doc).
pub fn adapt(value: &Value) -> Value {
    match value {
        Value::Object(map) => {
            let mut out = Map::new();
            for (key, item) in map {
                let item = match (key.as_str(), item) {
                    ("ts_utc", Value::String(text)) if text == V1_EVENT_CLOCK => json!(CLOCK),
                    ("step", Value::Object(step)) => adapt_step(step),
                    _ => adapt(item),
                };
                out.insert(key.clone(), item);
            }
            Value::Object(out)
        }
        Value::Array(items) => Value::Array(items.iter().map(adapt).collect()),
        other => other.clone(),
    }
}

fn adapt_step(step: &Map<String, Value>) -> Value {
    let mut out = step.clone();
    let source = match step.get("timestamp").and_then(Value::as_str) {
        Some(V1_DDA_CLOCK) => {
            out.insert("timestamp".into(), json!(CLOCK));
            Some("composition_clock")
        }
        Some(CALLER) => Some("caller_supplied"),
        _ => None,
    };
    if let Some(source) = source {
        out.insert("timestamp_source".into(), json!(source));
    }
    Value::Object(out)
}

#[test]
fn only_named_time_fields_are_rewritten() {
    let row = json!({
        "input": {"now_utc": "caller timestamp", "objective": "caller timestamp"},
        "expected": {"ok": {"narrative": "caller timestamp 2026-10-04 12:00:00 UTC"}},
        "calls": [
            {"sink": "ddc", "step": {"timestamp": "caller timestamp"}},
            {"sink": "uts", "event": {"summary": "caller timestamp", "ts_utc": V1_EVENT_CLOCK}},
            {"sink": "ddc", "step": {"timestamp": V1_DDA_CLOCK}},
            {"sink": "uts", "event": {"note": V1_EVENT_CLOCK}}
        ]
    });
    let replays = variants(&row, "/input/now_utc");
    assert_eq!(replays.len(), 2);
    assert_eq!(replays[0]["calls"], json!([]));
    let replay = &replays[1];
    assert_eq!(replay["input"]["now_utc"], CALLER);
    assert_eq!(replay["input"]["objective"], "caller timestamp");
    assert_eq!(replay["expected"], row["expected"]);
    assert_eq!(
        replay["calls"][0]["step"],
        json!({"timestamp": CALLER, "timestamp_source": "caller_supplied"})
    );
    assert_eq!(
        replay["calls"][1]["event"],
        json!({"summary": "caller timestamp", "ts_utc": CLOCK})
    );
    assert_eq!(
        replay["calls"][2]["step"],
        json!({"timestamp": CLOCK, "timestamp_source": "composition_clock"})
    );
    assert_eq!(replay["calls"][3], row["calls"][3]);
}
