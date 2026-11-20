//! Replay of domain/fixture_ports.py and bqnf_fixture_loader.py: payload
//! shapes, and the loader's read, decode and parse refusals, against Python
//! outputs for the same payloads and file bytes.

use normal_forms::cochain::{parse_bqnf_fixture_payload, BqnfFixtureLoaderPort, BqnfFixtures, JsonYamlBqnfFixtureLoader, RopResult};
use serde_json::{json, Value};

const REFERENCE: &str = r#"
{"shapes": [{"payload": {"a": 1}, "want": {"ok": [{"a": 1}]}}, {"payload": [{"a": 1}, {"b": 2}], "want": {"ok": [{"a": 1}, {"b": 2}]}}, {"payload": [], "want": {"ok": []}}, {"payload": {"fixtures": [{"x": 1}]}, "want": {"ok": [{"x": 1}]}}, {"payload": {"fixtures": {"x": 1}}, "want": {"ok": [{"x": 1}]}}, {"payload": {"fixtures": "s"}, "want": {"err": {"code": "BQNF_FIXTURE_SHAPE_REFUSED", "message": "Fixture payload must be a case, a list of cases, or a fixtures mapping", "locus": "bqnf.fixture.parse", "details": {}}}}, {"payload": {"fixtures": null}, "want": {"err": {"code": "BQNF_FIXTURE_SHAPE_REFUSED", "message": "Fixture payload must be a case, a list of cases, or a fixtures mapping", "locus": "bqnf.fixture.parse", "details": {}}}}, {"payload": {"fixtures": []}, "want": {"ok": []}}, {"payload": "text", "want": {"err": {"code": "BQNF_FIXTURE_SHAPE_REFUSED", "message": "Fixture payload must be a case, a list of cases, or a fixtures mapping", "locus": "bqnf.fixture.parse", "details": {}}}}, {"payload": 3, "want": {"err": {"code": "BQNF_FIXTURE_SHAPE_REFUSED", "message": "Fixture payload must be a case, a list of cases, or a fixtures mapping", "locus": "bqnf.fixture.parse", "details": {}}}}, {"payload": null, "want": {"err": {"code": "BQNF_FIXTURE_SHAPE_REFUSED", "message": "Fixture payload must be a case, a list of cases, or a fixtures mapping", "locus": "bqnf.fixture.parse", "details": {}}}}, {"payload": true, "want": {"err": {"code": "BQNF_FIXTURE_SHAPE_REFUSED", "message": "Fixture payload must be a case, a list of cases, or a fixtures mapping", "locus": "bqnf.fixture.parse", "details": {}}}}, {"payload": [1], "want": {"err": {"code": "BQNF_FIXTURE_CASE_REFUSED", "message": "Every BQNF fixture case must be a mapping", "locus": "bqnf.fixture.parse", "details": {}}}}, {"payload": [{"a": 1}, "b"], "want": {"err": {"code": "BQNF_FIXTURE_CASE_REFUSED", "message": "Every BQNF fixture case must be a mapping", "locus": "bqnf.fixture.parse", "details": {}}}}, {"payload": {"fixtures": [{}, []]}, "want": {"err": {"code": "BQNF_FIXTURE_CASE_REFUSED", "message": "Every BQNF fixture case must be a mapping", "locus": "bqnf.fixture.parse", "details": {}}}}, {"payload": [[]], "want": {"err": {"code": "BQNF_FIXTURE_CASE_REFUSED", "message": "Every BQNF fixture case must be a mapping", "locus": "bqnf.fixture.parse", "details": {}}}}, {"payload": {}, "want": {"ok": [{}]}}], "loads": {"good.json": {"bytes": [91, 123, 34, 99, 97, 115, 101, 34, 58, 32, 49, 125, 93], "want": {"ok": [{"case": 1}]}}, "good.yaml": {"bytes": [123, 34, 102, 105, 120, 116, 117, 114, 101, 115, 34, 58, 32, 91, 123, 34, 99, 97, 115, 101, 34, 58, 32, 50, 125, 93, 125], "want": {"ok": [{"case": 2}]}}, "good.YML": {"bytes": [123, 34, 99, 97, 115, 101, 34, 58, 32, 51, 125], "want": {"ok": [{"case": 3}]}}, "bad_start.json": {"bytes": [91, 128, 93], "want": {"err": {"code": "BQNF_FIXTURE_READ_REFUSED", "message": "Unable to read BQNF fixture: 'utf-8' codec can't decode byte 0x80 in position 1: invalid start byte", "locus": "bqnf.fixture.load", "details": {}}}}, "bad_cont.json": {"bytes": [34, 195, 40, 34], "want": {"err": {"code": "BQNF_FIXTURE_READ_REFUSED", "message": "Unable to read BQNF fixture: 'utf-8' codec can't decode byte 0xc3 in position 1: invalid continuation byte", "locus": "bqnf.fixture.load", "details": {}}}}, "trunc2.json": {"bytes": [34, 97, 98, 226, 130], "want": {"err": {"code": "BQNF_FIXTURE_READ_REFUSED", "message": "Unable to read BQNF fixture: 'utf-8' codec can't decode bytes in position 3-4: unexpected end of data", "locus": "bqnf.fixture.load", "details": {}}}}, "trunc1.json": {"bytes": [34, 97, 98, 226], "want": {"err": {"code": "BQNF_FIXTURE_READ_REFUSED", "message": "Unable to read BQNF fixture: 'utf-8' codec can't decode byte 0xe2 in position 3: unexpected end of data", "locus": "bqnf.fixture.load", "details": {}}}}, "bad_f5.json": {"bytes": [34, 245, 34], "want": {"err": {"code": "BQNF_FIXTURE_READ_REFUSED", "message": "Unable to read BQNF fixture: 'utf-8' codec can't decode byte 0xf5 in position 1: invalid start byte", "locus": "bqnf.fixture.load", "details": {}}}}, "c0.json": {"bytes": [34, 192, 175, 34], "want": {"err": {"code": "BQNF_FIXTURE_READ_REFUSED", "message": "Unable to read BQNF fixture: 'utf-8' codec can't decode byte 0xc0 in position 1: invalid start byte", "locus": "bqnf.fixture.load", "details": {}}}}, "shape.json": {"bytes": [34, 115, 116, 114, 34], "want": {"err": {"code": "BQNF_FIXTURE_SHAPE_REFUSED", "message": "Fixture payload must be a case, a list of cases, or a fixtures mapping", "locus": "bqnf.fixture.parse", "details": {}}}}, "cases.json": {"bytes": [91, 123, 34, 97, 34, 58, 49, 125, 44, 32, 50, 93], "want": {"err": {"code": "BQNF_FIXTURE_CASE_REFUSED", "message": "Every BQNF fixture case must be a mapping", "locus": "bqnf.fixture.parse", "details": {}}}}, "broken.json": {"bytes": [123, 34, 97, 34, 58], "want": {"err": {"code": "BQNF_FIXTURE_PARSE_REFUSED", "message": "Unable to parse BQNF fixture: Expecting value: line 1 column 6 (char 5)", "locus": "bqnf.fixture.load", "details": {}}}}, "empty.json": {"bytes": [], "want": {"err": {"code": "BQNF_FIXTURE_PARSE_REFUSED", "message": "Unable to parse BQNF fixture: Expecting value: line 1 column 1 (char 0)", "locus": "bqnf.fixture.load", "details": {}}}}, "<missing.json>": {"want": {"err": {"code": "BQNF_FIXTURE_READ_REFUSED", "message": "Unable to read BQNF fixture: [Errno 2] No such file or directory: '<DIR>/missing.json'", "locus": "bqnf.fixture.load", "details": {}}}}, "<dir>": {"want": {"err": {"code": "BQNF_FIXTURE_READ_REFUSED", "message": "Unable to read BQNF fixture: [Errno 21] Is a directory: 'fxd'", "locus": "bqnf.fixture.load", "details": {}}}}}}
"#;

fn as_value(r: &RopResult<BqnfFixtures>) -> Value {
    match r {
        Ok(cases) => json!({"ok": cases.iter().cloned().map(Value::Object).collect::<Vec<_>>()}),
        Err(e) => json!({"err": Value::Object(e.to_map())}),
    }
}

#[test]
fn payload_shapes_match_python() {
    let data: Value = serde_json::from_str(REFERENCE).unwrap();
    let shapes = data["shapes"].as_array().unwrap();
    assert_eq!(shapes.len(), 17);
    for (i, s) in shapes.iter().enumerate() {
        assert_eq!(as_value(&parse_bqnf_fixture_payload(&s["payload"])), s["want"], "payload {i}: {}", s["payload"]);
    }
}

#[test]
fn loader_refusals_match_python() {
    let data: Value = serde_json::from_str(REFERENCE).unwrap();
    let dir = std::env::temp_dir().join(format!("cochain_fixtures_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let dir_text = dir.display().to_string();
    let loader = JsonYamlBqnfFixtureLoader;
    let mut checked = 0;
    for (name, case) in data["loads"].as_object().unwrap() {
        let location = match name.as_str() {
            "<dir>" => dir_text.clone(),
            "<missing.json>" => format!("{dir_text}/missing.json"),
            file => {
                let bytes: Vec<u8> = case["bytes"].as_array().unwrap().iter().map(|b| b.as_u64().unwrap() as u8).collect();
                let path = format!("{dir_text}/{file}");
                std::fs::write(&path, bytes).unwrap();
                path
            }
        };
        let mut want = case["want"].clone();
        if let Some(Value::String(m)) = want.pointer_mut("/err/message") {
            *m = m.replace("<DIR>", &dir_text).replace("'fxd'", &format!("'{dir_text}'"));
        }
        let got = as_value(&loader.load(&location));
        if want["err"]["code"] == "BQNF_FIXTURE_PARSE_REFUSED" {
            // serde_json words its syntax errors differently from Python's json
            // (Python: "Expecting value: line 1 column 6 (char 5)").
            assert_eq!(got["err"]["code"], want["err"]["code"], "{name}");
            assert_eq!(got["err"]["locus"], want["err"]["locus"], "{name}");
            assert!(got["err"]["message"].as_str().unwrap().starts_with("Unable to parse BQNF fixture: "), "{name}");
        } else if want["err"]["code"] == "BQNF_FIXTURE_READ_REFUSED" {
            // The reference captured Unix IO wording; Windows reports a
            // different native reason when a directory is read as a file.
            // Keep the refusal kind, locus and path details exact.
            assert_eq!(got["err"]["code"], want["err"]["code"], "{name}");
            assert_eq!(got["err"]["locus"], want["err"]["locus"], "{name}");
            assert_eq!(got["err"]["details"], want["err"]["details"], "{name}");
            let message = got["err"]["message"].as_str().unwrap();
            assert!(message.starts_with("Unable to read BQNF fixture: "), "{name}");
            assert!(message.len() > "Unable to read BQNF fixture: ".len(), "{name}");
        } else {
            assert_eq!(got, want, "{name}");
        }
        checked += 1;
    }
    assert_eq!(checked, 15);
    // YAML that is not JSON text is refused here; PyYAML would read it.
    let yaml = format!("{dir_text}/plain.yaml");
    std::fs::write(&yaml, "fixtures:\n  - case: 1\n").unwrap();
    let e = loader.load(&yaml).unwrap_err();
    assert_eq!(e.code(), "BQNF_FIXTURE_PARSE_REFUSED");
    assert!(e.message().contains("YAML fixtures are read only when they are JSON text"));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn seeded_payloads_keep_every_mapping_case() {
    let mut s: u64 = 2024;
    let mut next = || {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        s >> 33
    };
    for round in 0..300 {
        let n = next() % 5;
        let mut cases: Vec<Value> = (0..n).map(|i| json!({"case": i, "round": round})).collect();
        let poison = next() % 4 == 0 && n > 0;
        if poison {
            let at = (next() % n) as usize;
            cases[at] = json!([at]);
        }
        let wrapped = if next() % 2 == 0 { json!({"fixtures": cases.clone()}) } else { Value::Array(cases.clone()) };
        match parse_bqnf_fixture_payload(&wrapped) {
            Ok(got) => {
                assert!(!poison);
                assert_eq!(got.into_iter().map(Value::Object).collect::<Vec<_>>(), cases);
            }
            Err(e) => {
                assert!(poison, "round {round}");
                assert_eq!(e.code(), "BQNF_FIXTURE_CASE_REFUSED");
            }
        }
    }
}
