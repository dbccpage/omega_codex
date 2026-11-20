use inquiry_boundary::{
    economics_benchmark::{design, replay, run, trial, Method, PreparedProof, Source, METHODS},
    finite_decisions::digest,
};
use serde_json::{json, Number, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::HashSet,
    env, fs,
    path::{Path, PathBuf},
    sync::OnceLock,
    time::{SystemTime, UNIX_EPOCH},
};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..")
}

fn proof() -> &'static PreparedProof {
    static PROOF: OnceLock<PreparedProof> = OnceLock::new();
    PROOF.get_or_init(|| PreparedProof::check(&root()).expect("pinned repository proof"))
}

fn source(reserve: i64) -> Source {
    Source {
        snapshot: "test".into(),
        total: 100,
        b: reserve,
    }
}

fn bench(repetitions: usize, states: &[i64]) -> (Value, Vec<Value>, Vec<Vec<u8>>) {
    let mut lines = Vec::new();
    let mut report = run(&root(), repetitions, &Number::from(731), states, |line| {
        lines.push(line.to_vec());
        Ok(())
    })
    .unwrap();
    let rows = report
        .as_object_mut()
        .unwrap()
        .remove("rows")
        .unwrap()
        .as_array()
        .unwrap()
        .clone();
    (report, rows, lines)
}

#[test]
fn equal_acquisition_and_balanced_order() {
    let states = [0, 100, 101, 120];
    let (_, rows, _) = bench(6, &states);
    for a in states {
        for repetition in 0..6u64 {
            let group: Vec<_> = rows
                .iter()
                .filter(|row| row["state_index"] == a && row["repetition"] == repetition)
                .collect();
            assert_eq!(group.len(), 3);
            for digest in ["acquired_sha256", "source_sha256"] {
                assert_eq!(
                    group
                        .iter()
                        .map(|row| row[digest].as_str())
                        .collect::<HashSet<_>>()
                        .len(),
                    1
                );
            }
            assert!(group
                .iter()
                .all(|row| row["acquisition_reads"] == 2 && row["correct"] == true));
        }
        for method in METHODS {
            let mut positions: Vec<_> = rows
                .iter()
                .filter(|row| row["state_index"] == a && row["method"] == method.as_str())
                .map(|row| row["position"].as_u64().unwrap())
                .collect();
            positions.sort_unstable();
            assert_eq!(positions, [0, 0, 1, 1, 2, 2]);
        }
    }
}

#[test]
fn schedule_reproduces_cpython_seeded_snapshots() {
    let expected = [
        (
            "731",
            "c2bbaa5baf225f0519c97e9e71578e35",
            "1f684acee18dfdf9c4956849470246c6",
        ),
        (
            "-731",
            "c2bbaa5baf225f0519c97e9e71578e35",
            "1f684acee18dfdf9c4956849470246c6",
        ),
        (
            "0",
            "d4713d60c8a70639eb1167b367a9c378",
            "23c6612f4826867323a7711a81332876",
        ),
        (
            "340282366920938463463374607431768211497",
            "e10b5e6b255e92cb63bed76c815bd147",
            "6a009cd6cae57ba8ead2cb9c64407cb1",
        ),
    ];
    for (seed, first, second) in expected {
        let schedule = design(1, &seed.parse().unwrap(), &[0, 101]).unwrap();
        assert_eq!(
            schedule[0].source.snapshot,
            format!("synthetic-economics-{first}")
        );
        assert_eq!(
            schedule[3].source.snapshot,
            format!("synthetic-economics-{second}")
        );
    }
}

#[test]
fn representation_repair_and_byte_accounting() {
    for method in METHODS {
        let measured = trial(&source(-20), method, proof()).unwrap();
        let artifact: Value = serde_json::from_slice(&measured.artifact).unwrap();
        let full = method == Method::FullInformation;
        let row = measured.row;
        assert_eq!(row["retained_jsonl_bytes"], measured.artifact.len());
        assert_eq!(row["verdict"], "refuted");
        assert_eq!(row["authorization"], "denied");
        let fields: Vec<_> = artifact["request"]["observations"]
            .as_array()
            .unwrap()
            .iter()
            .map(|observation| observation["field"].as_str())
            .collect();
        assert_eq!(
            fields,
            [
                Some("total"),
                Some(if full { "b" } else { "b_nonnegative" })
            ]
        );
        assert_eq!(row["repair_requests"], usize::from(!full));
        assert_eq!(
            row["costs"]["verification_common"]["calls"],
            if full { 1 } else { 2 }
        );
        assert_eq!(
            row["costs"]["verification_receipt"]["calls"],
            if method == Method::ExecutableObligations {
                2
            } else {
                0
            }
        );
    }
}

#[test]
fn independent_audit_rejects_wrong_verdict_and_mandate() {
    let measured = trial(&source(0), Method::FullInformation, proof()).unwrap();
    let artifact: Value = serde_json::from_slice(&measured.artifact).unwrap();
    let request = &artifact["request"];
    let output = &artifact["output"];
    assert!(proof().audit(request, output));
    for (field, value) in [("verdict", "refuted"), ("authorization", "denied")] {
        let mut bad = output.clone();
        bad["result"][field] = json!(value);
        assert!(!proof().audit(request, &bad));
    }
    let mut request = request.clone();
    request["scope"]["units"] = json!("wrong");
    let mut output = output.clone();
    output["request_sha256"] = json!(digest(&request).unwrap());
    assert!(!proof().audit(&request, &output));
}

#[test]
fn inputs_are_exact_and_bounded() {
    let seed = Number::from(731);
    for repetitions in [0, 61] {
        assert!(design(repetitions, &seed, &[0]).is_err());
    }
    for states in [&[0, 0][..], &[], &[121], &[-1]] {
        assert!(design(1, &seed, states).is_err());
    }
    assert!(design(1, &"731.0".parse().unwrap(), &[0]).is_err());
    assert!(
        serde_json::from_value::<Source>(json!({"snapshot":"test","total":100,"b":true})).is_err()
    );
    assert!(trial(&source(101), Method::FullInformation, proof()).is_err());
}

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> Self {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = env::temp_dir().join(format!(
            "cogwar-economics-unit-{}-{nonce}",
            std::process::id()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        for name in ["manifest.json", "rows.jsonl", "artifacts.jsonl"] {
            let _ = fs::remove_file(self.0.join(name));
        }
        let _ = fs::remove_dir(&self.0);
    }
}

#[test]
fn empty_or_unbound_run_cannot_replay() {
    let scratch = Scratch::new();
    fs::write(
        scratch.0.join("manifest.json"),
        br#"{"source_sha256":{},"output_sha256":{}}"#,
    )
    .unwrap();
    fs::write(scratch.0.join("rows.jsonl"), b"").unwrap();
    fs::write(scratch.0.join("artifacts.jsonl"), b"").unwrap();
    assert!(replay(&root(), &scratch.0).is_err());
}

fn rehashed_artifact(rows: &mut [Value], lines: &mut [Vec<u8>], index: usize, artifact: &Value) {
    lines[index] = serde_json::to_vec(artifact).unwrap();
    lines[index].push(b'\n');
    rows[index]["artifact_sha256"] = json!(format!("{:x}", Sha256::digest(&lines[index])));
}

#[test]
fn semantic_replay_reconciles_accounts_design_and_transcript() {
    let (summary, rows, lines) = bench(6, &[0, 101]);
    let validate = |summary: &Value, rows: &[Value], lines: &[Vec<u8>]| {
        proof().validate_records(summary, rows, lines)
    };
    assert_eq!(
        validate(&summary, &rows, &lines)
            .unwrap()
            .replayed_artifacts,
        36
    );
    for (field, value) in [
        ("transmitted_json_bytes", json!(0)),
        ("acquisition_reads", json!(true)),
        ("source_sha256", json!("forged")),
        ("position", json!(9)),
        ("expected", json!("refuted")),
    ] {
        let mut bad = rows.clone();
        bad[0][field] = value;
        assert!(validate(&summary, &bad, &lines).is_err(), "{field}");
    }
    let mut bad = summary.clone();
    let bytes = &mut bad["summary"]["full_information"]["retained_jsonl_bytes"];
    *bytes = json!(bytes.as_u64().unwrap() + 1);
    assert!(validate(&bad, &rows, &lines).is_err());
    assert!(validate(&summary, &rows[..35], &lines[..35]).is_err());
    let mut bad = rows.clone();
    bad[0]["costs"]["acquisition"]["wall_ns"] = json!(-1);
    assert!(validate(&summary, &bad, &lines).is_err());
    for field in ["messages", "request"] {
        let mut forged: Value = serde_json::from_slice(&lines[0]).unwrap();
        if field == "messages" {
            forged[field] = json!([]);
        } else {
            forged["request"]["scope"]["units"] = json!("wrong");
        }
        let mut bad_lines = lines.clone();
        let mut bad_rows = rows.clone();
        rehashed_artifact(&mut bad_rows, &mut bad_lines, 0, &forged);
        assert!(validate(&summary, &bad_rows, &bad_lines).is_err());
    }
    let index = rows
        .iter()
        .position(|row| row["method"] == "executable_obligations")
        .unwrap();
    let mut forged: Value = serde_json::from_slice(&lines[index]).unwrap();
    forged["output"]["result"]["counts"]["true"] = json!(0);
    let output = forged["output"].as_object_mut().unwrap();
    output.remove("sha256");
    let receipt_hash = digest(&json!(output)).unwrap();
    output.insert("sha256".into(), json!(receipt_hash));
    let mut bad_rows = rows.clone();
    let mut bad_lines = lines.clone();
    rehashed_artifact(&mut bad_rows, &mut bad_lines, index, &forged);
    let error = validate(&summary, &bad_rows, &bad_lines).unwrap_err();
    assert!(error.to_string().contains("receipt audit"), "{error}");
}
