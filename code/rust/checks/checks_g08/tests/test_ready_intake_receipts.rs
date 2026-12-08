//! Bind the November queue to the theorem names, source bytes and runs that support it.
#[path = "support/recorded_inputs.rs"]
mod recorded_inputs;

use codex_check_common::{repo_root, sha256_hex};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

const LEDGER: &str = "dag/derivations/integration/ready_intake_50/verified_results.rust-workspace.json";
const INCIDENCE_DIGEST: &str = "8bc5ffb291611f94a67d1f06cf4e8b4bfdd842626c7733453906c6a3782f6f37";

fn file(path: &str) -> Vec<u8> {
    let source = match path.strip_prefix("atlas/sources/cognitive_warfare/") {
        Some(relative) => repo_root().join("atlas/papers/004_cognitive_warfare_and_limits_of_knowing").join(relative),
        Some(relative) => repo_root().join("atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS").join(relative),
        None => repo_root().join(path),
    };
    fs::read(source).unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn json(path: &str) -> Value {
    serde_json::from_slice(&file(path)).unwrap()
}

fn string(value: &Value) -> &str {
    value.as_str().expect("expected string")
}

fn entries(value: &Value) -> &[Value] {
    value.as_array().expect("expected array")
}

fn recorded_receipt(profile: &str, record: &Value) -> Value {
    let bytes = file(string(&record["receipt"]));
    let digest = sha256_hex(&bytes);
    assert_eq!(digest, string(&record["receipt_sha256"]));
    if profile == "incidence" {
        // This archived JSON contains three unescaped separators in unrelated pytest
        // display paths. Pin the exact input before decoding that one historical spelling.
        assert_eq!(digest, INCIDENCE_DIGEST);
        let text = std::str::from_utf8(&bytes).unwrap();
        assert_eq!(text.matches(r"\atlas/papers/").count(), 3);
        return serde_json::from_str(&text.replace(r"\atlas/papers/", r"\\atlas/papers/")).unwrap();
    }
    serde_json::from_slice(&bytes).unwrap()
}

fn check_axioms(value: &Value) {
    for a in entries(value) {
        assert!(matches!(
            string(a),
            "propext" | "Classical.choice" | "Quot.sound"
        ));
    }
}

fn report_line(output: &str, declaration: &str) {
    let prefix = format!("'{declaration}' ");
    // Lean wraps a long axiom report across lines on some hosts.
    let normalized = output.split_whitespace().collect::<Vec<_>>().join(" ");
    let (_, tail) = normalized.split_once(&prefix).expect(declaration);
    if !tail.starts_with("does not depend on any axioms") {
        let (deps, _) = tail
            .strip_prefix("depends on axioms: [")
            .expect(declaration)
            .split_once(']')
            .expect(declaration);
        assert!(deps
            .split(", ")
            .all(|a| matches!(a, "propext" | "Classical.choice" | "Quot.sound")));
    }
}

#[test]
fn archived_proofs_bind_source_declarations_and_build() {
    let ledger = json(LEDGER);
    let mut audited = 0;
    for (tag, profile) in ledger["profiles"].as_object().unwrap() {
        let record = recorded_receipt(tag, profile);
        let odd = &record["lean_replay"]["results"][0];
        let digest_table = match tag.as_str() {
            "odd_characteristic" => {
                assert_eq!(odd["exit_code"], 0);
                for k in [
                    "built_successfully",
                    "anchors_reported",
                    "axiom_audit_passed",
                    "source_unchanged_during_build",
                ] {
                    assert_eq!(odd[k], true);
                }
                assert_eq!(odd["sha256"], odd["sha256_after_build"]);
                None
            }
            "readouts" => {
                assert_eq!(record["scope_passed"], true);
                assert_eq!(record["no_source_holes_or_new_axioms"], true);
                assert_eq!(record["axiom_audit_passed"], true);
                assert_eq!(record["checks"]["lean"]["exit_code"], 0);
                Some(&record["source_sha256"])
            }
            "bell" => {
                assert_eq!(record["fresh_compilation"], true);
                assert_eq!(record["formalized_in_lean"], true);
                assert!(entries(&record["custom_axioms"]).is_empty());
                Some(&record["sources"])
            }
            "parity_dga" | "incidence" => {
                assert_eq!(record["status"], "PASS");
                Some(
                    &record[if tag == "parity_dga" {
                        "source_sha256"
                    } else {
                        "source_digests"
                    }],
                )
            }
            _ => panic!("unknown receipt format {tag}"),
        };
        let mut sources = Vec::new();
        for (path, original) in profile["sources"].as_object().unwrap() {
            let bytes = file(path);
            let digest = digest_table.map_or_else(
                || {
                    assert_eq!(*original, odd["source"]);
                    &odd["sha256"]
                },
                |table| &table[string(original)],
            );
            assert_eq!(sha256_hex(&bytes), string(digest), "{path}");
            if path.ends_with(".lean") {
                sources.push((path, String::from_utf8(bytes).unwrap()));
            }
        }
        for row in entries(&ledger["results"])
            .iter()
            .filter(|r| r["profile"] == tag.as_str())
        {
            audited += 1;
            for symbol in entries(&row["declarations"]).iter().map(string) {
                let name = symbol.rsplit('.').next().unwrap();
                let keyword = format!("theorem {name}");
                let in_source = |s: &str| {
                    s.lines().any(|l| {
                        l.split_once(&keyword).is_some_and(|(_, rest)| {
                            rest.is_empty()
                                || rest.starts_with(|c: char| {
                                    c.is_whitespace() || matches!(c, ':' | '(' | '{' | '[')
                                })
                        })
                    })
                };
                assert!(
                    sources.iter().any(|(_, src)| in_source(src)),
                    "missing source declaration {symbol}"
                );
                match tag.as_str() {
                    "odd_characteristic" => check_axioms(&odd["axioms"][symbol]),
                    "bell" => check_axioms(&record["declarations"][symbol]),
                    "readouts" => {
                        check_axioms(&record["axiom_dependencies"][name]);
                        report_line(string(&record["checks"]["lean"]["stdout"]), symbol);
                    }
                    "parity_dga" => {
                        let run = entries(&record["executions"])
                            .iter()
                            .find(|x| x["kind"] == "LEAN4_PROOF")
                            .unwrap();
                        assert_eq!(run["exit_code"], 0);
                        let lines = entries(&run["axiom_report"])
                            .iter()
                            .map(string)
                            .collect::<Vec<_>>()
                            .join("\n");
                        report_line(&lines, symbol);
                    }
                    "incidence" => {
                        let (path, _) = sources
                            .iter()
                            .find(|(_, src)| {
                                in_source(src) && src.contains(symbol.split('.').next().unwrap())
                            })
                            .expect(symbol);
                        let filename = Path::new(path).file_name().unwrap().to_str().unwrap();
                        let run = entries(&record["executions"])
                            .iter()
                            .find(|x| {
                                matches!(
                                    x["kind"].as_str(),
                                    Some("LEAN_DEPENDENCY" | "LEAN_ELABORATION")
                                ) && entries(&x["command"]).last().and_then(Value::as_str)
                                    == Some(filename)
                            })
                            .unwrap();
                        assert_eq!(run["exit_code"], 0);
                        assert_eq!(run["status"], "PASS");
                        let output = string(&run["output"]);
                        assert_eq!(sha256_hex(output.as_bytes()), string(&run["output_sha256"]));
                        report_line(output, symbol);
                    }
                    _ => unreachable!(),
                }
            }
        }
    }
    assert_eq!(audited, 18);
}

#[test]
fn all_fifty_have_scoped_owners() {
    let locations = recorded_inputs::locations();
    let ledger = json(LEDGER);
    let dag = json("dag/derivation_dag.json");
    let nodes: BTreeMap<_, _> = entries(&dag["nodes"])
        .iter()
        .map(|n| (string(&n["id"]), n))
        .collect();
    let edges: BTreeSet<_> = entries(&dag["edges"])
        .iter()
        .filter(|e| e["kind"] == "extends_to")
        .map(|e| (string(&e["from"]), string(&e["to"])))
        .collect();
    let mut seen = BTreeSet::new();
    let mut counts = BTreeMap::new();
    for row in entries(&ledger["results"]) {
        let id = string(&row["target"]);
        assert!(seen.insert(id));
        let method = string(&row["method"]);
        *counts.entry(method).or_insert(0) += 1;
        let owners: Vec<_> = entries(&row["owners"]).iter().map(string).collect();
        for owner in &owners {
            assert!(edges.contains(&(*owner, id)));
            assert_eq!(nodes[owner]["bucket"], "DERIVED");
        }
        if method == "native_lean" || method == "registered_lean" {
            assert_eq!(nodes[id]["status_detail"], "DISCHARGED_PROOF_OBLIGATION");
        }
        match method {
            "native_lean" => {
                let a = &nodes[owners[0]]["artifacts"];
                assert_eq!(a["lean_theorems"], row["declarations"]);
                let recorded = string(&row["receipt"]);
                let receipt = json(recorded_inputs::current(&locations, recorded));
                assert_eq!(receipt["verified"], true);
                assert_eq!(
                    sha256_hex(&file(string(&receipt["source"]))),
                    string(&receipt["source_sha256"])
                );
                for sym in entries(&row["declarations"]) {
                    assert!(receipt["dependencies"][string(sym)].is_array());
                }
            }
            "registered_lean" => {
                let accounting = json(recorded_inputs::current(&locations, string(&row["accounting"])));
                let mut proved = BTreeSet::new();
                for owner in owners {
                    let a = &nodes[owner]["artifacts"];
                    let r = json(string(&a["receipt_json"]));
                    assert_eq!(r["verified"], true);
                    assert_eq!(
                        sha256_hex(&file(string(&a["lean_file"]))),
                        string(&r["source_sha256"])
                    );
                    for sym in entries(&a["lean_theorems"]).iter().map(string) {
                        assert!(r["dependencies"][sym].is_array());
                        proved.insert(sym.to_owned());
                    }
                }
                let closed: Vec<_> = entries(&accounting["obligations"])
                    .iter()
                    .filter(|x| x["closure"] == "closed_at_type")
                    .collect();
                assert_eq!(closed.len(), 48);
                for x in closed {
                    assert!(!entries(&x["omega_theorems"]).is_empty());
                    assert!(entries(&x["omega_theorems"])
                        .iter()
                        .map(string)
                        .all(|s| proved.contains(s)));
                }
            }
            "exact_rust" => {
                assert_eq!(
                    sha256_hex(&file(string(&row["source"]))),
                    string(&row["source_sha256"])
                );
                let receipt = json("dag/derivations/integration/ready_intake_50/evidence/rust_replay.dita-manifest.json");
                assert_eq!(receipt["exit_code"], 0);
                assert!(entries(&receipt["passed"]).contains(&row["test"]));
                for (path, digest) in receipt["sources"].as_object().unwrap() {
                    assert_eq!(sha256_hex(&file(path)), string(digest), "{path}");
                }
            }
            "recorded_lean" => assert!(ledger["profiles"][string(&row["profile"])].is_object()),
            _ => panic!("unknown evidence method"),
        }
    }
    assert_eq!(
        counts,
        BTreeMap::from([
            ("native_lean", 22),
            ("registered_lean", 1),
            ("recorded_lean", 18),
            ("exact_rust", 9)
        ])
    );
    for skip in entries(&ledger["passed_over"]) {
        assert!(seen.insert(string(&skip["target"])));
    }
    assert_eq!(seen.len(), 59);
}
