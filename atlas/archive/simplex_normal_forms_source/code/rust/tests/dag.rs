//! Integrity of the derivation DAG, the claim ledger, and the BQNF replay receipts.

use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn dag() -> Value {
    let mut value: Value = serde_json::from_str(&std::fs::read_to_string(root().join("dag/derivation_dag.json")).unwrap()).unwrap();
    let mut combined = value["nodes"].as_array().cloned().unwrap();
    for file in value["corpus_nodes"].as_array().unwrap() {
        let path = root().join(file.as_str().unwrap());
        let slice: Value = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
        for node in slice["nodes"].as_array().unwrap() {
            combined.push(normalize_node(node.clone()));
        }
    }
    value["nodes"] = Value::Array(combined);
    value
}

fn normalize_node(mut node: Value) -> Value {
    for key in ["lean_theorems", "rust_tests", "python_tests", "depends_on"] {
        if node.get(key).is_none() {
            node[key] = Value::Array(Vec::new());
        }
    }
    node
}

fn nodes(value: &Value) -> &Vec<Value> {
    value["nodes"].as_array().unwrap()
}

fn sha256(path: &std::path::Path) -> String {
    use std::io::Read;
    let mut file = std::fs::File::open(path).unwrap();
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes).unwrap();
    sha256_bytes(&bytes)
}

fn sha256_bytes(bytes: &[u8]) -> String {
    // A local SHA-256 keeps the DAG test free of extra crates.
    fn rotr(x: u32, n: u32) -> u32 {
        x.rotate_right(n)
    }
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut state = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let bit_len = (bytes.len() as u64) * 8;
    let mut data = bytes.to_vec();
    data.push(0x80);
    while (data.len() % 64) != 56 {
        data.push(0);
    }
    data.extend(bit_len.to_be_bytes());
    for chunk in data.chunks(64) {
        let mut w = [0_u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes(chunk[i * 4..i * 4 + 4].try_into().unwrap());
        }
        for i in 16..64 {
            let s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
            let s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let mut a = state;
        for i in 0..64 {
            let s1 = rotr(a[4], 6) ^ rotr(a[4], 11) ^ rotr(a[4], 25);
            let ch = (a[4] & a[5]) ^ (!a[4] & a[6]);
            let t1 = a[7].wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = rotr(a[0], 2) ^ rotr(a[0], 13) ^ rotr(a[0], 22);
            let maj = (a[0] & a[1]) ^ (a[0] & a[2]) ^ (a[1] & a[2]);
            let t2 = s0.wrapping_add(maj);
            a[7] = a[6];
            a[6] = a[5];
            a[5] = a[4];
            a[4] = a[3].wrapping_add(t1);
            a[3] = a[2];
            a[2] = a[1];
            a[1] = a[0];
            a[0] = t1.wrapping_add(t2);
        }
        for i in 0..8 {
            state[i] = state[i].wrapping_add(a[i]);
        }
    }
    state.iter().flat_map(|word| word.to_be_bytes()).map(|byte| format!("{byte:02x}")).collect()
}

#[test]
fn dag_ids_unique_and_edges_resolve() {
    let value = dag();
    let ids: Vec<&str> = nodes(&value).iter().map(|node| node["id"].as_str().unwrap()).collect();
    let set: BTreeSet<&str> = ids.iter().copied().collect();
    assert_eq!(ids.len(), set.len(), "duplicate node id");
    let mut expected = BTreeSet::new();
    for node in nodes(&value) {
        for dep in node["depends_on"].as_array().unwrap() {
            let dep = dep.as_str().unwrap();
            assert!(set.contains(dep), "{} depends on missing {dep}", node["id"]);
            expected.insert((dep.to_string(), node["id"].as_str().unwrap().to_string()));
        }
    }
    let mut actual = BTreeSet::new();
    for edge in value["edges"].as_array().unwrap() {
        let from = edge["from"].as_str().unwrap();
        let to = edge["to"].as_str().unwrap();
        assert!(set.contains(from) && set.contains(to), "{edge}");
        actual.insert((from.to_string(), to.to_string()));
    }
    assert_eq!(actual, expected, "edges and depends_on disagree");
}

#[test]
fn dag_is_acyclic() {
    let value = dag();
    let mut indeg: BTreeMap<String, usize> = nodes(&value).iter().map(|node| (node["id"].as_str().unwrap().to_string(), 0)).collect();
    let mut outgoing: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for edge in value["edges"].as_array().unwrap() {
        let from = edge["from"].as_str().unwrap().to_string();
        let to = edge["to"].as_str().unwrap().to_string();
        *indeg.get_mut(&to).unwrap() += 1;
        outgoing.entry(from).or_default().push(to);
    }
    let mut ready: Vec<String> = indeg.iter().filter(|(_, degree)| **degree == 0).map(|(id, _)| id.clone()).collect();
    let mut seen = 0;
    while let Some(id) = ready.pop() {
        seen += 1;
        for next in outgoing.get(&id).cloned().unwrap_or_default() {
            let degree = indeg.get_mut(&next).unwrap();
            *degree -= 1;
            if *degree == 0 {
                ready.push(next);
            }
        }
    }
    assert_eq!(seen, indeg.len(), "cycle in derivation DAG");
}

#[test]
fn dag_statuses_are_backed_by_evidence() {
    let value = dag();
    let allowed: BTreeSet<&str> = value["statuses"].as_object().unwrap().keys().map(|key| key.as_str()).collect();
    let mut counts: BTreeMap<String, u64> = BTreeMap::new();
    for node in nodes(&value) {
        let status = node["status"].as_str().unwrap();
        assert!(allowed.contains(status), "{}: {status}", node["id"]);
        *counts.entry(status.to_string()).or_default() += 1;
        let lean = node["lean_theorems"].as_array().unwrap().len();
        let rust = node["rust_tests"].as_array().unwrap().len();
        let python = node["python_tests"].as_array().unwrap().len();
        match status {
            "PROVED_LEAN" => {
                assert!(lean > 0, "{}", node["id"]);
                assert_eq!(node["lean_proof_status"], "elaborated", "{}", node["id"]);
                assert_eq!(receipt(node)["result"], "pass", "{}", node["id"]);
            }
            "TESTED_RUST" => {
                assert!(rust > 0, "{}", node["id"]);
                assert_eq!(receipt(node)["result"], "pass", "{}", node["id"]);
            }
            "TESTED_PYTHON" => {
                assert!(python > 0, "{}", node["id"]);
                assert_eq!(receipt(node)["result"], "pass", "{}", node["id"]);
            }
            "OPEN" | "PROSE_ONLY" => assert!(lean == 0 && rust == 0 && python == 0, "{}", node["id"]),
            "ARCHIVED_UNREPLAYED" => {
                assert!(lean == 0 && rust == 0 && python == 0, "{}", node["id"]);
                assert_eq!(receipt(node)["result"], "not_replayed", "{}", node["id"]);
            }
            other => panic!("unchecked status {other}"),
        }
    }
    let recorded: BTreeMap<String, u64> = value["counts"].as_object().unwrap().iter().map(|(key, item)| (key.clone(), item.as_u64().unwrap())).collect();
    assert_eq!(recorded, counts);
}

fn receipt(node: &Value) -> Value {
    let path = node["replay_receipt"].as_str().unwrap_or_else(|| panic!("{} has no receipt", node["id"]));
    let value: Value = serde_json::from_str(&std::fs::read_to_string(root().join(path)).unwrap()).unwrap();
    for key in ["input_sha256", "revision", "toolchain", "command", "result"] {
        assert!(value.get(key).is_some(), "{} receipt missing {key}", node["id"]);
    }
    value
}

#[test]
fn dag_lean_theorems_exist_in_sources() {
    let value = dag();
    let dir = root().join("lean4");
    let mut sources = String::new();
    for entry in walk(&dir) {
        if entry.extension().and_then(|ext| ext.to_str()) == Some("lean") {
            sources.push_str(&std::fs::read_to_string(&entry).unwrap().replace('\r', ""));
            sources.push('\n');
            assert!(!sources.contains("\nsorry"), "{} contains sorry", entry.display());
        }
    }
    for node in nodes(&value) {
        for theorem in node["lean_theorems"].as_array().unwrap() {
            let full = theorem.as_str().unwrap();
            let short = full.rsplit('.').next().unwrap();
            let found = sources.lines().any(|line| {
                let line = line.trim_start();
                (line.starts_with("theorem ") || line.starts_with("lemma ")) && line.split_whitespace().nth(1) == Some(short)
            });
            assert!(found, "{}: Lean declaration {short} not found", node["id"]);
        }
    }
}

#[test]
fn dag_rust_and_python_tests_exist() {
    let value = dag();
    let rust = std::fs::read_to_string(root().join("code/rust/tests/bqnf_checker.rs")).unwrap();
    let needs_python = nodes(&value)
        .iter()
        .any(|node| !node["python_tests"].as_array().unwrap().is_empty());
    let python = if needs_python {
        std::fs::read_to_string(root().join("code/python/test_replay_bqnf.py")).unwrap()
    } else {
        String::new()
    };
    for node in nodes(&value) {
        for test in node["rust_tests"].as_array().unwrap() {
            let name = test.as_str().unwrap();
            assert!(rust.contains(&format!("fn {name}(")), "{}: missing Rust test {name}", node["id"]);
        }
        for test in node["python_tests"].as_array().unwrap() {
            let name = test.as_str().unwrap();
            assert!(python.contains(&format!("def {name}(")), "{}: missing Python test {name}", node["id"]);
        }
    }
}

#[test]
fn ledger_lists_every_node_with_its_status() {
    let value = dag();
    let ledger = std::fs::read_to_string(root().join("atlas/atlas_claim_ledger.md")).unwrap();
    for node in nodes(&value) {
        let id = node["id"].as_str().unwrap();
        let row = ledger.lines().find(|line| line.starts_with(&format!("| {id} |"))).unwrap_or_else(|| panic!("{id} missing from ledger"));
        assert!(row.contains(&format!("`{}`", node["status"].as_str().unwrap())), "{id}: ledger status differs");
    }
}

#[test]
fn sum_agreement_is_not_derived_from_the_cochain_identity() {
    let value = dag();
    let node = nodes(&value).iter().find(|node| node["id"] == "bqnf.sum_update_agrees_with_recompute").unwrap();
    let deps: Vec<&str> = node["depends_on"].as_array().unwrap().iter().map(|item| item.as_str().unwrap()).collect();
    assert!(!deps.contains(&"bqnf.d1_d0"), "{deps:?}");
    assert!(!deps.iter().any(|dep| dep.starts_with("ext.bqnf")), "{deps:?}");
}

#[test]
fn contract_obligations_are_not_discharged_by_archive_or_slice_edges() {
    let value = dag();
    for id in ["bqnf.obligation.boundary_exactness", "bqnf.obligation.boundary_repair_soundness"] {
        let node = nodes(&value).iter().find(|node| node["id"] == id).unwrap();
        assert!(node["depends_on"].as_array().unwrap().is_empty(), "{id}");
        assert_eq!(node["status"], "OPEN");
        assert_eq!(node["contract"]["verification_status"], "absent");
    }
}

#[test]
fn replay_receipts_bind_the_pinned_inputs() {
    let value = dag();
    let lean: Value = serde_json::from_str(&std::fs::read_to_string(root().join("dag/derivations/bqnf/receipts/lean_build.json")).unwrap()).unwrap();
    for receipt in ["lean_build", "python_simulator", "rust_checker"] {
        let path = root().join(format!("dag/derivations/bqnf/receipts/{receipt}.json"));
        let content: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
        let inputs = content["input_sha256"].as_object().unwrap();
        assert!(!inputs.is_empty(), "{receipt}: no bound inputs");
        for (input, digest) in inputs {
            assert_eq!(digest.as_str().unwrap(), sha256(&root().join(input)), "{receipt}: {input}");
        }
    }
    assert_eq!(lean["result"], "pass");
    assert!(lean["revision"].as_str().unwrap().len() == 40);
    let frozen = nodes(&value).iter().find(|node| node["id"] == "evidence.frozen_python_rust_v1").unwrap();
    assert_eq!(frozen["status"], "ARCHIVED_UNREPLAYED");
    let python = nodes(&value).iter().find(|node| node["id"] == "bqnf.simulator_replay").unwrap();
    assert_ne!(frozen["replay_receipt"], python["replay_receipt"]);
}

#[test]
fn corpus_slices_stay_outside_the_index() {
    let index_path = root().join("dag/derivation_dag.json");
    let index_text = std::fs::read_to_string(&index_path).unwrap();
    let index_lines = index_text.lines().count();
    assert!(index_lines < 1000, "derivation_dag.json has {index_lines} lines");
    let index: Value = serde_json::from_str(&index_text).unwrap();
    let inlined: BTreeSet<&str> = index["nodes"].as_array().unwrap().iter().map(|node| node["id"].as_str().unwrap()).collect();
    let files = index["corpus_nodes"].as_array().unwrap();
    assert!(!files.is_empty());
    for file in files {
        let rel = file.as_str().unwrap();
        assert!(rel.starts_with("dag/derivations/corpus/") && rel.ends_with("/nodes.json"), "{rel}");
        let text = std::fs::read_to_string(root().join(rel)).unwrap();
        let lines = text.lines().count();
        assert!(lines < 1000, "{rel} has {lines} lines");
        let slice: Value = serde_json::from_str(&text).unwrap();
        for node in slice["nodes"].as_array().unwrap() {
            let id = node["id"].as_str().unwrap();
            assert!(!inlined.contains(id), "{id} is inlined and listed in {rel}");
        }
    }
}

fn walk(dir: &std::path::Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if path.is_dir() {
            if path.file_name().and_then(|name| name.to_str()) == Some(".lake") {
                continue;
            }
            files.extend(walk(&path));
        } else {
            files.push(path);
        }
    }
    files
}
