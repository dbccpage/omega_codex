//! Replay pinned existing proofs in isolated scratch directories. Never edits
//! either repository's proof sources or historical receipts; never deletes files.
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::{SystemTime, UNIX_EPOCH},
};

const REVIEW: &str = "dag/derivations/archive_review/volume_i";

fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
fn text_hash(bytes: &[u8]) -> String {
    hash(
        String::from_utf8_lossy(bytes)
            .replace("\r\n", "\n")
            .as_bytes(),
    )
}
fn write(p: &Path, bytes: impl AsRef<[u8]>) {
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(p)
        .unwrap_or_else(|e| panic!("refusing to replace replay artifact {}: {e}", p.display()))
        .write_all(bytes.as_ref())
        .unwrap();
}
fn run(program: &str, args: &[&str], cwd: &Path, lean_path: Option<&Path>) -> Output {
    let mut cmd = Command::new(program);
    cmd.args(args).current_dir(cwd);
    if let Some(p) = lean_path {
        cmd.env("LEAN_PATH", p);
    }
    cmd.output()
        .unwrap_or_else(|e| panic!("cannot run {program}: {e}"))
}
fn combined(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}
fn success(o: &Output, label: &str) {
    assert!(o.status.success(), "{label} failed:\n{}", combined(o));
}
fn census(text: &str, expected: &[String], allowed: &[&str]) -> Value {
    let mut found = serde_json::Map::new();
    for name in expected {
        let begin = format!("V1_BEGIN {name}\n");
        let end = format!("V1_END {name}");
        let after = text
            .split_once(&begin)
            .unwrap_or_else(|| panic!("missing census start: {name}"))
            .1;
        let body = after
            .split_once(&end)
            .unwrap_or_else(|| panic!("missing census end: {name}"))
            .0
            .trim();
        let marker = format!("'{name}'");
        let (ty, audit) = body
            .rsplit_once(&marker)
            .unwrap_or_else(|| panic!("missing axiom output: {name}"));
        let axioms: Vec<&str> = if audit.contains("does not depend on any axioms") {
            vec![]
        } else {
            let list = audit.split_once('[').unwrap().1.split_once(']').unwrap().0;
            list.split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .collect()
        };
        for axiom in &axioms {
            assert!(allowed.contains(axiom), "{name}: unexpected axiom {axiom}");
        }
        found.insert(name.clone(), json!({"type":ty.trim(), "axioms":axioms}));
    }
    Value::Object(found)
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    let omega = PathBuf::from(
        std::env::args()
            .nth(1)
            .expect("usage: volume_i_audit ABSOLUTE_OMEGA_CHECKOUT"),
    );
    let plan: Value =
        serde_json::from_slice(&fs::read(root.join(REVIEW).join("replay_plan.json")).unwrap())
            .unwrap();
    let pin = plan["omega_commit"].as_str().unwrap();
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let scratch = root
        .join(".lake/volume_i_audit")
        .join(format!("{now}-{}", std::process::id()));
    let target = scratch.join("omega");
    let source = scratch.join("source");
    // A failed or repeated run must never replace historical output.
    let reports = root
        .join(REVIEW)
        .join("evidence/replays")
        .join(format!("{now}-{}", std::process::id()));
    fs::create_dir_all(reports.parent().unwrap()).unwrap();
    fs::create_dir(&reports).expect("replay run directory already exists");
    fs::create_dir_all(scratch.parent().unwrap()).unwrap();
    fs::create_dir(&scratch).expect("scratch run directory already exists");
    fs::create_dir_all(&target).unwrap();
    fs::create_dir_all(&source).unwrap();
    let omega_version = format!("+{}", plan["omega_toolchain"].as_str().unwrap());
    let source_version = format!("+{}", plan["source_toolchain"].as_str().unwrap());
    let mut steps = Vec::new();
    let mut source_hashes = serde_json::Map::new();
    let mut omega_hashes = serde_json::Map::new();

    for m in plan["omega_modules"].as_array().unwrap() {
        let p = m["path"].as_str().unwrap();
        let spec = format!("{pin}:{p}");
        let o = run("git", &["show", &spec], &omega, None);
        success(&o, p);
        assert_eq!(
            hash(&o.stdout),
            m["sha256"].as_str().unwrap(),
            "pinned source changed: {p}"
        );
        let relative = p.strip_prefix("lean4/").unwrap();
        write(&target.join(relative), &o.stdout);
        omega_hashes.insert(p.into(), json!(hash(&o.stdout)));
        let object = relative.replace(".lean", ".olean");
        let args = [&omega_version, "-R", ".", "-o", &object, relative];
        let built = run("lean", &args, &target, Some(&target));
        write(
            &reports.join(format!("build_{}.txt", m["module"].as_str().unwrap())),
            combined(&built),
        );
        success(&built, p);
        steps.push(json!({"kind":"omega_module", "path":p, "exit_code":0}));
        println!("checked {p}");
    }

    for f in plan["source_lean_files"].as_array().unwrap() {
        let name = f["name"].as_str().unwrap();
        let p = root
            .join(plan["source_directory"].as_str().unwrap())
            .join("lean4")
            .join(name);
        let bytes = fs::read(&p).unwrap();
        assert_eq!(
            hash(&bytes),
            f["sha256"].as_str().unwrap(),
            "published source changed: {name}"
        );
        source_hashes.insert(name.into(), json!(hash(&bytes)));
        write(&source.join(name), &bytes);
    }
    let built = run("lake", &[&source_version, "build"], &source, None);
    write(&reports.join("source_build.txt"), combined(&built));
    success(&built, "archived Volume I copied build");
    steps.push(json!({"kind":"source_package", "exit_code":0}));
    println!("checked archived Volume I in scratch");

    let source_lib = source.join("b/lib/lean");
    let mut censuses = serde_json::Map::new();
    let mut input_hashes = serde_json::Map::new();
    for (label, dir, version, lean_path) in [
        ("omega", &target, &omega_version, &target),
        ("source", &source, &source_version, &source_lib),
    ] {
        let input = plan["census_files"][label].as_str().unwrap();
        let bytes = fs::read(root.join(input)).unwrap();
        input_hashes.insert(input.into(), json!(text_hash(&bytes)));
        write(&dir.join("Census.lean"), bytes);
        let o = run("lean", &[version, "Census.lean"], dir, Some(lean_path));
        write(&reports.join(format!("{label}_census.txt")), combined(&o));
        success(&o, label);
        let names: Vec<String> = if label == "omega" {
            plan["omega_theorems"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v["name"].as_str().unwrap().into())
                .collect()
        } else {
            plan["source_declarations"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap().into())
                .collect()
        };
        let text = String::from_utf8(o.stdout).unwrap().replace("\r\n", "\n");
        let allowed = if label == "omega" {
            vec!["propext", "Quot.sound"]
        } else {
            vec!["propext", "Quot.sound", "Classical.choice"]
        };
        censuses.insert(label.into(), census(&text, &names, &allowed));
    }

    let reuse_path = plan["census_files"]["reuse"].as_str().unwrap();
    let reuse = fs::read(root.join(reuse_path)).unwrap();
    input_hashes.insert(reuse_path.into(), json!(text_hash(&reuse)));
    write(&target.join("Reuse.lean"), reuse);
    let reuse_result = run(
        "lean",
        &[&omega_version, "Reuse.lean"],
        &target,
        Some(&target),
    );
    write(&reports.join("reuse_examples.txt"), combined(&reuse_result));
    success(&reuse_result, "existing-proof reuse examples");
    steps.push(json!({"kind":"existing_proof_applications", "exit_code":0}));

    let oracle_path = plan["census_files"]["oracle"].as_str().unwrap();
    let oracle = fs::read(root.join(oracle_path)).unwrap();
    input_hashes.insert(oracle_path.into(), json!(text_hash(&oracle)));
    write(&target.join("Oracle.lean"), oracle);
    let o = run(
        "lean",
        &[&omega_version, "Oracle.lean"],
        &target,
        Some(&target),
    );
    write(&reports.join("omega_oracle_stderr.txt"), &o.stderr);
    success(&o, "Omega finite evaluation");
    let lean_csv = String::from_utf8(o.stdout).unwrap().replace("\r\n", "\n");
    let rust_csv = lggr_derivations::volume_i::lean_comparison_csv();
    assert_eq!(
        lean_csv, rust_csv,
        "independent Rust differs from evaluated Omega definitions"
    );
    assert_eq!(lean_csv.lines().count(), 585);
    write(&reports.join("omega_rust_counts.csv"), &lean_csv);
    let tool_version = |pin: &str| {
        let o = run("lean", &[pin, "--version"], &root, None);
        success(&o, "Lean version");
        String::from_utf8(o.stdout).unwrap().trim().to_string()
    };
    for p in [
        "code/rust/src/volume_i.rs",
        "code/rust/src/bin/volume_i_audit.rs",
    ] {
        input_hashes.insert(p.into(), json!(text_hash(&fs::read(root.join(p)).unwrap())));
    }
    let receipt = json!({
        "schema_version":1, "completed_unix_seconds":now,
        "source_commit":plan["source_commit"], "omega_commit":pin,
        "source_toolchain":tool_version(&source_version), "omega_toolchain":tool_version(&omega_version),
        "plan_sha256":text_hash(&fs::read(root.join(REVIEW).join("replay_plan.json")).unwrap()),
        "audit_inputs_hash_mode":"UTF-8 with CRLF normalized to LF; published/source Git blobs use raw bytes",
        "audit_inputs":input_hashes, "omega_source_sha256":omega_hashes,
        "published_lean_sha256":source_hashes, "steps":steps, "declarations":censuses,
        "finite_comparison":{"sample_lengths":[0,1,2,3],"samples":585,"fields_per_sample":9,
            "csv_sha256":hash(lean_csv.as_bytes()),"exact_match":true},
        "scope":"Existing source proofs re-elaborated; types and axioms recorded. Finite output comparison is bounded. No theorem transport between legacy and Omega types, no real-analysis proof, empirical validation, destination import or deletion certified.",
        "deletion_eligible":false
    });
    write(
        &reports.join("replay_receipt.json"),
        serde_json::to_string_pretty(&receipt).unwrap() + "\n",
    );
    println!("Receipt: {}", reports.join("replay_receipt.json").display());
    println!("PASS: {} Omega declarations, {} source declarations, 585 exact Lean/Rust sample comparisons",
        plan["omega_theorems"].as_array().unwrap().len(), plan["source_declarations"].as_array().unwrap().len());
}

#[cfg(test)]
mod custody_tests {
    use super::*;

    #[test]
    fn existing_replay_artifact_is_never_replaced() {
        let dir = std::env::temp_dir().join(format!(
            "lggr-audit-custody-{}-{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let receipt = dir.join("receipt.json");
        write(&receipt, b"original evidence");
        let attempted = std::panic::catch_unwind(|| write(&receipt, b"replacement"));
        assert!(attempted.is_err());
        assert_eq!(fs::read(&receipt).unwrap(), b"original evidence");
        fs::remove_file(receipt).unwrap();
        fs::remove_dir(dir).unwrap();
    }
}
