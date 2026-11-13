//! Constrained schema for the optional `evidence_class` field of derivation DAG nodes.
//!
//! The field says what the passing facets of a DERIVED node establish together. A node may
//! not promote itself by metadata alone: each class has witness conditions checked against
//! the node's artifacts and its Lean receipt, and a node that declares a class it does not
//! meet is refused.
//!
//! Classes:
//! - FORMALLY_CORRESPONDENT: the node's claim is the Lean statement itself. Witnesses: a Lean
//!   file, module and verified receipt for that file whose recorded source hash and
//!   direct-import hashes match the files on disk now; every listed theorem is in the
//!   receipt's dependency census; and no computational check.
//! - LEAN_ANCHORED_COMPUTATIONAL_CHECK: a Lean anchor holds the exact algebra a computational
//!   check relies on; the check's implementation is not shown correct in Lean. Witnesses: the
//!   same Lean receipt conditions, and at least one computational check that exists on disk.
//!
//! Check roles. Every entry of the node's check list (`artifacts.python_checks`, the field
//! name the DAG uses) is a computational check of the node's claim unless its exact path is
//! declared in CHECK_ROLES as something else. The default is computational wherever the file
//! lives, so moving a computation cannot promote a node.
//!
//! Execution binding. A computational check listed on a node is only REGISTERED.
//! `execute_computational_checks` runs each check on the current bytes and records
//! EXECUTED_AND_BOUND with the SHA-256 of the check and of the local sources it is built
//! from, taken before and after the run (a change during the run, or a non-zero exit,
//! refuses). `execution_binding_problems` compares a recorded binding with the bytes on disk.
//!
//! What a pass does not show: that the Lean statement says what the node's prose says.
//!
//! Differences from the Python module this replaces. A check is run by a caller-supplied
//! runner; the default runner knows only Rust check binaries and test targets under
//! `code/rust/checks/<crate>/` and refuses any other path (there is no Python interpreter to
//! hand a `.py` path to). The "local imports" of such a check are all non-binary sources of
//! its crate, the crate manifest, and the shared `common` crate: coarser than the Python
//! import scan, so a binding goes stale more often, never less.

use crate::pyjson::J;
use codex_check_common::sha256_hex;
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

pub const FORMALLY_CORRESPONDENT: &str = "FORMALLY_CORRESPONDENT";
pub const LEAN_ANCHORED_COMPUTATIONAL_CHECK: &str = "LEAN_ANCHORED_COMPUTATIONAL_CHECK";
pub const ALLOWED: [&str; 2] = [FORMALLY_CORRESPONDENT, LEAN_ANCHORED_COMPUTATIONAL_CHECK];
pub const COMPUTATIONAL: &str = "computational";
pub const DAG_META: &str = "dag_meta";
pub const LEAN_MUTATION: &str = "lean_mutation";
/// The DAG field that lists a node's checks.
pub const CHECKS_FIELD: &str = "python_checks";
/// Declared roles of the checks that are not a computation of a node's claim. Anything not
/// listed here is COMPUTATIONAL (fail closed). The two `.py` paths are the ones the DAG names
/// today; the `.rs` path is the port of the second. The port of the first lives in another
/// crate and has to be added here under its exact path when the DAG is rewired.
pub const CHECK_ROLES: [(&str, &str); 3] = [
    ("scripts/check_primitive_difference.py", DAG_META),
    ("tests/test_ftc_lean_mutations.py", LEAN_MUTATION),
    ("code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs", LEAN_MUTATION),
];
pub const REGISTERED: &str = "COMPUTATIONAL_CHECK_REGISTERED";
pub const EXECUTED_AND_BOUND: &str = "COMPUTATIONAL_CHECK_EXECUTED_AND_BOUND";
pub const CHECK_TIMEOUT_SECS: u64 = 900;

/// Python `repr` of a JSON value, used in the messages.
pub fn py_repr(v: &J) -> String {
    match v {
        J::Null => "None".into(),
        J::Bool(b) => if *b { "True" } else { "False" }.into(),
        J::Num(n) => n.clone(),
        J::Str(s) => {
            let quote = if s.contains('\'') && !s.contains('"') { '"' } else { '\'' };
            let mut out = String::from(quote);
            for c in s.chars() {
                match c {
                    '\\' => out.push_str("\\\\"),
                    '\n' => out.push_str("\\n"),
                    '\r' => out.push_str("\\r"),
                    '\t' => out.push_str("\\t"),
                    c if c == quote => {
                        out.push('\\');
                        out.push(c);
                    }
                    c if (c as u32) < 0x20 || c as u32 == 0x7f => out.push_str(&format!("\\x{:02x}", c as u32)),
                    c => out.push(c),
                }
            }
            out.push(quote);
            out
        }
        J::Arr(a) => format!("[{}]", a.iter().map(py_repr).collect::<Vec<_>>().join(", ")),
        J::Obj(o) => format!(
            "{{{}}}",
            o.iter().map(|(k, v)| format!("{}: {}", py_repr(&J::s(k.clone())), py_repr(v))).collect::<Vec<_>>().join(", ")
        ),
    }
}

/// Python `str`: a string as it is, anything else as its repr.
pub fn py_str(v: &J) -> String {
    match v {
        J::Str(s) => s.clone(),
        other => py_repr(other),
    }
}

fn truthy(v: &J) -> bool {
    match v {
        J::Null => false,
        J::Bool(b) => *b,
        J::Num(n) => n.parse::<f64>().map(|x| x != 0.0).unwrap_or(true),
        J::Str(s) => !s.is_empty(),
        J::Arr(a) => !a.is_empty(),
        J::Obj(o) => !o.is_empty(),
    }
}

fn str_list_repr(items: &[String]) -> String {
    py_repr(&J::Arr(items.iter().map(|s| J::s(s.clone())).collect()))
}

pub fn check_role(path: &J) -> &'static str {
    match path {
        J::Str(p) => CHECK_ROLES.iter().find(|(c, _)| c == p).map(|(_, r)| *r).unwrap_or(COMPUTATIONAL),
        _ => COMPUTATIONAL,
    }
}

/// The node's checks whose role is computational (a non-string entry appears as its repr).
pub fn computational_checks(node: &J) -> Vec<String> {
    node["artifacts"][CHECKS_FIELD]
        .as_arr()
        .unwrap_or(&[])
        .iter()
        .filter(|c| check_role(c) == COMPUTATIONAL)
        .map(py_str)
        .collect()
}

fn sha256_of(path: &Path) -> Option<String> {
    std::fs::read(path).ok().map(|b| sha256_hex(&b))
}

/// The reasons the node's declared evidence_class is not witnessed (empty if it is).
pub fn evidence_class_problems(node: &J, root: &Path) -> Vec<String> {
    let Some(cls) = node.get("evidence_class") else { return Vec::new() };
    let nid = node.get("id").map(py_str).unwrap_or_else(|| "?".into());
    let Some(cls) = cls.as_str().filter(|c| ALLOWED.contains(c)) else {
        let allowed: Vec<String> = ALLOWED.iter().map(|s| s.to_string()).collect();
        return vec![format!("{nid}: evidence_class {} is not one of {}", py_repr(cls), str_list_repr(&allowed))];
    };
    let mut problems = Vec::new();
    if node["bucket"].as_str() != Some("DERIVED") {
        problems.push(format!("{nid}: evidence_class is only for DERIVED nodes, not {}", py_repr(&node["bucket"])));
    }
    let art = &node["artifacts"];
    let (lean_file, module, receipt_rel) = (&art["lean_file"], &art["lean_module"], &art["receipt_json"]);
    let theorems: &[J] = art["lean_theorems"].as_arr().unwrap_or(&[]);
    if !(truthy(lean_file) && truthy(module) && truthy(receipt_rel)) {
        problems.push(format!("{nid}: {cls} needs lean_file, lean_module and receipt_json"));
    } else if theorems.is_empty() {
        problems.push(format!("{nid}: {cls} needs at least one Lean theorem"));
    } else {
        let (lean_file_s, receipt_s) = (py_str(lean_file), py_str(receipt_rel));
        let lean_path = root.join(&lean_file_s);
        if !lean_path.is_file() {
            problems.push(format!("{nid}: Lean file {lean_file_s} does not exist"));
        }
        let receipt_path = root.join(&receipt_s);
        if !receipt_path.is_file() {
            problems.push(format!("{nid}: receipt {receipt_s} does not exist"));
        } else {
            let parsed = std::fs::read_to_string(&receipt_path).map_err(|e| e.to_string()).and_then(|t| J::parse(&t));
            let receipt = match parsed {
                Ok(r) => r,
                Err(exc) => {
                    problems.push(format!("{nid}: receipt {receipt_s} is not JSON ({exc})"));
                    return problems;
                }
            };
            if receipt["verified"] != J::Bool(true) {
                problems.push(format!("{nid}: receipt {receipt_s} is not verified"));
            }
            if receipt["source"] != *lean_file {
                problems.push(format!(
                    "{nid}: receipt {receipt_s} is for {}, not {lean_file_s}",
                    py_repr(&receipt["source"])
                ));
            } else if lean_path.is_file() && receipt["source_sha256"].as_str().map(String::from) != sha256_of(&lean_path) {
                problems.push(format!(
                    "{nid}: receipt {receipt_s} source_sha256 does not match {lean_file_s} on disk (stale receipt)"
                ));
            }
            match receipt.get("direct_imports") {
                None => {}
                Some(J::Obj(imports)) => {
                    for (imp_rel, imp_sha) in imports {
                        let now = sha256_of(&root.join(imp_rel)).filter(|_| root.join(imp_rel).is_file());
                        if now.is_none() || now.as_deref() != imp_sha.as_str() {
                            problems.push(format!(
                                "{nid}: receipt {receipt_s} direct import {imp_rel} is missing or changed"
                            ));
                        }
                    }
                }
                Some(_) => problems.push(format!("{nid}: receipt {receipt_s} direct_imports is not an object")),
            }
            match receipt.get("dependencies") {
                Some(deps @ J::Obj(_)) => {
                    let missing: Vec<J> =
                        theorems.iter().filter(|t| !t.as_str().is_some_and(|name| deps.has(name))).cloned().collect();
                    if !missing.is_empty() {
                        problems.push(format!("{nid}: theorems not in the receipt census: {}", py_repr(&J::Arr(missing))));
                    }
                }
                _ => problems.push(format!("{nid}: receipt {receipt_s} has no dependency census")),
            }
        }
    }
    let comp = computational_checks(node);
    if cls == FORMALLY_CORRESPONDENT && !comp.is_empty() {
        problems.push(format!(
            "{nid}: FORMALLY_CORRESPONDENT but the claim rests on computational checks {}",
            str_list_repr(&comp)
        ));
    }
    if cls == LEAN_ANCHORED_COMPUTATIONAL_CHECK {
        if comp.is_empty() {
            problems.push(format!("{nid}: LEAN_ANCHORED_COMPUTATIONAL_CHECK needs a computational check script"));
        }
        for c in &comp {
            if !root.join(c).is_file() {
                problems.push(format!("{nid}: computational check {c} does not exist"));
            }
        }
    }
    problems
}

/// The node's evidence_class if witnessed, `None` if absent; an error otherwise.
pub fn validated_evidence_class(node: &J, root: &Path) -> Result<Option<String>, String> {
    let problems = evidence_class_problems(node, root);
    if !problems.is_empty() {
        return Err(problems.join("; "));
    }
    Ok(node.get("evidence_class").map(py_str))
}

/// `(crate directory, kind, target name)` for a check under `code/rust/checks/<crate>/`,
/// kind "bin" for `src/bin/<name>.rs` and "test" for `tests/<name>.rs`.
pub fn rust_check_target(check: &str) -> Option<(String, &'static str, String)> {
    let rest = check.strip_prefix("code/rust/checks/")?;
    let (krate, inner) = rest.split_once('/')?;
    let (kind, file) = if let Some(f) = inner.strip_prefix("src/bin/") {
        ("bin", f)
    } else if let Some(f) = inner.strip_prefix("tests/") {
        ("test", f)
    } else {
        return None;
    };
    let name = file.strip_suffix(".rs")?;
    if name.is_empty() || name.contains('/') || krate.is_empty() {
        return None;
    }
    Some((format!("code/rust/checks/{krate}"), kind, name.to_string()))
}

fn rs_files(root: &Path, rel_dir: &str, skip_dir: Option<&str>, out: &mut Vec<String>) {
    let Ok(rd) = std::fs::read_dir(root.join(rel_dir)) else { return };
    for item in rd.flatten() {
        let name = item.file_name().to_string_lossy().to_string();
        let rel = format!("{rel_dir}/{name}");
        if item.path().is_dir() {
            if skip_dir != Some(rel.as_str()) {
                rs_files(root, &rel, skip_dir, out);
            }
        } else if name.ends_with(".rs") {
            out.push(rel);
        }
    }
}

/// Local sources a Rust check is built from, sorted: its crate's manifest and non-binary
/// sources and the shared `common` crate. Empty for a path that is not such a check.
pub fn local_imports(check: &str, root: &Path) -> Vec<String> {
    let Some((krate, _, _)) = rust_check_target(check) else { return Vec::new() };
    let mut seen = Vec::new();
    rs_files(root, &format!("{krate}/src"), Some(&format!("{krate}/src/bin")), &mut seen);
    rs_files(root, "code/rust/checks/common/src", None, &mut seen);
    for manifest in [format!("{krate}/Cargo.toml"), "code/rust/checks/common/Cargo.toml".to_string()] {
        if root.join(&manifest).is_file() {
            seen.push(manifest);
        }
    }
    seen.retain(|rel| rel != check);
    seen.sort();
    seen.dedup();
    seen
}

fn bound_hashes(check: &str, root: &Path) -> Result<BTreeMap<String, String>, String> {
    let mut out = BTreeMap::new();
    for rel in std::iter::once(check.to_string()).chain(local_imports(check, root)) {
        let sha = sha256_of(&root.join(&rel)).ok_or_else(|| format!("{rel}: cannot be read"))?;
        out.insert(rel, sha);
    }
    Ok(out)
}

/// What a run of one check returned.
pub struct RunResult {
    pub exit_code: Option<i32>,
    pub stdout: String,
    pub stderr: String,
}

/// Runs one check (path relative to `root`) and reports its exit code and output.
pub type Runner<'a> = &'a dyn Fn(&str, &Path) -> Result<RunResult, String>;

/// Build and run a Rust check binary, or a Rust test target, with cargo (offline), from
/// `root`. Any other path is refused.
pub fn cargo_runner(check: &str, root: &Path) -> Result<RunResult, String> {
    let (krate, kind, name) = rust_check_target(check)
        .ok_or_else(|| format!("{check}: not a Rust check under code/rust/checks/<crate>/ (no runner for it)"))?;
    let manifest = root.join(&krate).join("Cargo.toml");
    let mut cmd = Command::new("cargo");
    if kind == "bin" {
        cmd.args(["run", "--offline", "--quiet", "--manifest-path"]).arg(&manifest).args(["--bin", &name]);
    } else {
        cmd.args(["test", "--offline", "--quiet", "--manifest-path"]).arg(&manifest).args(["--test", &name]);
    }
    cmd.current_dir(root);
    match crate::proc::run_capture(&mut cmd, Some(CHECK_TIMEOUT_SECS))? {
        Some(c) => Ok(RunResult { exit_code: c.code, stdout: c.stdout, stderr: c.stderr }),
        None => Err(format!("{check}: timed out after {CHECK_TIMEOUT_SECS} s")),
    }
}

fn tail(text: &str, n: usize) -> String {
    let chars: Vec<char> = text.chars().collect();
    chars[chars.len().saturating_sub(n)..].iter().collect()
}

/// Run each computational check of the node on the current bytes; an error on any failure.
/// `cache` keeps one record per check path across nodes.
pub fn execute_computational_checks(
    node: &J,
    root: &Path,
    mut cache: Option<&mut BTreeMap<String, J>>,
    runner: Runner,
) -> Result<Vec<J>, String> {
    let nid = node.get("id").map(py_str).unwrap_or_else(|| "?".into());
    let mut records = Vec::new();
    for check in computational_checks(node) {
        if let Some(rec) = cache.as_ref().and_then(|c| c.get(&check)) {
            records.push(rec.clone());
            continue;
        }
        if !root.join(&check).is_file() {
            return Err(format!("{nid}: computational check {check} does not exist"));
        }
        let before = bound_hashes(&check, root)?;
        let run = runner(&check, root)?;
        let after = bound_hashes(&check, root)?;
        if run.exit_code != Some(0) {
            let code = run.exit_code.map(|c| c.to_string()).unwrap_or_else(|| "none".into());
            return Err(format!(
                "{nid}: computational check {check} failed (exit {code}):\n{}\n{}",
                tail(&run.stdout, 2000),
                tail(&run.stderr, 2000)
            ));
        }
        if before != after {
            return Err(format!("{nid}: {check} or its imports changed during execution"));
        }
        let imports =
            J::Obj(before.iter().filter(|(k, _)| **k != check).map(|(k, v)| (k.clone(), J::s(v.clone()))).collect());
        let rec = crate::jobj! {
            "check" => &check, "status" => EXECUTED_AND_BOUND, "exit_code" => 0,
            "sha256" => &before[&check], "local_imports" => imports,
        };
        if let Some(c) = cache.as_mut() {
            c.insert(check.clone(), rec.clone());
        }
        records.push(rec);
    }
    Ok(records)
}

/// Reasons a recorded execution binding no longer matches the bytes on disk (empty if it does).
pub fn execution_binding_problems(records: &[J], root: &Path) -> Vec<String> {
    let mut problems = Vec::new();
    for rec in records {
        let check = match (&rec["status"], &rec["check"]) {
            (J::Str(status), J::Str(check)) if status == EXECUTED_AND_BOUND => check.clone(),
            _ => {
                problems.push(format!("{}: not an executed binding", py_repr(&rec["check"])));
                continue;
            }
        };
        if !root.join(&check).is_file() {
            problems.push(format!("{check}: no longer exists"));
            continue;
        }
        let mut recorded: BTreeMap<String, Option<String>> = BTreeMap::new();
        recorded.insert(check.clone(), rec["sha256"].as_str().map(String::from));
        for (k, v) in rec["local_imports"].as_obj().unwrap_or(&[]) {
            recorded.insert(k.clone(), v.as_str().map(String::from));
        }
        let current: BTreeMap<String, Option<String>> = match bound_hashes(&check, root) {
            Ok(m) => m.into_iter().map(|(k, v)| (k, Some(v))).collect(),
            Err(e) => {
                problems.push(format!("{check}: {e}"));
                continue;
            }
        };
        if recorded != current {
            let mut changed: Vec<&String> =
                recorded.keys().chain(current.keys()).filter(|k| recorded.get(*k) != current.get(*k)).collect();
            changed.sort();
            changed.dedup();
            let changed: Vec<String> = changed.into_iter().cloned().collect();
            problems.push(format!("{check}: changed since it was executed ({})", str_list_repr(&changed)));
        }
    }
    problems
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lean_mutation::TempDir;

    fn write(root: &Path, rel: &str, text: &str) {
        let p = root.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    }

    fn fixture() -> (TempDir, J) {
        let tmp = TempDir::new("evidence");
        let root = tmp.path();
        write(root, "lean4/A.lean", "theorem t : True := trivial\n");
        write(root, "lean4/B.lean", "-- import\n");
        write(root, "code/rust/checks/k/src/bin/c.rs", "fn main() {}\n");
        write(root, "code/rust/checks/k/src/lib.rs", "// lib\n");
        write(root, "code/rust/checks/k/Cargo.toml", "[package]\n");
        let receipt = crate::jobj! {
            "verified" => true, "source" => "lean4/A.lean",
            "source_sha256" => sha256_of(&root.join("lean4/A.lean")).unwrap(),
            "direct_imports" => crate::jobj! { "lean4/B.lean" => sha256_of(&root.join("lean4/B.lean")).unwrap() },
            "dependencies" => crate::jobj! { "A.t" => Vec::<String>::new() },
        };
        write(root, "docs/a.json", &receipt.dumps(None, false));
        let node = crate::jobj! {
            "id" => "DER-1", "bucket" => "DERIVED", "evidence_class" => LEAN_ANCHORED_COMPUTATIONAL_CHECK,
            "artifacts" => crate::jobj! {
                "lean_file" => "lean4/A.lean", "lean_module" => "A", "receipt_json" => "docs/a.json",
                "lean_theorems" => vec!["A.t"],
                CHECKS_FIELD => vec!["code/rust/checks/k/src/bin/c.rs", "scripts/check_primitive_difference.py"],
            },
        };
        (tmp, node)
    }

    fn ok_runner(_: &str, _: &Path) -> Result<RunResult, String> {
        Ok(RunResult { exit_code: Some(0), stdout: String::new(), stderr: String::new() })
    }

    #[test]
    fn witnessed_class_passes_and_absent_class_is_none() {
        let (tmp, node) = fixture();
        assert_eq!(evidence_class_problems(&node, tmp.path()), Vec::<String>::new());
        assert_eq!(validated_evidence_class(&node, tmp.path()).unwrap().as_deref(), Some(LEAN_ANCHORED_COMPUTATIONAL_CHECK));
        assert_eq!(validated_evidence_class(&crate::jobj! { "id" => "X" }, tmp.path()).unwrap(), None);
    }

    #[test]
    fn unknown_class_wrong_bucket_stale_receipt_and_missing_theorem_are_refused() {
        let (tmp, node) = fixture();
        let mut n = node.clone();
        n.set("evidence_class", "PROVED");
        assert_eq!(
            evidence_class_problems(&n, tmp.path()),
            vec!["DER-1: evidence_class 'PROVED' is not one of ['FORMALLY_CORRESPONDENT', 'LEAN_ANCHORED_COMPUTATIONAL_CHECK']"]
        );
        let mut n = node.clone();
        n.set("bucket", "OWED");
        assert!(evidence_class_problems(&n, tmp.path())[0].contains("only for DERIVED nodes, not 'OWED'"));
        let mut n = node.clone();
        n.get_mut("artifacts").unwrap().set("lean_theorems", vec!["A.t", "A.missing"]);
        assert!(evidence_class_problems(&n, tmp.path())[0].ends_with("theorems not in the receipt census: ['A.missing']"));
        write(tmp.path(), "lean4/B.lean", "-- changed\n");
        assert!(evidence_class_problems(&node, tmp.path())[0].contains("direct import lean4/B.lean is missing or changed"));
        write(tmp.path(), "lean4/A.lean", "theorem t : True := by trivial\n");
        assert!(evidence_class_problems(&node, tmp.path())[0].contains("stale receipt"));
    }

    #[test]
    fn formal_class_refuses_a_computational_check_and_anchored_class_needs_one() {
        let (tmp, node) = fixture();
        let mut n = node.clone();
        n.set("evidence_class", FORMALLY_CORRESPONDENT);
        assert!(evidence_class_problems(&n, tmp.path())[0].contains("rests on computational checks ['code/rust/checks/k/src/bin/c.rs']"));
        let mut n = node.clone();
        n.get_mut("artifacts").unwrap().set(CHECKS_FIELD, vec!["scripts/check_primitive_difference.py"]);
        assert!(evidence_class_problems(&n, tmp.path())[0].contains("needs a computational check script"));
        n.set("evidence_class", FORMALLY_CORRESPONDENT);
        assert_eq!(evidence_class_problems(&n, tmp.path()), Vec::<String>::new());
    }

    #[test]
    fn execution_binds_hashes_and_goes_stale_when_a_source_changes() {
        let (tmp, node) = fixture();
        let mut cache = BTreeMap::new();
        let records = execute_computational_checks(&node, tmp.path(), Some(&mut cache), &ok_runner).unwrap();
        assert_eq!(records.len(), 1);
        assert_eq!(records[0]["status"].as_str(), Some(EXECUTED_AND_BOUND));
        let imports: Vec<&str> = records[0]["local_imports"].as_obj().unwrap().iter().map(|(k, _)| k.as_str()).collect();
        assert_eq!(imports, ["code/rust/checks/k/Cargo.toml", "code/rust/checks/k/src/lib.rs"]);
        assert!(cache.contains_key("code/rust/checks/k/src/bin/c.rs"));
        assert_eq!(execution_binding_problems(&records, tmp.path()), Vec::<String>::new());
        write(tmp.path(), "code/rust/checks/k/src/lib.rs", "// edited\n");
        assert_eq!(
            execution_binding_problems(&records, tmp.path()),
            vec!["code/rust/checks/k/src/bin/c.rs: changed since it was executed (['code/rust/checks/k/src/lib.rs'])"]
        );
        assert_eq!(execution_binding_problems(&[crate::jobj! { "check" => "x", "status" => REGISTERED }], tmp.path()), vec!["'x': not an executed binding"]);
    }

    #[test]
    fn failing_run_change_during_run_and_unrunnable_path_are_refused() {
        let (tmp, node) = fixture();
        let fail = |_: &str, _: &Path| Ok(RunResult { exit_code: Some(1), stdout: "out".into(), stderr: "err".into() });
        assert!(execute_computational_checks(&node, tmp.path(), None, &fail).unwrap_err().contains("failed (exit 1)"));
        let root = tmp.path().to_path_buf();
        let edits = move |_: &str, _: &Path| {
            write(&root, "code/rust/checks/k/src/lib.rs", "// edited during the run\n");
            ok_runner("", Path::new(""))
        };
        assert!(execute_computational_checks(&node, tmp.path(), None, &edits).unwrap_err().contains("changed during execution"));
        assert!(cargo_runner("scripts/check_x.py", tmp.path()).is_err());
        assert_eq!(rust_check_target("code/rust/checks/k/tests/t.rs"), Some(("code/rust/checks/k".into(), "test", "t".into())));
    }
}
