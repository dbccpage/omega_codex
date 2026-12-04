//! Execution evidence for environment-gated checks (the real-Lean mutation suites).
//!
//! A Rust test that begins with `if std::env::var("OMEGA_TEST_LEAN_MUTATIONS") != Ok("1") { return }`
//! passes when the variable is unset: nothing was compiled by Lean and the run still looks
//! green. File presence and a zero exit code therefore say nothing about whether its mutants
//! were compiled.
//!
//! This module keeps four states apart:
//!   * the check file is present;
//!   * the check is gated by an environment variable ([`gate_env`]), so an ungated run skips it;
//!   * a receipt records one gated run: command, environment, commit, Lean and rustc versions,
//!     tests run, skipped, failures and errors, bound to the SHA-256 of the check, the node's
//!     Lean source and the node's Lean receipt;
//!   * the receipt is current and clean ([`VERIFIED`]): the bound bytes match, at least one
//!     test ran, none was skipped, none failed.
//!
//! The bound bytes are the check, the Lean source and Lean receipt of every owner node, and
//! every repository Lean source in the transitive import closure of the owner's module. A
//! change to an imported theorem therefore makes the receipt stale even when the suite and the
//! node's own module are unchanged. The bytes of the test harness the check links against
//! (this crate's library) are normally not bound. The three current F2 replays additionally
//! bind their explicit current input manifests, every declared input, and this recorder and
//! its binary entry point. A malformed current manifest prevents recording or validation.
//!
//! A receipt is a self-reported attestation: the recorder ran the suite and wrote the counts.
//! The reader validates it strictly (every field present with its type, owners, command, gate,
//! toolchain, a 40-hex commit with a clean worktree for the bound files and, where the commit
//! is in the local history, the bound bytes at that commit) and labels the result
//! `attestation: SELF_REPORTED_RECEIPT`. Only `replay` re-runs the suite and compares; its
//! result is labelled `INDEPENDENTLY_REPLAYED` and is not written anywhere.
//!
//! Differences from the Python original (`scripts/gated_execution.py`), which this replaces:
//! a check is a `.rs` integration test, not a `unittest` module; the gate is read from the
//! `OMEGA_TEST_...` names its code and harness read; the command is `cargo test --test <stem>`; counts come
//! from libtest's `test result:` line plus printed lines that begin with `skip`; the schema is `/2`
//! with `rustc_version` in place of `python_version`. Receipts of schema `/1` attest runs of the
//! Python suites the Rust checks replaced. They are still read, with the `/1` rules (fields,
//! `python3 -m unittest` command, Python version), against the Python suite the port mapping
//! names; one that is valid, clean and bound to current Lean bytes is reported as
//! `GATED_RECEIPT_RECORDED_UNDER_PYTHON` ("recorded under Python, not yet re-recorded in
//! Rust"), never as a run of the Rust check. Once the Python suite is no longer in the
//! repository its recorded bytes are read at the recorded commit. New receipts are `/2`.
//!
//! Usage (needs `lean` on PATH and `lake build` done for the record and replay commands):
//!   gated_execution record <check.rs>
//!   gated_execution record-current <check.rs>  # retain the original receipt
//!   gated_execution record-all [--jobs 4] [--only-missing]
//!   gated_execution status [--node DER-n]
//!   gated_execution check      # exit 1 unless every receipt is current
//!   gated_execution replay <check.rs>

use crate::pyjson::{Style, J};
use crate::select_checks::{lex_rust, Piece, Repo};
use codex_check_common::{current_lean_source, sha256_hex};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub const RECEIPT_DIR: &str = "dag/derivations/integration/verification/evidence/gated_execution_receipts";
pub const RECEIPT_SCHEMA: &str = "omega_codex.gated_execution_receipt/2";
/// Key of a node's `artifacts` that lists its checks.
pub const CHECKS_KEY: &str = "rust_checks";

pub const UNGATED: &str = "UNGATED";
pub const NO_RECEIPT: &str = "GATED_NO_RECEIPT";
pub const STALE: &str = "GATED_RECEIPT_STALE";
pub const SKIPPED: &str = "GATED_RECEIPT_SKIPPED";
pub const FAILED: &str = "GATED_RECEIPT_FAILED";
pub const MALFORMED: &str = "GATED_RECEIPT_MALFORMED";
pub const VERIFIED: &str = "MUTATION_EXECUTION_VERIFIED";

pub const SELF_REPORTED: &str = "SELF_REPORTED_RECEIPT";
pub const REPLAYED: &str = "INDEPENDENTLY_REPLAYED";

/// Prefix an environment variable must have to count as a gate.
pub const GATE_PREFIX: &str = "OMEGA_TEST_";
/// Seconds a gated run may take before it is killed.
pub const RUN_TIMEOUT_SECS: u64 = 3600;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FieldType {
    Str,
    List,
    Dict,
    Bool,
    Int,
}

impl FieldType {
    fn name(self) -> &'static str {
        match self {
            FieldType::Str => "str",
            FieldType::List => "list",
            FieldType::Dict => "dict",
            FieldType::Bool => "bool",
            FieldType::Int => "int",
        }
    }
    fn holds(self, v: &Value) -> bool {
        match self {
            FieldType::Str => v.is_string(),
            FieldType::List => v.is_array(),
            FieldType::Dict => v.is_object(),
            FieldType::Bool => v.is_boolean(),
            FieldType::Int => v.is_i64() || v.is_u64(),
        }
    }
}

/// Field -> type of a receipt written by [`build_receipt`], in the order written. A receipt
/// with a missing, extra or mistyped field is refused.
pub const RECEIPT_FIELDS: &[(&str, FieldType)] = &[
    ("schema", FieldType::Str),
    ("check", FieldType::Str),
    ("nodes", FieldType::List),
    ("command", FieldType::List),
    ("environment", FieldType::Dict),
    ("commit", FieldType::Str),
    ("worktree_clean_for_bound_files", FieldType::Bool),
    ("lean_version", FieldType::Str),
    ("rustc_version", FieldType::Str),
    ("platform", FieldType::Str),
    ("recorded_at", FieldType::Str),
    ("exit_code", FieldType::Int),
    ("tests_run", FieldType::Int),
    ("failures", FieldType::Int),
    ("errors", FieldType::Int),
    ("skipped", FieldType::Int),
    ("result", FieldType::Str),
    ("bound_sha256", FieldType::Dict),
    ("scope", FieldType::Str),
];

const SCOPE: &str = "One execution of the gated test target with its gate set. It establishes that \
the listed tests ran on the bound bytes; it does not re-run on later bytes.";

fn is_hex(s: &str, n: usize) -> bool {
    s.len() == n && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn sha256_path(path: &Path) -> Option<String> {
    std::fs::read(path).ok().map(|b| sha256_hex(&b))
}

fn posix(p: &Path) -> String {
    p.to_string_lossy().replace('\\', "/")
}

/// The gate names (`OMEGA_TEST_...`) that the code of one Rust source reads: string literals
/// passed to `var(` (as in `std::env::var("NAME")`) or bound as a `&str` constant
/// (`const GATE: &str = "NAME"`). Comments and the insides of other literals do not count.
pub fn gate_names(text: &str) -> BTreeSet<String> {
    let pieces = lex_rust(text);
    let mut out = BTreeSet::new();
    for (i, piece) in pieces.iter().enumerate() {
        let Piece::Str(name) = piece else { continue };
        let shape = name.len() > GATE_PREFIX.len()
            && name.starts_with(GATE_PREFIX)
            && name.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_');
        let before: String = match i.checked_sub(1).map(|j| &pieces[j]) {
            Some(Piece::Code(c)) => c.chars().filter(|c| !c.is_whitespace()).collect(),
            _ => String::new(),
        };
        if shape && (before.ends_with("var(") || before.ends_with("str=")) {
            out.insert(name.clone());
        }
    }
    out
}

/// Environment variables that a check needs set to run instead of skipping: the gate names
/// ([`gate_names`]) of the check file and of the Rust modules it reaches by module references
/// (its own crate's and those of path dependencies, so a gate read by a shared test harness is
/// found; crate roots are not entered). Empty for a missing file or one that is not `.rs`.
pub fn gate_env(check: &str, root: &Path) -> Vec<String> {
    let path = root.join(check);
    if !path.is_file() || path.extension().and_then(|e| e.to_str()) != Some("rs") {
        return Vec::new();
    }
    let mut repo = Repo::modules_only(root);
    let mut out = BTreeSet::new();
    for file in repo.rs_module_closure(check) {
        out.extend(gate_names(&repo.read(&file)));
    }
    out.into_iter().collect()
}

fn stem(check: &str) -> String {
    Path::new(check).file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()
}

pub fn receipt_path(check: &str, root: &Path) -> PathBuf {
    let current = current_receipt_path(check, root);
    if current.exists() {
        current
    } else {
        root.join(RECEIPT_DIR).join(format!("{}.json", stem(check)))
    }
}

const CURRENT_RECEIPT_EDITION: u8 = 21;

fn new_current_receipt_path(check: &str, root: &Path) -> PathBuf {
    root.join(RECEIPT_DIR).join("current").join(format!("v{CURRENT_RECEIPT_EDITION}")).join(format!("{}.json", stem(check)))
}

const F2_SOURCE_EDITIONS: &[(&str, u8, &str)] = &[
    ("code/rust/checks/checks_g09/tests/test_f2_fundamental_calculus.rs", 20, "f2_fundamental_calculus"),
    ("code/rust/checks/checks_g09/tests/test_f2_dyadic_schedules.rs", 20, "f2_dyadic_schedules"),
    ("code/rust/checks/checks_g07/tests/test_f2_score_bounds.rs", 21, "f2_score_bounds"),
];

/// Receipt names use the test filename. Reserve each F2 name for its registered suite and
/// run it on the canonical check path so its source manifest and owner checks also apply.
fn recording_target<'a>(check: &'a str, root: &Path, current_requested: bool) -> Result<(&'a str, PathBuf), String> {
    let path = Path::new(check);
    if let Some(&(registered, _, _)) = F2_SOURCE_EDITIONS.iter()
        .find(|(registered, _, _)| Path::new(registered).file_name() == path.file_name())
    {
        let relative = path.strip_prefix(root).unwrap_or(path);
        let components = relative.components().filter(|part| *part != std::path::Component::CurDir);
        if !components.eq(Path::new(registered).components()) {
            return Err(format!("{check}: this F2 receipt name belongs to {registered}"));
        }
        return Ok((registered, new_current_receipt_path(registered, root)));
    }
    let target = if current_requested { new_current_receipt_path(check, root) } else { receipt_path(check, root) };
    Ok((check, target))
}

fn current_receipt_path(check: &str, root: &Path) -> PathBuf {
    let current = root.join(RECEIPT_DIR).join("current");
    let filename = format!("{}.json", stem(check));
    (2..=CURRENT_RECEIPT_EDITION)
        .rev()
        .map(|edition| current.join(format!("v{edition}")).join(&filename))
        .find(|path| path.is_file())
        .unwrap_or_else(|| current.join(filename))
}

fn node_checks(node: &Value) -> Vec<&str> {
    node["artifacts"][CHECKS_KEY]
        .as_array()
        .map(|a| a.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default()
}

/// The nodes whose artifacts list `check`.
pub fn owners(check: &str, nodes: &[Value]) -> Vec<Value> {
    nodes.iter().filter(|n| node_checks(n).contains(&check)).cloned().collect()
}

fn is_lean_name(name: &str) -> bool {
    let mut cs = name.chars();
    match cs.next() {
        Some(c) if c.is_alphabetic() || c == '_' => {}
        _ => return false,
    }
    cs.all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == '\'')
}

/// The module names after `import` on each import line: optional `public`, `meta` before the
/// keyword and `all` after it, the rest up to a `--` comment, split on white space; words that
/// are not Lean names are dropped.
pub fn lean_imports(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in text.split('\n') {
        let line = line.strip_suffix('\r').unwrap_or(line);
        let mut rest = line.trim_start_matches([' ', '\t']);
        let blank = |s: &str| s.starts_with([' ', '\t']);
        for modifier in ["public", "meta"] {
            if let Some(r) = rest.strip_prefix(modifier) {
                if blank(r) {
                    rest = r.trim_start_matches([' ', '\t']);
                }
            }
        }
        let Some(r) = rest.strip_prefix("import") else { continue };
        if !blank(r) {
            continue;
        }
        let mut r = r.trim_start_matches([' ', '\t']);
        if let Some(a) = r.strip_prefix("all") {
            if blank(a) {
                r = a.trim_start_matches([' ', '\t']);
            }
        }
        let r = r.split("--").next().unwrap_or("");
        out.extend(r.split_whitespace().filter(|n| is_lean_name(n) && *n != "all").map(str::to_string));
    }
    out
}

/// Repository Lean sources in the transitive import closure of `module` (module excluded).
/// The same reading of import commands as the DAG validator; a second copy of that function,
/// kept here because the check crates do not depend on one another.
pub fn lean_import_closure_files(root: &Path, module: &str) -> Vec<String> {
    let mut seen: BTreeSet<String> = BTreeSet::from([module.to_string()]);
    let mut stack = vec![module.to_string()];
    let mut out = Vec::new();
    while let Some(m) = stack.pop() {
        let rel = format!("lean4/{}.lean", m.replace('.', "/"));
        let path = codex_check_common::recorded_lean_path(root, &rel);
        if !path.is_file() {
            continue;
        }
        if m != module {
            out.push(rel);
        }
        let text = String::from_utf8_lossy(&std::fs::read(&path).unwrap_or_default()).into_owned();
        for name in lean_imports(&text) {
            if is_lean_name(&name) && seen.insert(name.clone()) {
                stack.push(name);
            }
        }
    }
    out.sort();
    out
}

fn current_f2_manifest(check: &str) -> Option<String> {
    let &(_, edition, family) = F2_SOURCE_EDITIONS.iter().find(|(path, _, _)| *path == check)?;
    Some(format!("dag/v2/receipts/f2_replay_sources/v{edition}/{family}.json"))
}

fn safe_relative_path(path: &str) -> bool {
    !path.is_empty()
        && !path.contains(['\\', ':'])
        && path.split('/').all(|part| !part.is_empty() && part != "." && part != "..")
        && Path::new(path).components().all(|part| matches!(part, std::path::Component::Normal(_)))
}

/// Current checkout paths for the check, its owners' Lean sources and receipts,
/// their transitive imports, and any declared F2 replay inputs.
pub fn bound_files(check: &str, owner_nodes: &[Value], root: &Path) -> Result<Vec<String>, String> {
    let mut files = BTreeSet::from([check.to_string()]);
    for node in owner_nodes {
        let arts = &node["artifacts"];
        for key in ["lean_file", "receipt_json"] {
            if let Some(s) = arts[key].as_str().filter(|s| !s.is_empty()) {
                files.insert(current_lean_source(s).to_string());
            }
        }
        if let Some(m) = arts["lean_module"].as_str().filter(|s| !s.is_empty()) {
            let imports = lean_import_closure_files(root, m);
            files.extend(imports.iter().map(|rel| current_lean_source(rel).to_string()));
        }
    }
    if let Some(manifest) = current_f2_manifest(check) {
        let bytes = std::fs::read(root.join(&manifest)).map_err(|e| format!("cannot read current F2 input manifest {manifest}: {e}"))?;
        let value: Value = serde_json::from_slice(&bytes).map_err(|e| format!("invalid current F2 input manifest {manifest}: {e}"))?;
        let inputs = value["inputs"].as_array().filter(|inputs| !inputs.is_empty())
            .ok_or_else(|| format!("{manifest}: inputs must be a nonempty array"))?;
        let mut declared = BTreeSet::new();
        for input in inputs {
            let path = input["path"].as_str().filter(|path| safe_relative_path(path))
                .ok_or_else(|| format!("{manifest}: input path must be a safe repository-relative path"))?;
            let digest = input["sha256"].as_str().filter(|digest| digest.len() == 64 && digest.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()))
                .ok_or_else(|| format!("{manifest}: input {path} must declare a lowercase SHA-256"))?;
            if current_lean_source(path) != path {
                return Err(format!("{manifest}: input {path} must name the current Lean source"));
            }
            let actual = sha256_path(&root.join(path)).ok_or_else(|| format!("{manifest}: cannot read declared input {path}"))?;
            if actual != digest {
                return Err(format!("{manifest}: declared input bytes differ for {path}"));
            }
            if !declared.insert(path.to_string()) {
                return Err(format!("{manifest}: duplicate input {path}"));
            }
        }
        let provenance = &value["current_replay_sources"];
        let canonical = provenance["canonical_manifest_path"].as_str().filter(|path| safe_relative_path(path))
            .ok_or_else(|| format!("{manifest}: missing safe canonical manifest path"))?;
        let canonical_sha = provenance["canonical_manifest_sha256"].as_str()
            .ok_or_else(|| format!("{manifest}: missing canonical manifest digest"))?;
        if sha256_path(&root.join(canonical)).as_deref() != Some(canonical_sha) {
            return Err(format!("{manifest}: canonical manifest bytes differ for {canonical}"));
        }
        files.extend(declared);
        files.insert(manifest);
        files.insert(canonical.into());
        for file in [
            "code/rust/checks/checks_g07/gated_execution.rs",
            "code/rust/checks/checks_g07/bin/gated_execution.rs",
            "code/rust/checks/checks_g07/select_checks.rs",
            "code/rust/checks/checks_g07/pyjson.rs",
            "code/rust/checks/checks_g07/lib.rs",
            "code/rust/checks/checks_g07/Cargo.toml",
            "code/rust/checks/checks_g09/lib.rs",
            "code/rust/checks/checks_g09/Cargo.toml",
            "code/rust/checks/common/Cargo.toml",
            "code/rust/Cargo.toml",
            "code/rust/Cargo.lock",
        ] {
            files.insert(file.into());
        }
    }
    Ok(files.into_iter().collect())
}

/// `cargo test` of the one integration-test target `check` (`<crate>/tests/<stem>.rs`), with
/// test output shown so that printed `SKIP` lines are counted. The scoped F2 suites
/// use libtest's ignore attribute to opt into their live Lean checks.
pub fn expected_command(check: &str) -> Vec<String> {
    let p = Path::new(check);
    let crate_dir = p.parent().and_then(Path::parent).map(posix).unwrap_or_default();
    let manifest =
        if crate_dir.is_empty() { "Cargo.toml".to_string() } else { format!("{crate_dir}/Cargo.toml") };
    let mut command: Vec<String> = ["cargo", "test", "--offline", "--manifest-path", &manifest, "--test", &stem(check), "--", "--nocapture"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    if matches!(
        check.strip_prefix("code/rust/checks/").or_else(|| check.strip_prefix("code/rust/src/checks/")),
        Some(
            "checks_g09/tests/test_f2_fundamental_calculus.rs"
                | "checks_g09/tests/test_f2_interval_domain.rs"
                | "checks_g09/tests/test_f2_registration.rs"
        )
    ) {
        command.push("--include-ignored".into());
    }
    command
}

fn version_at(s: &str) -> bool {
    // \d+\.\d+\.\d+(?:-[\w.]+)? matching the whole of s
    let (core, suffix) = match s.find('-') {
        Some(i) => (&s[..i], Some(&s[i + 1..])),
        None => (s, None),
    };
    let parts: Vec<&str> = core.split('.').collect();
    let digits = |p: &&str| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit());
    if parts.len() != 3 || !parts.iter().all(digits) {
        return false;
    }
    match suffix {
        None => true,
        Some(x) => !x.is_empty() && x.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.'),
    }
}

/// The version number pinned in lean-toolchain (`leanprover/lean4:v4.33.0` -> `4.33.0`).
pub fn pinned_lean_version(root: &Path) -> String {
    let Ok(text) = std::fs::read_to_string(root.join("lean-toolchain")) else { return String::new() };
    let text = text.trim();
    for (i, _) in text.char_indices() {
        let tail = &text[i..];
        let cand = tail.strip_prefix('v').unwrap_or(tail);
        if version_at(cand) {
            return cand.to_string();
        }
        if tail.starts_with('v') && version_at(tail) {
            return tail.to_string();
        }
    }
    String::new()
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub tests_run: i64,
    pub failures: i64,
    pub errors: i64,
    pub skipped: i64,
}

/// Counts from libtest's output. The last `test result:` line gives `P passed; F failed;
/// I ignored`: tests_run = P + F, failures = F, skipped = I plus the number of output lines
/// that begin with `skip` in any letter case (what a gated test prints when it returns early). `errors` is
/// always 0: libtest has no such class. No `test result:` line gives all zeros.
pub fn parse_test_output(text: &str) -> Counts {
    let mut counts = Counts::default();
    let Some(line) = text.lines().filter(|l| l.trim_start().starts_with("test result:")).last() else {
        return counts;
    };
    let field = |word: &str| -> i64 {
        line.split(';')
            .filter_map(|part| part.trim().strip_suffix(word))
            .filter_map(|n| n.trim().rsplit(' ').next().and_then(|d| d.parse::<i64>().ok()))
            .next()
            .unwrap_or(0)
    };
    let (passed, failed, ignored) = (field(" passed"), field(" failed"), field(" ignored"));
    let skip_lines = text.lines().filter(|l| l.get(..4).map_or(false, |p| p.eq_ignore_ascii_case("skip"))).count() as i64;
    counts.tests_run = passed + failed;
    counts.failures = failed;
    counts.skipped = ignored + skip_lines;
    counts
}

fn git(root: &Path, args: &[&str]) -> String {
    match Command::new("git").args(args).current_dir(root).output() {
        Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout).trim().to_string(),
        _ => String::new(),
    }
}

fn tool_version(tool: &str) -> String {
    match Command::new(tool).arg("--version").output() {
        Ok(o) => String::from_utf8_lossy(&o.stdout).trim().to_string(),
        Err(_) => String::new(),
    }
}

fn lean_version() -> String {
    tool_version("lean")
}

/// The number in `rustc --version` (`rustc 1.90.0 (...)` -> `1.90.0`), or "" without rustc.
fn rustc_version() -> String {
    tool_version("rustc").split_whitespace().nth(1).unwrap_or("").to_string()
}

#[derive(Clone, Debug, Default)]
pub struct RunOutput {
    pub exit_code: i64,
    pub stdout: String,
    pub stderr: String,
}

/// The parts of a recording that touch the machine, replaceable in tests.
pub struct Hooks<'a> {
    pub lean_version: &'a dyn Fn() -> String,
    pub rustc_version: &'a dyn Fn() -> String,
    pub run: &'a dyn Fn(&str, &Path, &[String]) -> RunOutput,
}

/// Preserve one raw captured run without overwriting any earlier attempt.
fn save_run_output(directory: &Path, check: &str, env_vars: &[String], output: &RunOutput) -> Result<(), String> {
    std::fs::create_dir_all(directory).map_err(|e| format!("cannot create gated execution log directory: {e}"))?;
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).map_err(|e| e.to_string())?.as_nanos();
    let attempt = directory.join(format!("{}-{}-{nanos}", stem(check), std::process::id()));
    std::fs::create_dir(&attempt).map_err(|e| format!("cannot create unique gated execution attempt log: {e}"))?;
    for (filename, contents) in [("stdout.log", output.stdout.as_bytes()), ("stderr.log", output.stderr.as_bytes())] {
        std::fs::write(attempt.join(filename), contents).map_err(|e| format!("cannot preserve {filename}: {e}"))?;
    }
    let metadata = json!({"check": check, "command": expected_command(check), "gate_variables_set_to_one": env_vars,
        "exit_code": output.exit_code, "recorded_at": utc_now_iso()});
    std::fs::write(attempt.join("run.json"), metadata.to_string()).map_err(|e| format!("cannot preserve run metadata: {e}"))?;
    Ok(())
}

fn finish_run_output(check: &str, env_vars: &[String], mut output: RunOutput) -> RunOutput {
    if let Some(directory) = std::env::var_os("OMEGA_GATED_EXECUTION_LOG_DIR") {
        if let Err(error) = save_run_output(Path::new(&directory), check, env_vars, &output) {
            output.exit_code = -1;
            output.stderr.push_str(&format!("\n{error}"));
        }
    }
    output
}

/// Run the check's command from `root` with every gate variable set to "1". A run that cannot
/// start or exceeds [`RUN_TIMEOUT_SECS`] is reported as exit code -1 with the reason on stderr.
/// When OMEGA_GATED_EXECUTION_LOG_DIR is set, preserve a unique attempt directory containing
/// captured stdout, stderr and command metadata; a logging failure also fails the run.
pub fn run_gated(check: &str, root: &Path, env_vars: &[String]) -> RunOutput {
    let command = expected_command(check);
    let mut cmd = Command::new(&command[0]);
    cmd.args(&command[1..]).current_dir(root).stdout(Stdio::piped()).stderr(Stdio::piped());
    for var in env_vars {
        cmd.env(var, "1");
    }
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => return finish_run_output(check, env_vars, RunOutput { exit_code: -1, stdout: String::new(), stderr: format!("cannot start {}: {e}", command[0]) }),
    };
    fn drain<R: Read + Send + 'static>(r: Option<R>) -> std::thread::JoinHandle<String> {
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            if let Some(mut r) = r {
                let _ = r.read_to_end(&mut buf);
            }
            String::from_utf8_lossy(&buf).into_owned()
        })
    }
    let (out, err) = (drain(child.stdout.take()), drain(child.stderr.take()));
    let start = Instant::now();
    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break Some(s),
            Ok(None) if start.elapsed() > Duration::from_secs(RUN_TIMEOUT_SECS) => {
                let _ = child.kill();
                timed_out = true;
                break child.wait().ok();
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(100)),
            Err(_) => break None,
        }
    };
    let mut stderr = err.join().unwrap_or_default();
    if timed_out {
        stderr.push_str(&format!("\ntimed out after {RUN_TIMEOUT_SECS} seconds"));
    }
    let exit_code = if timed_out { -1 } else { status.and_then(|s| s.code()).map(i64::from).unwrap_or(-1) };
    finish_run_output(check, env_vars, RunOutput { exit_code, stdout: out.join().unwrap_or_default(), stderr })
}

fn utc_now_iso() -> String {
    let secs = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs() as i64).unwrap_or(0);
    let (days, rem) = (secs.div_euclid(86400), secs.rem_euclid(86400));
    // civil date from days since 1970-01-01 (proleptic Gregorian)
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!("{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}+00:00", rem / 3600, rem % 3600 / 60, rem % 60)
}

/// Whether `s` is `YYYY-MM-DD`, optionally followed by `T` or a space, `HH:MM[:SS[.f+]]` and
/// an optional `Z` or `+HH:MM` / `-HH:MM` offset, with every number in range.
pub fn is_iso_time(s: &str) -> bool {
    fn num(s: &str, len: usize, lo: u32, hi: u32) -> bool {
        s.len() == len && s.bytes().all(|b| b.is_ascii_digit()) && s.parse::<u32>().map_or(false, |n| (lo..=hi).contains(&n))
    }
    fn clock(s: &str) -> bool {
        let (hms, frac) = match s.split_once('.') {
            Some((a, b)) => (a, Some(b)),
            None => (s, None),
        };
        let p: Vec<&str> = hms.split(':').collect();
        let base = match p.as_slice() {
            [h, m] => num(h, 2, 0, 23) && num(m, 2, 0, 59) && frac.is_none(),
            [h, m, sec] => num(h, 2, 0, 23) && num(m, 2, 0, 59) && num(sec, 2, 0, 59),
            _ => false,
        };
        base && frac.map_or(true, |f| !f.is_empty() && f.len() <= 6 && f.bytes().all(|b| b.is_ascii_digit()))
    }
    if !s.is_ascii() || s.len() < 10 {
        return false;
    }
    let (date, rest) = s.split_at(10);
    let d: Vec<&str> = date.split('-').collect();
    let date_ok = match d.as_slice() {
        [y, m, day] => {
            let month_ok = num(m, 2, 1, 12);
            let year = y.parse::<u32>().unwrap_or(0);
            let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
            let last = match m.parse::<u32>().unwrap_or(0) {
                2 => 28 + u32::from(leap),
                4 | 6 | 9 | 11 => 30,
                _ => 31,
            };
            num(y, 4, 1, 9999) && month_ok && num(day, 2, 1, last)
        }
        _ => false,
    };
    if !date_ok {
        return false;
    }
    if rest.is_empty() {
        return true;
    }
    let Some(time) = rest.strip_prefix('T').or_else(|| rest.strip_prefix(' ')) else { return false };
    if let Some(t) = time.strip_suffix('Z') {
        return clock(t);
    }
    match time.rfind(['+', '-']) {
        Some(i) => {
            let off: Vec<&str> = time[i + 1..].split(':').collect();
            clock(&time[..i]) && matches!(off.as_slice(), [h, m] if num(h, 2, 0, 23) && num(m, 2, 0, 59))
        }
        None => clock(time),
    }
}

fn digests(files: &[String], root: &Path) -> Result<BTreeMap<String, String>, String> {
    files
        .iter()
        .map(|rel| sha256_path(&root.join(rel)).map(|d| (rel.clone(), d)).ok_or(format!("cannot read bound file {rel}")))
        .collect()
}

/// Record one gated run with the real tools. See [`build_receipt_with`].
pub fn build_receipt(check: &str, owner_nodes: &[Value], root: &Path) -> Result<Value, String> {
    build_receipt_with(check, owner_nodes, root, &Hooks { lean_version: &lean_version, rustc_version: &rustc_version, run: &run_gated })
}

/// Run the gated check once and describe the run. Errors when the check has no gate, when a
/// bound file cannot be read, or when a bound file changed during the run.
pub fn build_receipt_with(check: &str, owner_nodes: &[Value], root: &Path, hooks: &Hooks) -> Result<Value, String> {
    let env_vars = gate_env(check, root);
    if env_vars.is_empty() {
        return Err(format!("{check} is not gated by an environment variable; nothing to record"));
    }
    let files = bound_files(check, owner_nodes, root)?;
    let before = digests(&files, root)?;
    let proc = (hooks.run)(check, root, &env_vars);
    let after = digests(&files, root)?;
    if before != after {
        return Err(format!("{check}: bound files changed during the run"));
    }
    let counts = parse_test_output(&format!("{}\n{}", proc.stdout, proc.stderr));
    let clean = proc.exit_code == 0 && counts.tests_run > 0 && counts.skipped == 0 && counts.failures == 0 && counts.errors == 0;
    let mut ids: Vec<String> = owner_nodes.iter().filter_map(|n| n["id"].as_str().map(str::to_string)).collect();
    ids.sort();
    let gate: Map<String, Value> = env_vars.iter().map(|v| (v.clone(), json!("1"))).collect();
    let bound_files_clean = Command::new("git")
        .args(["status", "--porcelain", "--"])
        .args(&files)
        .current_dir(root)
        .output()
        .is_ok_and(|status| status.status.success() && status.stdout.is_empty());
    Ok(json!({
        "schema": RECEIPT_SCHEMA,
        "check": check,
        "nodes": ids,
        "command": expected_command(check),
        "environment": gate,
        "commit": git(root, &["rev-parse", "HEAD"]),
        "worktree_clean_for_bound_files": bound_files_clean,
        "lean_version": (hooks.lean_version)(),
        "rustc_version": (hooks.rustc_version)(),
        "platform": format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH),
        "recorded_at": utc_now_iso(),
        "exit_code": proc.exit_code,
        "tests_run": counts.tests_run,
        "failures": counts.failures,
        "errors": counts.errors,
        "skipped": counts.skipped,
        "result": if clean { "PASS" } else { "FAIL" },
        "bound_sha256": before,
        "scope": SCOPE,
    }))
}

fn json_type_name(v: &Value) -> &'static str {
    match v {
        Value::Null => "NoneType",
        Value::Bool(_) => "bool",
        Value::Number(n) if n.is_f64() => "float",
        Value::Number(_) => "int",
        Value::String(_) => "str",
        Value::Array(_) => "list",
        Value::Object(_) => "dict",
    }
}

fn names_pinned(lean_version: &str, pinned: &str) -> bool {
    // \bversion <pinned>\b
    let needle = format!("version {pinned}");
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut at = 0;
    while let Some(i) = lean_version[at..].find(&needle) {
        let (s, e) = (at + i, at + i + needle.len());
        let before = lean_version[..s].chars().next_back().map_or(false, word);
        let last_is_word = needle.chars().next_back().map_or(false, word);
        let after = lean_version[e..].chars().next().map_or(false, word);
        if !before && last_is_word != after {
            return true;
        }
        at = s + 1;
        while !lean_version.is_char_boundary(at) {
            at += 1;
        }
    }
    false
}

fn is_rustc_version(s: &str) -> bool {
    // \d+\.\d+\.\d+\S*
    let mut parts = s.splitn(3, '.');
    let digits = |p: Option<&str>| p.map_or(false, |p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()));
    if !digits(parts.next()) || !digits(parts.next()) {
        return false;
    }
    let last = parts.next().unwrap_or("");
    last.starts_with(|c: char| c.is_ascii_digit()) && !last.contains(char::is_whitespace)
}

/// The 2026-11 Rust layout move kept each crate, test target and relative path.
fn relocated_rust_suite(recorded: &str, current: &str) -> bool {
    match (recorded.strip_prefix("code/rust/src/checks/"), current.strip_prefix("code/rust/checks/")) {
        (Some(old), Some(new)) => old == new,
        _ => false,
    }
}

/// Why a decoded receipt is not a complete attestation of a gated run of `check`.
///
/// Shape: a JSON object with exactly the fields of [`RECEIPT_FIELDS`], each of its type.
/// Content: schema and check name, owner set, command, gate environment, the pinned Lean
/// toolchain, a rustc version, a 40-hex commit with the bound files clean in the worktree, and
/// 64-hex digests. Counts and freshness are judged afterwards by [`classify`].
pub fn receipt_problems(data: &Value, check: &str, owner_nodes: &[Value], root: &Path) -> Vec<String> {
    let Some(map) = data.as_object() else {
        return vec![format!("receipt is a JSON {}, not an object", json_type_name(data))];
    };
    let mut problems = Vec::new();
    for (field, typ) in RECEIPT_FIELDS {
        match map.get(*field) {
            None => problems.push(format!("missing field {field}")),
            Some(v) if typ.holds(v) => {}
            Some(_) if *typ == FieldType::Int => problems.push(format!("{field} is not an integer")),
            Some(_) => problems.push(format!("{field} is not a {}", typ.name())),
        }
    }
    let mut extra: Vec<&String> = map.keys().filter(|k| !RECEIPT_FIELDS.iter().any(|(f, _)| f == k)).collect();
    extra.sort();
    problems.extend(extra.into_iter().map(|k| format!("unexpected field {k}")));
    if !problems.is_empty() {
        return problems;
    }
    let s = |k: &str| data[k].as_str().unwrap_or("");
    if s("schema") != RECEIPT_SCHEMA {
        problems.push("schema".into());
    }
    let recorded_check = s("check");
    if recorded_check != check && !relocated_rust_suite(recorded_check, check) {
        problems.push("check name".into());
    }
    let nodes = data["nodes"].as_array().cloned().unwrap_or_default();
    let mut named: Vec<&str> = nodes.iter().filter_map(Value::as_str).collect();
    named.sort();
    let mut owner_ids: Vec<&str> = owner_nodes.iter().filter_map(|n| n["id"].as_str()).collect();
    owner_ids.sort();
    let distinct = named.windows(2).all(|w| w[0] != w[1]);
    if named.len() != nodes.len() || !distinct || named != owner_ids {
        problems.push("nodes do not match the nodes that list the check".into());
    }
    if data["command"] != json!(expected_command(recorded_check)) {
        problems.push("command".into());
    }
    if !data["environment"].as_object().map_or(false, |m| m.values().all(Value::is_string)) {
        problems.push("environment values are not strings".into());
    }
    let pinned = pinned_lean_version(root);
    if pinned.is_empty() || !names_pinned(s("lean_version"), &pinned) {
        let shown = if pinned.is_empty() { "(none)" } else { &pinned };
        problems.push(format!("lean_version does not name the pinned toolchain {shown}"));
    }
    if !is_rustc_version(s("rustc_version")) {
        problems.push("rustc_version".into());
    }
    if s("platform").trim().is_empty() || s("recorded_at").trim().is_empty() {
        problems.push("platform or recorded_at is empty".into());
    } else if !is_iso_time(s("recorded_at")) {
        problems.push("recorded_at is not an ISO time".into());
    }
    if !is_hex(s("commit"), 40) {
        problems.push("commit is not a 40-hex revision".into());
    }
    if data["worktree_clean_for_bound_files"] != json!(true) {
        problems.push("bound files were not clean in the worktree when recorded".into());
    }
    if !["PASS", "FAIL"].contains(&s("result")) {
        problems.push("result".into());
    }
    let digests_ok = data["bound_sha256"].as_object().map_or(false, |m| m.values().all(|v| v.as_str().map_or(false, |d| is_hex(d, 64))));
    if !digests_ok {
        problems.push("bound_sha256 entries are not 64-hex digests".into());
    }
    problems
}

/// Resolve only the registered Lean receipt moves when checking the current bytes.
/// The original receipt keys are still used to verify the recorded Git commit.
fn current_bound_files(
    recorded: &Map<String, Value>,
    expected: &BTreeSet<String>,
    historical_suite: Option<&str>,
    root: &Path,
) -> Option<(bool, Map<String, Value>)> {
    let aliases: BTreeMap<String, String> = std::fs::read(
        root.join("dag/derivations/lean_receipt_relocations.json"),
    )
    .ok()
    .and_then(|bytes| serde_json::from_slice(&bytes).ok())
    .unwrap_or_default();
    let mut resolved = Map::new();
    let mut relocated = false;
    for (original, digest) in recorded {
        let source = current_lean_source(original);
        let current = if expected.contains(source) {
            source
        } else {
            let target = aliases.get(original)?;
            if !target.starts_with("dag/derivations/")
                || !target.ends_with(".json")
                || target.split('/').any(|part| matches!(part, "" | "." | ".."))
                || target.contains('\\')
                || Path::new(original).file_name() != Path::new(target).file_name()
            {
                return None;
            }
            target
        };
        relocated |= current != original;
        if !expected.contains(current) || resolved.insert(current.to_owned(), digest.clone()).is_some() {
            return None;
        }
        let path = root.join(current);
        if historical_suite == Some(current) && !path.exists() {
            continue;
        }
        if sha256_path(&path).as_deref() != digest.as_str() {
            return None;
        }
    }
    (resolved.len() == expected.len()).then_some((relocated, resolved))
}

/// MATCH when the recorded commit holds the recorded bytes, MISMATCH when it does not,
/// UNAVAILABLE when the commit is not in the local history (a shallow clone).
pub fn commit_binding(data: &Value, root: &Path) -> String {
    let commit = data["commit"].as_str().unwrap_or("");
    if git(root, &["cat-file", "-t", commit]) != "commit" {
        return "UNAVAILABLE".into();
    }
    for (rel, digest) in data["bound_sha256"].as_object().into_iter().flatten() {
        let shown = Command::new("git").args(["show", &format!("{commit}:{rel}")]).current_dir(root).output();
        match shown {
            Ok(o) if o.status.success() && Some(sha256_hex(&o.stdout).as_str()) == digest.as_str() => {}
            _ => return "MISMATCH".into(),
        }
    }
    "MATCH".into()
}


/// Schema of the receipts written by the Python recorder this module replaces. They attest
/// runs of the Python suites (`tests/<stem>.py`) that the Rust checks replaced; they are read,
/// never written.
pub const RECEIPT_SCHEMA_V1: &str = "omega_codex.gated_execution_receipt/1";

/// A schema `/1` receipt that passes strict validation, is clean, and whose bound Lean bytes
/// are current: valid evidence of the Python run it records, "recorded under Python, not yet
/// re-recorded in Rust". It is not a run of the Rust check.
pub const PYTHON_RUN: &str = "GATED_RECEIPT_RECORDED_UNDER_PYTHON";

/// The fields of a schema `/1` receipt: those of [`RECEIPT_FIELDS`] with `python_version` in
/// place of `rustc_version`.
pub fn receipt_fields_v1() -> Vec<(&'static str, FieldType)> {
    RECEIPT_FIELDS.iter().map(|&(k, t)| if k == "rustc_version" { ("python_version", FieldType::Str) } else { (k, t) }).collect()
}

/// The Python suite a Rust check replaced (`tests/<stem>.py`), when the port mapping confirms
/// that this Rust file is its replacement.
pub fn python_suite_of(check: &str, root: &Path) -> Option<String> {
    let py = format!("tests/{}.py", stem(check));
    match codex_check_common::python_port::map_repo_python(root, &py) {
        Ok(Some(rs)) if rs == check => Some(py),
        _ => None,
    }
}

/// The command the Python recorder ran: `python3 -m unittest -v tests.<stem>`.
pub fn expected_command_v1(py_check: &str) -> Vec<String> {
    ["python3", "-m", "unittest", "-v", &format!("tests.{}", stem(py_check))].iter().map(|s| s.to_string()).collect()
}

/// Why a decoded schema `/1` receipt is not a complete attestation of a gated Python run of
/// `py_check`: the same shape and content rules as [`receipt_problems`], with the `/1` fields,
/// the `/1` command and a Python version.
pub fn receipt_problems_v1(data: &Value, py_check: &str, owner_nodes: &[Value], root: &Path) -> Vec<String> {
    let Some(map) = data.as_object() else {
        return vec![format!("receipt is a JSON {}, not an object", json_type_name(data))];
    };
    let fields = receipt_fields_v1();
    let mut problems = Vec::new();
    for (field, typ) in &fields {
        match map.get(*field) {
            None => problems.push(format!("missing field {field}")),
            Some(v) if typ.holds(v) => {}
            Some(_) if *typ == FieldType::Int => problems.push(format!("{field} is not an integer")),
            Some(_) => problems.push(format!("{field} is not a {}", typ.name())),
        }
    }
    let mut extra: Vec<&String> = map.keys().filter(|k| !fields.iter().any(|(f, _)| f == k)).collect();
    extra.sort();
    problems.extend(extra.into_iter().map(|k| format!("unexpected field {k}")));
    if !problems.is_empty() {
        return problems;
    }
    let s = |k: &str| data[k].as_str().unwrap_or("");
    if s("schema") != RECEIPT_SCHEMA_V1 {
        problems.push("schema".into());
    }
    if s("check") != py_check {
        problems.push("check name".into());
    }
    let nodes = data["nodes"].as_array().cloned().unwrap_or_default();
    let mut named: Vec<&str> = nodes.iter().filter_map(Value::as_str).collect();
    named.sort();
    let mut owner_ids: Vec<&str> = owner_nodes.iter().filter_map(|n| n["id"].as_str()).collect();
    owner_ids.sort();
    let distinct = named.windows(2).all(|w| w[0] != w[1]);
    if named.len() != nodes.len() || !distinct || named != owner_ids {
        problems.push("nodes do not match the nodes that list the check".into());
    }
    if data["command"] != json!(expected_command_v1(py_check)) {
        problems.push("command".into());
    }
    if !data["environment"].as_object().map_or(false, |m| m.values().all(Value::is_string)) {
        problems.push("environment values are not strings".into());
    }
    let pinned = pinned_lean_version(root);
    if pinned.is_empty() || !names_pinned(s("lean_version"), &pinned) {
        let shown = if pinned.is_empty() { "(none)" } else { &pinned };
        problems.push(format!("lean_version does not name the pinned toolchain {shown}"));
    }
    if !version_at(s("python_version")) {
        problems.push("python_version".into());
    }
    if s("platform").trim().is_empty() || s("recorded_at").trim().is_empty() {
        problems.push("platform or recorded_at is empty".into());
    } else if !is_iso_time(s("recorded_at")) {
        problems.push("recorded_at is not an ISO time".into());
    }
    if !is_hex(s("commit"), 40) {
        problems.push("commit is not a 40-hex revision".into());
    }
    if data["worktree_clean_for_bound_files"] != json!(true) {
        problems.push("bound files were not clean in the worktree when recorded".into());
    }
    if !["PASS", "FAIL"].contains(&s("result")) {
        problems.push("result".into());
    }
    let digests_ok = data["bound_sha256"].as_object().map_or(false, |m| m.values().all(|v| v.as_str().map_or(false, |d| is_hex(d, 64))));
    if !digests_ok {
        problems.push("bound_sha256 entries are not 64-hex digests".into());
    }
    problems
}

/// The state of a Rust check whose receipt is a schema `/1` receipt of the Python suite it
/// replaced. The bound set must be the Python suite plus the Lean files the Rust check binds
/// now, and every bound Lean file must be current. The Python suite is current when it is on
/// disk with the recorded bytes; once it is no longer in the repository its recorded bytes
/// are read at the recorded commit instead (`commit_binding` MATCH), and `python_suite` says
/// `REMOVED`.
fn classify_v1(check: &str, data: &Value, owner_nodes: &[Value], root: &Path, env_vars: &[String], mut rec: Map<String, Value>) -> Value {
    let done = |mut rec: Map<String, Value>, status: &str, problems: Option<Vec<String>>| {
        rec.insert("status".into(), json!(status));
        if let Some(p) = problems {
            rec.insert("problems".into(), json!(p));
        }
        Value::Object(rec)
    };
    let Some(py) = python_suite_of(check, root) else {
        let why = format!("a schema /1 receipt, but {check} replaced no Python suite tests/{}.py", stem(check));
        return done(rec, MALFORMED, Some(vec![why]));
    };
    rec.insert("receipt_schema".into(), json!(RECEIPT_SCHEMA_V1));
    rec.insert("recorded_check".into(), json!(py));
    let problems = receipt_problems_v1(data, &py, owner_nodes, root);
    if !problems.is_empty() {
        return done(rec, MALFORMED, Some(problems));
    }
    let gate: Map<String, Value> = env_vars.iter().map(|v| (v.clone(), json!("1"))).collect();
    if data["environment"] != Value::Object(gate) {
        return done(rec, SKIPPED, None);
    }
    let files = match bound_files(check, owner_nodes, root) {
        Ok(files) => files,
        Err(problem) => return done(rec, MALFORMED, Some(vec![problem])),
    };
    let mut expected: BTreeSet<String> = files.into_iter().collect();
    expected.remove(check);
    expected.insert(py.clone());
    let recorded = data["bound_sha256"].as_object().cloned().unwrap_or_default();
    let py_present = root.join(&py).is_file();
    let Some((relocated, _)) = current_bound_files(&recorded, &expected, Some(&py), root) else {
        return done(rec, STALE, None);
    };
    let binding = commit_binding(data, root);
    if binding == "MISMATCH" {
        return done(rec, MALFORMED, Some(vec!["bound bytes differ at the recorded commit".into()]));
    }
    if relocated && binding != "MATCH" {
        return done(rec, STALE, Some(vec!["Original receipt paths could not be verified at the recorded commit".into()]));
    }
    if !py_present && binding != "MATCH" {
        let why = format!("{py} is not in the repository and the recorded commit is not available to read it");
        return done(rec, STALE, Some(vec![why]));
    }
    for k in ["commit", "tests_run", "skipped", "failures", "errors"] {
        rec.insert(k.into(), data[k].clone());
    }
    rec.insert("commit_binding".into(), json!(binding));
    rec.insert("python_suite".into(), json!(if py_present { "PRESENT" } else { "REMOVED" }));
    let n = |k: &str| data[k].as_i64().unwrap_or(i64::MAX);
    if n("tests_run") <= 0 || n("skipped") != 0 {
        done(rec, SKIPPED, None)
    } else if n("failures") != 0 || n("errors") != 0 || n("exit_code") != 0 || data["result"] != json!("PASS") {
        done(rec, FAILED, None)
    } else {
        rec.insert("attestation".into(), json!(SELF_REPORTED));
        rec.insert("note".into(), json!("recorded under Python, not yet re-recorded in Rust"));
        done(rec, PYTHON_RUN, None)
    }
}

/// Execution state of one check of a node, read from disk only (nothing is executed).
pub fn classify(check: &str, owner_nodes: &[Value], root: &Path) -> Value {
    classify_with_inputs(check, owner_nodes, root, None)
}

#[derive(Default)]
struct ReplayInputs {
    bound_sha256: Map<String, Value>,
    environment: Value,
}

fn classify_with_inputs(
    check: &str, owner_nodes: &[Value], root: &Path, verified_inputs: Option<&mut ReplayInputs>,
) -> Value {
    let env_vars = gate_env(check, root);
    let mut rec = Map::new();
    rec.insert("check".into(), json!(check));
    rec.insert("gate_env".into(), json!(env_vars));
    let done = |mut rec: Map<String, Value>, status: &str, problems: Option<Vec<String>>| {
        rec.insert("status".into(), json!(status));
        if let Some(p) = problems {
            rec.insert("problems".into(), json!(p));
        }
        Value::Object(rec)
    };
    if env_vars.is_empty() {
        return done(rec, UNGATED, None);
    }
    let path = receipt_path(check, root);
    if !path.is_file() {
        return done(rec, NO_RECEIPT, None);
    }
    rec.insert("receipt".into(), json!(posix(path.strip_prefix(root).unwrap_or(&path))));
    let parsed = std::fs::read(&path).ok().and_then(|b| String::from_utf8(b).ok()).and_then(|t| serde_json::from_str::<Value>(&t).ok());
    let Some(data) = parsed else {
        return done(rec, MALFORMED, Some(vec!["not valid JSON".into()]));
    };
    if data["schema"] == json!(RECEIPT_SCHEMA_V1) {
        return classify_v1(check, &data, owner_nodes, root, &env_vars, rec);
    }
    let problems = receipt_problems(&data, check, owner_nodes, root);
    if !problems.is_empty() {
        return done(rec, MALFORMED, Some(problems));
    }
    let gate: Map<String, Value> = env_vars.iter().map(|v| (v.clone(), json!("1"))).collect();
    if data["environment"] != Value::Object(gate) {
        return done(rec, SKIPPED, None);
    }
    let files = match bound_files(check, owner_nodes, root) {
        Ok(files) => files,
        Err(problem) => return done(rec, MALFORMED, Some(vec![problem])),
    };
    let expected: BTreeSet<String> = files.into_iter().collect();
    let mut current_hashes = data["bound_sha256"].as_object().cloned().unwrap_or_default();
    let recorded_check = data["check"].as_str().unwrap_or("");
    let suite_moved = relocated_rust_suite(recorded_check, check);
    if suite_moved {
        // Translate only the test target. Verify the original keys at the recorded commit below.
        let Some(digest) = current_hashes.remove(recorded_check) else {
            return done(rec, MALFORMED, Some(vec!["missing recorded test target digest".into()]));
        };
        if current_hashes.insert(check.to_string(), digest).is_some() {
            return done(rec, MALFORMED, Some(vec!["duplicate test target digest".into()]));
        }
    }
    let Some((relocated, inputs)) = current_bound_files(&current_hashes, &expected, None, root) else {
        return done(rec, STALE, None);
    };
    let binding = commit_binding(&data, root);
    if binding == "MISMATCH" {
        return done(rec, MALFORMED, Some(vec!["bound bytes differ at the recorded commit".into()]));
    }
    if (suite_moved || relocated) && binding != "MATCH" {
        return done(rec, STALE, Some(vec!["Original receipt paths could not be verified at the recorded commit".into()]));
    }
    for k in ["commit", "tests_run", "skipped", "failures", "errors"] {
        rec.insert(k.into(), data[k].clone());
    }
    rec.insert("commit_binding".into(), json!(binding));
    let n = |k: &str| data[k].as_i64().unwrap_or(i64::MAX);
    if n("tests_run") <= 0 || n("skipped") != 0 {
        done(rec, SKIPPED, None)
    } else if n("failures") != 0 || n("errors") != 0 || n("exit_code") != 0 || data["result"] != json!("PASS") {
        done(rec, FAILED, None)
    } else {
        rec.insert("attestation".into(), json!(SELF_REPORTED));
        if let Some(verified_inputs) = verified_inputs {
            verified_inputs.bound_sha256 = inputs;
            verified_inputs.environment = data["environment"].clone();
        }
        done(rec, VERIFIED, None)
    }
}

fn load_nodes(root: &Path) -> Result<Vec<Value>, String> {
    let path = root.join("dag/derivation_dag.json");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let dag: Value = serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(dag["nodes"].as_array().cloned().unwrap_or_default())
}

/// Re-run a gated suite now and compare with its receipt (independent of the recorder).
pub fn replay(check: &str, root: &Path) -> Result<Value, String> {
    let nodes = load_nodes(root)?;
    let owner_nodes = owners(check, &nodes);
    replay_with(check, &owner_nodes, root, || build_receipt(check, &owner_nodes, root))
}

fn replay_with(
    check: &str, owner_nodes: &[Value], root: &Path, run: impl FnOnce() -> Result<Value, String>,
) -> Result<Value, String> {
    let mut recorded_inputs = ReplayInputs::default();
    let state = classify_with_inputs(check, owner_nodes, root, Some(&mut recorded_inputs));
    let fresh = run()?;
    let agrees = state["status"] == json!(VERIFIED)
        && receipt_problems(&fresh, check, owner_nodes, root).is_empty()
        && fresh["bound_sha256"].as_object() == Some(&recorded_inputs.bound_sha256)
        && fresh["environment"] == recorded_inputs.environment
        && commit_binding(&fresh, root) == "MATCH"
        && fresh["result"] == json!("PASS")
        && fresh["tests_run"] == state["tests_run"]
        && fresh["skipped"] == json!(0);
    Ok(json!({
        "check": check,
        "receipt_status": state["status"],
        "replay_result": fresh["result"],
        "replay_tests_run": fresh["tests_run"],
        "replay_skipped": fresh["skipped"],
        "attestation": if agrees { json!(REPLAYED) } else { Value::Null },
        "agrees": agrees,
    }))
}

/// (summary, records) for the gated checks of a node: NONE; VERIFIED when every gated check has
/// a current, clean receipt of its own run; RECORDED_UNDER_PYTHON when every one has such a
/// receipt or a valid schema `/1` receipt of the Python suite it replaced, and at least one
/// has only the latter; UNVERIFIED otherwise.
pub fn node_gated_execution(node: &Value, nodes: &[Value], root: &Path) -> (String, Vec<Value>) {
    let gated: Vec<Value> = node_checks(node)
        .into_iter()
        .map(|c| classify(c, &owners(c, nodes), root))
        .filter(|r| r["status"] != json!(UNGATED))
        .collect();
    if gated.is_empty() {
        return ("NONE".into(), gated);
    }
    let all = gated.iter().all(|r| r["status"] == json!(VERIFIED));
    let all_or_python = gated.iter().all(|r| r["status"] == json!(VERIFIED) || r["status"] == json!(PYTHON_RUN));
    let summary = if all {
        "VERIFIED"
    } else if all_or_python {
        "RECORDED_UNDER_PYTHON"
    } else {
        "UNVERIFIED"
    };
    (summary.into(), gated)
}

fn ordered(v: &Value, keys: &[&str]) -> J {
    J::Obj(keys.iter().filter_map(|k| v.get(*k).map(|x| (k.to_string(), J::from(x)))).collect())
}

/// Run the gated check and write its receipt (fields in the order of [`RECEIPT_FIELDS`]).
pub fn record(check: &str, root: &Path) -> Result<Value, String> {
    record_with_edition(check, root, false)
}

fn record_with_edition(check: &str, root: &Path, current_requested: bool) -> Result<Value, String> {
    let (check, path) = recording_target(check, root, current_requested)?;
    let receipt = build_receipt(check, &owners(check, &load_nodes(root)?), root)?;
    if let Some(dir) = path.parent() {
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    let keys: Vec<&str> = RECEIPT_FIELDS.iter().map(|(k, _)| *k).collect();
    let style = Style { sort_keys: false, indent: Some(2), ensure_ascii: false };
    std::fs::write(&path, ordered(&receipt, &keys).dumps(style) + "\n").map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(receipt)
}

const USAGE: &str = "usage: gated_execution {record <check> | record-current <check> | record-all [--jobs N] [--only-missing] | status [--node ID] | check | replay <check>}";

fn usage_error(msg: &str) -> i32 {
    eprintln!("{USAGE}\ngated_execution: error: {msg}");
    2
}

fn all_gated_checks(nodes: &[Value], root: &Path) -> Vec<String> {
    let all: BTreeSet<String> = nodes.iter().flat_map(node_checks).map(str::to_string).collect();
    all.into_iter().filter(|c| !gate_env(c, root).is_empty()).collect()
}

/// Command line of the former script; `args` excludes the program name. Exit codes: 0 clean,
/// 1 a check failed or lacks a current receipt, 2 usage error.
pub fn main(args: &[String]) -> i32 {
    let root = codex_check_common::repo_root();
    let Some(cmd) = args.first() else { return usage_error("a command is required") };
    let rest = &args[1..];
    let fail = |e: String| {
        eprintln!("gated_execution: {e}");
        1
    };
    match cmd.as_str() {
        "record" | "record-current" | "replay" => {
            let [check] = rest else { return usage_error("exactly one check is required") };
            if cmd != "replay" {
                match record_with_edition(check, &root, cmd == "record-current") {
                    Ok(r) => {
                        println!("{}", ordered(&r, &["check", "result", "tests_run", "skipped", "failures", "errors"]).dumps(Style::PLAIN));
                        i32::from(r["result"] != json!("PASS"))
                    }
                    Err(e) => fail(e),
                }
            } else {
                match replay(check, &root) {
                    Ok(r) => {
                        let keys = ["check", "receipt_status", "replay_result", "replay_tests_run", "replay_skipped", "attestation", "agrees"];
                        println!("{}", ordered(&r, &keys).dumps(Style::PLAIN));
                        i32::from(r["agrees"] != json!(true))
                    }
                    Err(e) => fail(e),
                }
            }
        }
        "status" => {
            let node_filter = match rest {
                [] => None,
                [flag, id] if flag == "--node" => Some(id.clone()),
                [flag] if flag.starts_with("--node=") => Some(flag["--node=".len()..].to_string()),
                _ => return usage_error("status takes only --node ID"),
            };
            let nodes = match load_nodes(&root) {
                Ok(n) => n,
                Err(e) => return fail(e),
            };
            for n in &nodes {
                let id = n["id"].as_str().unwrap_or("");
                if node_filter.as_deref().map_or(false, |f| f != id) {
                    continue;
                }
                let (summary, recs) = node_gated_execution(n, &nodes, &root);
                for r in recs {
                    println!("{id}\t{summary}\t{}\t{}", r["status"].as_str().unwrap_or(""), r["check"].as_str().unwrap_or(""));
                }
            }
            0
        }
        "check" => {
            if !rest.is_empty() {
                return usage_error("check takes no arguments");
            }
            let nodes = match load_nodes(&root) {
                Ok(n) => n,
                Err(e) => return fail(e),
            };
            let mut bad: BTreeMap<String, String> = BTreeMap::new();
            let mut under_python: Vec<String> = Vec::new();
            for c in all_gated_checks(&nodes, &root) {
                let status = classify(&c, &owners(&c, &nodes), &root)["status"].as_str().unwrap_or("").to_string();
                if status == PYTHON_RUN {
                    under_python.push(c);
                } else if status != VERIFIED {
                    bad.insert(c, status);
                }
            }
            for check in &under_python {
                println!("{PYTHON_RUN}\t{check}");
            }
            for (check, status) in &bad {
                println!("{status}\t{check}");
            }
            println!("{} gated check(s) recorded under Python, not yet re-recorded in Rust", under_python.len());
            println!("{} gated check(s) without a current, clean receipt", bad.len());
            i32::from(!bad.is_empty())
        }
        "record-all" => {
            let (mut jobs, mut only_missing) = (4usize, false);
            let mut it = rest.iter();
            while let Some(a) = it.next() {
                let value = if a == "--jobs" { it.next().cloned() } else { a.strip_prefix("--jobs=").map(str::to_string) };
                if a == "--only-missing" {
                    only_missing = true;
                } else if let Some(n) = value.and_then(|v| v.parse::<i64>().ok()) {
                    jobs = n.max(1) as usize;
                } else {
                    return usage_error("record-all takes --jobs N and --only-missing");
                }
            }
            let nodes = match load_nodes(&root) {
                Ok(n) => n,
                Err(e) => return fail(e),
            };
            let mut checks = all_gated_checks(&nodes, &root);
            if only_missing {
                checks.retain(|c| classify(c, &owners(c, &nodes), &root)["status"] != json!(VERIFIED));
            }
            let next = std::sync::atomic::AtomicUsize::new(0);
            let (tx, rx) = std::sync::mpsc::channel::<(usize, String)>();
            let mut bad = 0;
            std::thread::scope(|scope| {
                for _ in 0..jobs.min(checks.len().max(1)) {
                    let (tx, next, checks, root) = (tx.clone(), &next, &checks, &root);
                    scope.spawn(move || loop {
                        let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                        let Some(check) = checks.get(i) else { break };
                        let result = match record(check, root) {
                            Ok(r) => r["result"].as_str().unwrap_or("FAIL").to_string(),
                            Err(e) => format!("ERROR {e}"),
                        };
                        let _ = tx.send((i, result));
                    });
                }
                drop(tx);
                // print in the order of `checks`, each line as soon as its predecessors are done
                let mut ready: BTreeMap<usize, String> = BTreeMap::new();
                let mut shown = 0;
                for (i, result) in rx {
                    ready.insert(i, result);
                    while let Some(result) = ready.remove(&shown) {
                        println!("{result}\t{}", checks[shown]);
                        bad += i32::from(result != "PASS");
                        shown += 1;
                    }
                }
            });
            i32::from(bad != 0)
        }
        other => usage_error(&format!("unknown command {other}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gates_are_read_from_code_and_from_the_harness() {
        let src = "// std::env::var(\"OMEGA_TEST_IN_A_COMMENT\")\npub const GATE: &str = \"OMEGA_TEST_LEAN_MUTATIONS\";\nfn f() -> bool { std::env::var(\"OMEGA_TEST_AXIOM_CENSUS\").is_ok() && std::env::var(\"OMEGA_CODEX_ROOT\").is_ok() }\nconst FIXTURE: &[&str] = &[\"OMEGA_TEST_IN_A_LIST\", \"std::env::var(\\\"OMEGA_TEST_IN_A_LITERAL\\\")\"];\n";
        let names: Vec<String> = gate_names(src).into_iter().collect();
        assert_eq!(names, ["OMEGA_TEST_AXIOM_CENSUS", "OMEGA_TEST_LEAN_MUTATIONS"]);
        let root = codex_check_common::repo_root();
        // the gate of this test is read by the shared harness of another crate
        assert_eq!(gate_env("code/rust/checks/checks_g07/tests/test_no_cloning_storage_mutations.rs", &root), ["OMEGA_TEST_LEAN_MUTATIONS"]);
        assert_eq!(gate_env("code/rust/checks/checks_g07/tests/test_check_environment_axiom_census.rs", &root), ["OMEGA_TEST_AXIOM_CENSUS"]);
        assert!(gate_env("code/rust/checks/checks_g07/tests/test_check_pointing_floor.rs", &root).is_empty());
        assert!(gate_env("lean-toolchain", &root).is_empty());
        assert!(gate_env("code/rust/src/checks/checks_g07/tests/no_such_test.rs", &root).is_empty());
    }

    #[test]
    fn libtest_summary_and_skip_lines_are_counted() {
        let lower = "skipped original_compiles: set the gate\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out";
        assert_eq!(parse_test_output(lower), Counts { tests_run: 1, failures: 0, errors: 0, skipped: 1 });
        let text = "running 3 tests\nSKIP set OMEGA_TEST_LEAN_MUTATIONS=1\ntest a ... ok\n\ntest result: ok. 3 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out; finished in 0.1s\n";
        assert_eq!(parse_test_output(text), Counts { tests_run: 3, failures: 0, errors: 0, skipped: 2 });
        let failed = "test result: FAILED. 4 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out";
        assert_eq!(parse_test_output(failed), Counts { tests_run: 6, failures: 2, errors: 0, skipped: 0 });
        assert_eq!(parse_test_output("error: could not compile"), Counts::default());
    }

    #[test]
    fn command_names_the_crate_manifest_and_target() {
        for prefix in ["code/rust/checks", "code/rust/src/checks"] {
            assert_eq!(
                expected_command(&format!("{prefix}/checks_g07/tests/test_x_mutations.rs")),
                ["cargo", "test", "--offline", "--manifest-path", &format!("{prefix}/checks_g07/Cargo.toml"),
                    "--test", "test_x_mutations", "--", "--nocapture"]
            );
            for target in ["test_f2_fundamental_calculus", "test_f2_interval_domain", "test_f2_registration"] {
                assert_eq!(
                    expected_command(&format!("{prefix}/checks_g09/tests/{target}.rs")),
                    ["cargo", "test", "--offline", "--manifest-path", &format!("{prefix}/checks_g09/Cargo.toml"),
                        "--test", target, "--", "--nocapture", "--include-ignored"]
                );
            }
        }
        assert!(relocated_rust_suite(
            "code/rust/src/checks/checks_g09/tests/test_f2_fundamental_calculus.rs",
            "code/rust/checks/checks_g09/tests/test_f2_fundamental_calculus.rs",
        ));
        assert!(!relocated_rust_suite(
            "code/rust/src/checks/checks_g09/tests/test_f2_fundamental_calculus.rs",
            "code/rust/checks/checks_g09/tests/test_f2_dyadic_schedules.rs",
        ));
    }

    const F2_CHECK: &str = "code/rust/checks/checks_g09/tests/test_f2_fundamental_calculus.rs";
    const F2_HELPER: &str = "code/rust/checks/checks_g09/tests/support/current_custody.rs";
    const CANONICAL: &str = "dag/derivations/09_information/f2_fundamental_calculus/sources.json";

    fn fixture_write(root: &Path, relative: &str, text: &str) {
        let path = root.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    #[test]
    fn replay_requires_the_original_inputs_and_a_clean_index() {
        let tmp = checks_g09::lean_mutation::TempDir::new("gated-replay-inputs");
        let root = tmp.0.as_path();
        let check = "code/rust/checks/checks_g07/tests/test_replay_fixture.rs";
        let lean = "lean4/ReplayFixture.lean";
        let source = "theorem observed : True := trivial\n";
        let changed = "theorem changed : True := trivial\n";
        fixture_write(root, check, r#"fn gate() { let _ = std::env::var("OMEGA_TEST_LEAN_MUTATIONS"); }"#);
        fixture_write(root, "lean-toolchain", "leanprover/lean4:v4.33.0\n");
        fixture_write(root, lean, source);
        let git = |args: &[&str]| {
            let output = Command::new("git").args(["-c", "user.name=test", "-c", "user.email=test@example.invalid"])
                .args(args).current_dir(root).output().unwrap();
            assert!(output.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&output.stderr));
        };
        git(&["init", "-q"]);
        git(&["add", "."]);
        git(&["commit", "-qm", "original fixture"]);
        let owners = [json!({"id": "DER-X", "artifacts": {"lean_module": "ReplayFixture", "lean_file": lean}})];
        let hooks = Hooks {
            lean_version: &|| "Lean (version 4.33.0, x86_64)".into(),
            rustc_version: &|| "1.90.0".into(),
            run: &|_, _, _| RunOutput {
                exit_code: 0, stdout: "test result: ok. 1 passed; 0 failed; 0 ignored\n".into(), stderr: String::new(),
            },
        };
        let run = || build_receipt_with(check, &owners, root, &hooks);
        let receipt = run().unwrap();
        fixture_write(root, &format!("{RECEIPT_DIR}/test_replay_fixture.json"), &receipt.to_string());
        assert_eq!(replay_with(check, &owners, root, run).unwrap()["attestation"], REPLAYED);

        fixture_write(root, lean, changed);
        git(&["add", lean]);
        fixture_write(root, lean, source);
        let staged = replay_with(check, &owners, root, run).unwrap();
        assert_eq!(staged["receipt_status"], VERIFIED);
        assert_eq!(staged["replay_result"], "PASS");
        assert!(staged["attestation"].is_null());
        git(&["reset", "-q", "HEAD", "--", lean]);

        let different_commit = replay_with(check, &owners, root, || {
            fixture_write(root, lean, changed);
            git(&["add", lean]);
            git(&["commit", "-qm", "change the input after classification"]);
            run()
        }).unwrap();
        assert_eq!(different_commit["receipt_status"], VERIFIED);
        assert_eq!(different_commit["replay_tests_run"], receipt["tests_run"]);
        assert_eq!(different_commit["replay_result"], "PASS");
        assert!(different_commit["attestation"].is_null());
    }

    fn current_fixture() -> checks_g09::lean_mutation::TempDir {
        let tmp = checks_g09::lean_mutation::TempDir::new("current-f2-recorder");
        fixture_write(&tmp.0, F2_CHECK, r#"fn gate() { let _ = std::env::var("OMEGA_TEST_LEAN_MUTATIONS"); }"#);
        fixture_write(&tmp.0, F2_HELPER, "// current byte checker");
        fixture_write(&tmp.0, CANONICAL, "{}");
        let value = json!({
            "inputs": [
                {"path": F2_CHECK, "sha256": sha256_path(&tmp.0.join(F2_CHECK)).unwrap()},
                {"path": F2_HELPER, "sha256": sha256_path(&tmp.0.join(F2_HELPER)).unwrap()}
            ],
            "current_replay_sources": {
                "canonical_manifest_path": CANONICAL,
                "canonical_manifest_sha256": sha256_path(&tmp.0.join(CANONICAL)).unwrap()
            }
        });
        fixture_write(&tmp.0, &current_f2_manifest(F2_CHECK).unwrap(), &value.to_string());
        for file in bound_files(F2_CHECK, &[], &tmp.0).unwrap() {
            if !tmp.0.join(&file).exists() {
                fixture_write(&tmp.0, &file, "// fixture execution source");
            }
        }
        tmp
    }

    #[test]
    fn current_f2_binds_all_declared_inputs_canonical_manifest_and_recorder() {
        let root = codex_check_common::repo_root();
        for check in [
            F2_CHECK,
            "code/rust/checks/checks_g09/tests/test_f2_dyadic_schedules.rs",
            "code/rust/checks/checks_g07/tests/test_f2_score_bounds.rs",
        ] {
            let files: BTreeSet<String> = bound_files(check, &[], &root).unwrap().into_iter().collect();
            let manifest = current_f2_manifest(check).unwrap();
            let source = std::fs::read_to_string(root.join(check)).unwrap();
            let pieces = lex_rust(&source);
            let pins: Vec<_> = pieces.windows(2).filter_map(|pair| {
                let [Piece::Code(before), Piece::Str(path)] = pair else { return None };
                let declaration: String = before.split_whitespace().collect();
                declaration.ends_with("constREPLAY_MANIFEST:&str=").then_some(path)
            }).collect();
            assert_eq!(pins, [&manifest], "{check}: direct test and gated recorder must select the same manifest");
            let value: Value = serde_json::from_slice(&std::fs::read(root.join(&manifest)).unwrap()).unwrap();
            assert!(files.contains(&manifest));
            for input in value["inputs"].as_array().unwrap() {
                assert!(files.contains(input["path"].as_str().unwrap()));
            }
            assert!(files.contains(value["current_replay_sources"]["canonical_manifest_path"].as_str().unwrap()));
            for required in [F2_HELPER, "code/rust/checks/checks_g07/gated_execution.rs",
                "code/rust/checks/checks_g07/bin/gated_execution.rs",
                "code/rust/checks/checks_g07/select_checks.rs", "code/rust/Cargo.lock"] {
                assert!(files.contains(required), "{check}: {required}");
            }
        }
        let tmp = current_fixture();
        fixture_write(&tmp.0, "Owner.lean", "-- owner");
        fixture_write(&tmp.0, "owner-receipt.json", "{}");
        let nodes = [json!({"artifacts": {"lean_file": "Owner.lean", "receipt_json": "owner-receipt.json"}})];
        let files = bound_files(F2_CHECK, &nodes, &tmp.0).unwrap();
        assert!(files.contains(&"Owner.lean".to_string()));
        assert!(files.contains(&"owner-receipt.json".to_string()));
    }

    #[test]
    fn current_f2_manifest_requires_the_canonical_lean_path_even_for_matching_copies() {
        let tmp = current_fixture();
        let manifest = current_f2_manifest(F2_CHECK).unwrap();
        let original = std::fs::read_to_string(tmp.0.join(&manifest)).unwrap();
        let mut value: Value = serde_json::from_str(&original).unwrap();
        let old = "lean4/Computation/BinaryCoding.lean";
        let current = current_lean_source(old);
        assert_ne!(old, current);
        fixture_write(&tmp.0, old, "theorem attached : True := trivial");
        fixture_write(&tmp.0, current, "theorem attached : True := trivial");
        let digest = sha256_path(&tmp.0.join(current)).unwrap();
        value["inputs"] = json!([{"path": old, "sha256": digest}]);
        fixture_write(&tmp.0, &manifest, &value.to_string());
        assert!(bound_files(F2_CHECK, &[], &tmp.0).unwrap_err().contains("current Lean source"));
        value["inputs"][0]["path"] = json!(current);
        fixture_write(&tmp.0, &manifest, &value.to_string());
        assert!(bound_files(F2_CHECK, &[], &tmp.0).unwrap().iter().any(|p| p == current));
    }

    #[test]
    fn current_manifest_rejects_missing_malformed_escaping_duplicate_and_changed_inputs() {
        for replacement in [
            "not JSON".to_string(),
            "{}".into(),
            json!({"inputs": []}).to_string(),
            json!({"inputs": [{"path":"../escape", "sha256":"0".repeat(64)}]}).to_string(),
            json!({"inputs": [{"path":"C:/escape", "sha256":"0".repeat(64)}]}).to_string(),
            json!({"inputs": [{"path":"missing.rs", "sha256":"0".repeat(64)}]}).to_string(),
        ] {
            let tmp = current_fixture();
            fixture_write(&tmp.0, &current_f2_manifest(F2_CHECK).unwrap(), &replacement);
            assert!(bound_files(F2_CHECK, &[], &tmp.0).is_err(), "{replacement}");
        }
        let tmp = current_fixture();
        let manifest = current_f2_manifest(F2_CHECK).unwrap();
        let original = std::fs::read_to_string(tmp.0.join(&manifest)).unwrap();
        let mut value: Value = serde_json::from_str(&original).unwrap();
        let duplicate = value["inputs"][0].clone();
        value["inputs"].as_array_mut().unwrap().push(duplicate);
        fixture_write(&tmp.0, &manifest, &value.to_string());
        assert!(bound_files(F2_CHECK, &[], &tmp.0).unwrap_err().contains("duplicate"));
        fixture_write(&tmp.0, &manifest, &original);
        fixture_write(&tmp.0, F2_HELPER, "// changed input");
        assert!(bound_files(F2_CHECK, &[], &tmp.0).unwrap_err().contains("bytes differ"));
        fixture_write(&tmp.0, F2_HELPER, "// current byte checker");
        fixture_write(&tmp.0, CANONICAL, "changed");
        assert!(bound_files(F2_CHECK, &[], &tmp.0).unwrap_err().contains("canonical manifest bytes differ"));
        std::fs::remove_file(tmp.0.join(manifest)).unwrap();
        assert!(bound_files(F2_CHECK, &[], &tmp.0).is_err());
    }

    #[test]
    fn current_input_manifest_and_recorder_changes_during_execution_are_rejected() {
        for changed in [F2_HELPER.to_string(), current_f2_manifest(F2_CHECK).unwrap(),
            "code/rust/checks/checks_g07/gated_execution.rs".into()] {
            let tmp = current_fixture();
            let run = |_: &str, root: &Path, _: &[String]| {
                fixture_write(root, &changed, "changed during execution");
                RunOutput { exit_code: 0, stdout: "test result: ok. 1 passed; 0 failed; 0 ignored".into(), stderr: String::new() }
            };
            let hooks = Hooks { lean_version: &|| "Lean (version 4.33.0)".into(), rustc_version: &|| "rustc 1.90.0".into(), run: &run };
            assert!(build_receipt_with(F2_CHECK, &[], &tmp.0, &hooks).unwrap_err().contains("bound files changed"));
        }
    }

    #[test]
    fn skipped_or_dirty_current_runs_cannot_claim_verified_execution() {
        let tmp = current_fixture();
        let init = Command::new("git").args(["init", "-q"]).current_dir(&tmp.0).output().unwrap();
        assert!(init.status.success());
        let run = |_: &str, _: &Path, _: &[String]| RunOutput {
            exit_code: 0, stdout: "SKIP gated proof
 test result: ok. 1 passed; 0 failed; 0 ignored".into(), stderr: String::new()
        };
        let hooks = Hooks { lean_version: &|| "Lean (version 4.33.0)".into(), rustc_version: &|| "rustc 1.90.0".into(), run: &run };
        let receipt = build_receipt_with(F2_CHECK, &[], &tmp.0, &hooks).unwrap();
        assert_eq!(receipt["result"], "FAIL");
        assert_eq!(receipt["skipped"], 1);
        assert_eq!(receipt["worktree_clean_for_bound_files"], false);
        assert!(receipt_problems(&receipt, F2_CHECK, &[], &tmp.0).iter().any(|p| p.contains("bound files were not clean")));
    }

    #[test]
    fn f2_recording_cannot_select_a_previous_edition_for_writing() {
        let tmp = checks_g09::lean_mutation::TempDir::new("f2-recording-fallback");
        for check in [
            F2_CHECK,
            "code/rust/checks/checks_g09/tests/test_f2_dyadic_schedules.rs",
            "code/rust/checks/checks_g07/tests/test_f2_score_bounds.rs",
        ] {
            let prior = format!("{RECEIPT_DIR}/current/v{}/{}.json", CURRENT_RECEIPT_EDITION - 1, stem(check));
            fixture_write(&tmp.0, &prior, "previous execution receipt");
            assert_eq!(receipt_path(check, &tmp.0), tmp.0.join(&prior));
            let target = new_current_receipt_path(check, &tmp.0);
            assert_ne!(target, tmp.0.join(&prior));
            for current in [false, true] {
                assert_eq!(recording_target(check, &tmp.0, current).unwrap(), (check, target.clone()));
            }
        }
        let other = "code/rust/checks/checks_g07/tests/test_check_environment_axiom_census.rs";
        let prior = format!("{RECEIPT_DIR}/current/{}.json", stem(other));
        fixture_write(&tmp.0, &prior, "existing suite receipt");
        assert_eq!(recording_target(other, &tmp.0, false).unwrap(), (other, tmp.0.join(prior)));
        assert_eq!(recording_target(other, &tmp.0, true).unwrap(), (other, new_current_receipt_path(other, &tmp.0)));
    }

    #[test]
    fn f2_recording_uses_the_registered_check_for_aliases_and_rejects_colliding_files() {
        let tmp = checks_g09::lean_mutation::TempDir::new("f2-recording-aliases");
        for &(check, _, _) in F2_SOURCE_EDITIONS {
            let aliases = [
                format!("./{check}"),
                check.replace("/tests/", "//./tests/"),
                check.replace('/', std::path::MAIN_SEPARATOR_STR),
                tmp.0.join(check).to_string_lossy().into_owned(),
            ];
            let target = new_current_receipt_path(check, &tmp.0);
            let colliding = format!("other/{}", Path::new(check).file_name().unwrap().to_str().unwrap());
            fixture_write(&tmp.0, &colliding, "// separate Rust source with the same filename");
            for current in [false, true] {
                for alias in &aliases {
                    assert_eq!(recording_target(alias, &tmp.0, current).unwrap(), (check, target.clone()));
                }
                let error = record_with_edition(&colliding, &tmp.0, current).unwrap_err();
                assert!(error.contains(&format!("this F2 receipt name belongs to {check}")), "{error}");
                assert!(!target.exists());
            }
        }
    }

    #[test]
    fn recording_a_current_replay_keeps_the_previous_current_receipt_frozen() {
        let tmp = checks_g09::lean_mutation::TempDir::new("current-receipt-path");
        let family = stem(F2_CHECK);
        let first = format!("{RECEIPT_DIR}/current/{family}.json");
        fixture_write(&tmp.0, &first, "historical receipt bytes");
        assert_eq!(current_receipt_path(F2_CHECK, &tmp.0), tmp.0.join(&first));
        let mut historical = vec![(first, String::from("historical receipt bytes"))];
        for edition in 2..CURRENT_RECEIPT_EDITION {
            let path = format!("{RECEIPT_DIR}/current/v{edition}/{family}.json");
            let content = format!("receipt from edition {edition}");
            fixture_write(&tmp.0, &path, &content);
            assert_eq!(current_receipt_path(F2_CHECK, &tmp.0), tmp.0.join(&path));
            historical.push((path, content));
        }
        let new = format!("{RECEIPT_DIR}/current/v{CURRENT_RECEIPT_EDITION}/{family}.json");
        assert_eq!(new_current_receipt_path(F2_CHECK, &tmp.0), tmp.0.join(&new));
        fixture_write(&tmp.0, &new, "fresh replay receipt bytes");
        assert_eq!(current_receipt_path(F2_CHECK, &tmp.0), tmp.0.join(&new));
        for (path, content) in historical {
            assert_eq!(std::fs::read_to_string(tmp.0.join(path)).unwrap(), content);
        }
    }

    #[test]
    fn durable_logs_preserve_each_attempt_and_fail_on_unwritable_directory() {
        let tmp = checks_g09::lean_mutation::TempDir::new("gated-run-logs");
        let output = RunOutput { exit_code: 7, stdout: "failed mutation\n".into(), stderr: "compiler error\n".into() };
        for _ in 0..2 {
            save_run_output(&tmp.0, F2_CHECK, &["OMEGA_TEST_LEAN_MUTATIONS".into()], &output).unwrap();
        }
        let attempts: Vec<_> = std::fs::read_dir(&tmp.0).unwrap().map(|entry| entry.unwrap().path()).collect();
        assert_eq!(attempts.len(), 2);
        for attempt in attempts {
            assert_eq!(std::fs::read_to_string(attempt.join("stdout.log")).unwrap(), output.stdout);
            assert_eq!(std::fs::read_to_string(attempt.join("stderr.log")).unwrap(), output.stderr);
            let value: Value = serde_json::from_slice(&std::fs::read(attempt.join("run.json")).unwrap()).unwrap();
            assert_eq!(value["exit_code"], 7);
            assert_eq!(value["command"], json!(expected_command(F2_CHECK)));
        }
        fixture_write(&tmp.0, "regular-file", "cannot be a directory");
        assert!(save_run_output(&tmp.0.join("regular-file"), F2_CHECK, &[], &output).is_err());
    }

    #[test]
    fn iso_times() {
        for good in ["2026-11-12T10:00:00+00:00", "2026-11-12", "2024-02-29 23:59:59.123456Z", "2026-11-12T10:00"] {
            assert!(is_iso_time(good), "{good}");
        }
        for bad in ["yesterday", "2026-13-01T00:00:00", "2026-02-30", "2026-11-12T25:00:00", "2026-11-12X10:00:00", "2026-11-12T10:00:00+0000x"] {
            assert!(!is_iso_time(bad), "{bad}");
        }
    }

    #[test]
    fn toolchain_and_version_matching() {
        assert!(names_pinned("Lean (version 4.33.0, x86_64)", "4.33.0"));
        assert!(!names_pinned("Lean (version 4.33.01)", "4.33.0"));
        assert!(!names_pinned("Lean (subversion 4.33.0)", "4.33.0"));
        assert!(is_rustc_version("1.90.0") && is_rustc_version("1.92.0-nightly"));
        assert!(!is_rustc_version("1.90") && !is_rustc_version("rustc 1.90.0") && !is_rustc_version("1.90.0 x"));
        assert_eq!(pinned_lean_version(&codex_check_common::repo_root()), "4.33.0");
    }

    #[test]
    fn imports_are_read_with_their_modifiers() {
        let text = "import A.B C -- import D\npublic import E\n  meta import all F\nimportant G\n-- import H\n";
        assert_eq!(lean_imports(text), ["A.B", "C", "E", "F"]);
    }
}
