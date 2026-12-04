//! Replay harness for the least-action work: one command reruns every Lean module and every Rust
//! computation of this work and writes receipts.
//!
//! AuthorityEffect: None. The receipts bind source bytes and recorded outputs; they promote no
//! scientific or mathematical status.
//!
//! The Lean half implements, in Rust, the checks of `dag/derivations/evidence/classical_action_wave/verify.py`:
//! refusal unless the compiler reports the required version; the SHA-256 of each source before and
//! after the build; an admission scan of the source; an axiom audit through `#print axioms` for each
//! anchor against the allowed set; a receipt of schema `omega.pfp.lean-replay.v1`; and withdrawal of
//! the receipt on any refusal. The Rust half runs each crate's tests twice (default and `--ignored`),
//! where the tests render the crate's evidence output and compare it byte for byte with committed
//! expected files, and records the SHA-256 of each expected file.
//!
//! Decisions recorded here:
//! * The admission scan is an allow-list for the four modules of the table. Outside comments (line,
//!   nested block, documentation) the code may contain no double quote, guillemet, backtick or
//!   character literal, no `@[`, no `#` except on a `#print axioms <name>` line, none of the words
//!   of [`FORBIDDEN_WORDS`] as a whole word, no comment opener directly after a symbol, and no
//!   `import` other than `import ClassicalActionWave`. Only comments are lexed, so no string mode
//!   exists that a payload could flip to hide later lines. Every one of these was counted in the
//!   four real modules before the rule was fixed: none occurs.
//! * The audit reads the standard output of the compiler only, and accepts exactly one report per
//!   anchor and nothing else; a module build whose output mentions a warning or an error is refused.
//! * A crate whose default test run reports zero passed cases is refused (`NoTestsRan`): a
//!   placeholder crate is not a success, and passed ignored tests do not make up for it.
//! * The tests of a crate read committed evidence files with `include_str!` or `include_bytes!`.
//!   Every repository file that a source includes must be declared in the table (`expected` or
//!   `included`), is hashed in the record (`included_files`), and is hashed again before and after
//!   the runs and by `--check`; an include of an undeclared file is refused. The expected and the
//!   included files are also hashed before and after the cargo runs, and cargo runs without
//!   `WRITE_EVIDENCE` and `TFQM_WRITE_EVIDENCE`, so a run cannot rewrite what it then records.
//! * The Rust record binds more than the crate directory: the workspace manifest and lockfile
//!   (and `.cargo/config.toml` and the toolchain files when they exist), and every source file of
//!   each local (path or workspace) package in the dependency closure of the crate, found at run
//!   time with `cargo metadata`. These are hashed before and after the cargo runs. Check mode
//!   recomputes the hashes without cargo. It does not re-derive the closure, and the governance
//!   build script's reads of `governance/policy.json` and companion files are not bound.
//! * A run restricted by `--modules` never writes or withdraws the Lean receipt, because it would
//!   cover only part of the table.
//! * Receipt keys are written in the order of the existing receipt, with an indentation of two blanks.
//!
//! Trust boundary: the Lean half is a lexical scan plus the compiler's own axiom report. It is not
//! an independent kernel replay (no `lean4checker`). Module initializers run when a module is
//! imported, which is why the scan refuses everything that runs code of its own. The harness is not
//! a sandbox, and a descendant started in its own session escapes the group kill.
//!
//! Failure policy: every function returns a typed [`ReplayError`]; library code does not panic
//! or index unchecked. Child processes run with a deadline and with argument lists, never a shell,
//! on Unix in a separate process group that is killed when the child exits and at the deadline.
//! On Windows only direct-child termination is requested; descendants may survive.

use governance::repo::{find_root, sha256_file};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

// ---------------------------------------------------------------------------------------------
// Tables. This is the one place that fixes what is replayed.
// ---------------------------------------------------------------------------------------------

/// The Lean version the harness accepts (the version named in `lean4/lean-toolchain`).
pub const REQUIRED_LEAN_VERSION: &str = "4.35.0";
/// Axioms an anchor may depend on (SCORING.md section 4.2; `verify.py`).
pub const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
/// Schema of the Lean receipt, reproduced from `dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json`.
pub const LEAN_SCHEMA: &str = "omega.pfp.lean-replay.v1";
/// Schema of the Rust verification record.
pub const VERIFICATION_SCHEMA: &str = "tfqm.least-action-verification.v2";
/// The module compiled first; the table modules may import it.
pub const BASE_MODULE: &str = "ClassicalActionWave";
/// Repository-relative path of the Lean receipt.
pub const LEAN_RECEIPT: &str = "dag/derivations/evidence/lean_receipts/least_action_lean_replay.json";
/// Repository-relative path of the Rust verification record.
pub const VERIFICATION: &str = "dag/derivations/evidence/least_action/verification.json";

/// One DAG node and the Lean anchors that carry it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeanNode {
    /// Module name, equal to the file stem of `lean4/<module>.lean`.
    pub module: &'static str,
    /// The DAG node the row is filed under.
    pub dag_node: &'static str,
    /// Fully qualified declarations whose axioms are audited.
    pub anchors: &'static [&'static str],
}

/// The Lean table: module, DAG node, anchors. Order is the order of receipt rows.
pub const LEAN_NODES: [LeanNode; 6] = [
    LeanNode {
        module: "VarietyFisher",
        dag_node: "VAR-FISHER-EL-IS-Q-LEAN",
        anchors: &[
            "VarietyFisher.fisher_variation_is_bohm_potential",
            "VarietyFisher.fisher_el_eq_q",
            "VarietyFisher.fisher_el_eq_q2",
            "VarietyFisher.fisher_el_eq_q3",
        ],
    },
    LeanNode {
        module: "VarietyFisher",
        dag_node: "VAR-WAVE-EXACT-WITH-Q-LEAN",
        anchors: &[
            "VarietyFisher.wave_exact_with_q",
            "VarietyFisher.wave_exact_with_q3",
            "VarietyFisher.residual_is_minus_q",
            "VarietyFisher.residual_is_minus_q3",
        ],
    },
    LeanNode {
        module: "ClassicalActionCounterexamples",
        dag_node: "CAW-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN",
        anchors: &[
            "ClassicalActionCounterexamples.gaussian_classical_equations",
            "ClassicalActionCounterexamples.gaussian_residual",
            "ClassicalActionCounterexamples.gaussian_residual_ne_zero",
        ],
    },
    LeanNode {
        module: "ClassicalActionCounterexamples",
        dag_node: "CAW-LEMMA31-CONSTANT-START-LEAN",
        anchors: &[
            "ClassicalActionCounterexamples.cs_classical_equations",
            "ClassicalActionCounterexamples.cs_residual",
            "ClassicalActionCounterexamples.cs_residual_ne_zero",
        ],
    },
    LeanNode {
        module: "VarietyGraph",
        dag_node: "VAR-GRAPH-LEIBNIZ-IFF-TRIVIAL-AUT-LEAN",
        anchors: &[
            "VarietyGraph.leibnizian_iff_trivial_automorphisms",
            "VarietyGraph.automorphism_indiff",
            "VarietyGraph.aut_of_indiff_all",
            "VarietyGraph.indiff_zero",
            "VarietyGraph.k_ge_one",
            "VarietyGraph.r_ge_one",
        ],
    },
    LeanNode {
        module: "VarietyGraph",
        dag_node: "VAR-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN",
        anchors: &[
            "VarietyGraph.no_connected_leibnizian_2",
            "VarietyGraph.no_connected_leibnizian_3",
            "VarietyGraph.no_connected_leibnizian_4",
            "VarietyGraph.checkAll_sound",
            "VarietyGraph.gk2_connected",
            "VarietyGraph.gk2_leibnizian",
            "VarietyGraph.gk2_K02",
            "VarietyGraph.gk2_K13",
            "VarietyGraph.gk2_R0",
            "VarietyGraph.path3_K01",
        ],
    },
];

/// One crate replayed by its tests. The tests render the crate's evidence output and compare it
/// byte for byte with the committed files named here (some tests are `#[ignore]` because they are slow).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RustCrate {
    /// Cargo package name.
    pub package: &'static str,
    /// Directory name under `code/rust/src/`.
    pub dir: &'static str,
    /// Repository-relative paths of the committed expected-output files; each is hashed.
    pub expected: &'static [&'static str],
    /// Repository-relative paths of the other committed files that the crate's sources may read with
    /// `include_str!` or `include_bytes!`. A source that includes a repository file listed neither
    /// here nor in `expected` is refused.
    pub included: &'static [&'static str],
}

/// The Rust table: crate, directory, committed expected-output files.
pub const RUST_CRATES: [RustCrate; 3] = [
    RustCrate {
        package: "tfqm_classical_action_wave",
        dir: "classical_action_wave",
        expected: &[
            "dag/derivations/evidence/least_action/classical_action_wave_engine/rust_rows.jsonl",
            "dag/derivations/evidence/least_action/classical_action_wave_engine/mutation_receipt.json",
        ],
        included: &["dag/derivations/evidence/least_action/classical_action_wave_engine/python_reference.json"],
    },
    RustCrate {
        package: "tfqm_variety_graph",
        dir: "variety_graph",
        expected: &[
            "dag/derivations/evidence/least_action/variety_graph_engine/n6_output.txt",
            "dag/derivations/evidence/least_action/variety_graph_engine/n7_output.txt",
        ],
        included: &["dag/derivations/evidence/least_action/variety_graph_engine/mutation_receipt.json"],
    },
    RustCrate {
        package: "tfqm_variety_fisher",
        dir: "variety_fisher",
        expected: &["dag/derivations/evidence/least_action/variety_fisher_engine/table_output.txt"],
        included: &["dag/derivations/evidence/least_action/variety_fisher_engine/mutation_receipt.json"],
    },
];

/// Characters refused anywhere in code (outside comments), with the name used in the hit.
pub const FORBIDDEN_CHARS: [(char, &str); 4] =
    [('"', "double quote"), ('«', "guillemet"), ('»', "guillemet"), ('`', "backtick")];

/// Words refused anywhere in code, as whole words (outside comments): the words of `verify.py`
/// and of the reviewed payloads (`axiom` anywhere in a line, not only at its start), and every
/// command, attribute, term or tactic that registers code, runs code at import or at elaboration,
/// or adds a declaration or a proof without the kernel's check. `declare_syntax_cat`, `run_tac`,
/// `prelude`, `native` and `stop` go beyond the orchestrator's first list. None of them occurs in
/// code in the four modules (counted before the list was fixed).
pub const FORBIDDEN_WORDS: [&str; 44] = [
    "attribute",
    "set_option",
    "macro",
    "macro_rules",
    "syntax",
    "elab",
    "elab_rules",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "initialize",
    "builtin_initialize",
    "opaque",
    "run_cmd",
    "run_elab",
    "run_meta",
    "init",
    "builtin_init",
    "eval",
    "IO",
    "dbg_trace",
    "dbgTrace",
    "unsafe",
    "partial",
    "implemented_by",
    "extern",
    "axiom",
    "sorry",
    "sorryAx",
    "admit",
    "native_decide",
    "ofReduceBool",
    "trustCompiler",
    "addDecl",
    "skipKernelTC",
    "guard_msgs",
    "declare_syntax_cat",
    "run_tac",
    "prelude",
    "native",
    "stop",
];

// ---------------------------------------------------------------------------------------------
// Typed errors.
// ---------------------------------------------------------------------------------------------

/// Every way a replay can refuse. Each variant names its cause and the item it concerns.
#[allow(missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReplayError {
    /// No repository root (a directory holding `governance/policy.json`) above the start.
    RootNotFound { start: String },
    /// A file or directory could not be read, written or removed.
    Io { path: String, message: String },
    /// A file could not be hashed.
    Hash { path: String, message: String },
    /// A child process could not be started.
    Spawn { program: String, message: String },
    /// A child process outlived its deadline and was killed.
    Timeout { program: String, seconds: u64 },
    /// The compiler is not the required version.
    ToolchainMismatch { required: String, found: String },
    /// The compiler's version line could not be read.
    ToolchainUnreadable { detail: String },
    /// A Lean source named in the table does not exist.
    SourceMissing { module: String, path: String },
    /// A Lean source changed while it was being built.
    SourceChanged { module: String },
    /// The admission scan found forbidden words or axiom declarations.
    AdmissionHits { module: String, hits: Vec<String> },
    /// The compiler exited with failure on a module.
    CompileFailed { module: String, code: Option<i32>, tail: String },
    /// A module's compiler output mentions a warning or an error (even with exit status 0).
    CompilerDiagnostics { module: String, tail: String },
    /// The axiom-audit file failed to compile (for example an unknown anchor).
    AuditRunFailed { dag_node: String, code: Option<i32>, tail: String },
    /// An anchor was not reported by the axiom audit.
    AnchorMissing { dag_node: String, anchor: String },
    /// An anchor was reported more than once by the axiom audit.
    AnchorDuplicated { dag_node: String, anchor: String },
    /// The standard output of the axiom audit holds text other than one report per anchor.
    AuditNoise { dag_node: String, detail: String },
    /// A reader thread for a child's output could not be started.
    ThreadSpawn { message: String },
    /// An anchor depends on an axiom outside the allowed set.
    ForbiddenAxiom { dag_node: String, anchor: String, axiom: String },
    /// A crate directory or manifest named in the table is absent.
    CrateMissing { package: String, path: String },
    /// `cargo test` (the named run, `default` or `ignored`) exited with failure.
    TestsFailed { package: String, run: String, code: Option<i32>, tail: String },
    /// Neither test run passed a single case.
    NoTestsRan { package: String },
    /// A source of the crate includes a repository file (`include_str!`, `include_bytes!`) that the
    /// table does not declare, or names its path in a form the harness cannot resolve.
    UndeclaredInclude { package: String, source: String, detail: String },
    /// A committed expected-output file named in the table is absent.
    ExpectedMissing { package: String, path: String },
    /// A receipt to be checked is absent.
    ReceiptMissing { path: String },
    /// A receipt is not valid JSON or lacks a required field.
    ReceiptMalformed { path: String, detail: String },
    /// A receipt row no longer matches the working tree or the table.
    StaleReceipt { path: String, item: String, detail: String },
    /// A command-line argument is not understood.
    Usage { detail: String },
    /// `cargo metadata` could not be run or its output does not describe the crate.
    Metadata { detail: String },
}

impl std::fmt::Display for ReplayError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use ReplayError::*;
        match self {
            RootNotFound { start } => write!(f, "RootNotFound: no governance/policy.json above {start}"),
            Io { path, message } => write!(f, "Io: {path}: {message}"),
            Hash { path, message } => write!(f, "Hash: {path}: {message}"),
            Spawn { program, message } => write!(f, "Spawn: cannot start {program}: {message}"),
            Timeout { program, seconds } => write!(f, "Timeout: {program} killed after {seconds} s"),
            ToolchainMismatch { required, found } => {
                write!(f, "ToolchainMismatch: required {required}, compiler reports {found}")
            }
            ToolchainUnreadable { detail } => write!(f, "ToolchainUnreadable: {detail}"),
            SourceMissing { module, path } => write!(f, "SourceMissing: module {module}: no file {path}"),
            SourceChanged { module } => write!(f, "SourceChanged: {module} changed during the build"),
            AdmissionHits { module, hits } => {
                write!(f, "AdmissionHits: {module}: {}", hits.join("; "))
            }
            CompileFailed { module, code, tail } => {
                write!(f, "CompileFailed: {module} exit {code:?}: {tail}")
            }
            AuditRunFailed { dag_node, code, tail } => {
                write!(f, "AuditRunFailed: {dag_node} exit {code:?}: {tail}")
            }
            CompilerDiagnostics { module, tail } => {
                write!(f, "CompilerDiagnostics: {module}: compiler output mentions a warning or an error: {tail}")
            }
            AnchorMissing { dag_node, anchor } => {
                write!(f, "AnchorMissing: {dag_node}: no axiom report for {anchor}")
            }
            AnchorDuplicated { dag_node, anchor } => {
                write!(f, "AnchorDuplicated: {dag_node}: {anchor} is reported more than once")
            }
            AuditNoise { dag_node, detail } => write!(f, "AuditNoise: {dag_node}: {detail}"),
            ThreadSpawn { message } => write!(f, "ThreadSpawn: cannot start a reader thread: {message}"),
            ForbiddenAxiom { dag_node, anchor, axiom } => {
                write!(f, "ForbiddenAxiom: {dag_node}: {anchor} depends on {axiom}")
            }
            CrateMissing { package, path } => write!(f, "CrateMissing: {package}: no {path}"),
            TestsFailed { package, run, code, tail } => {
                write!(f, "TestsFailed: {package} ({run} run) exit {code:?}: {tail}")
            }
            NoTestsRan { package } => write!(f, "NoTestsRan: {package} reports no passed test case"),
            UndeclaredInclude { package, source, detail } => {
                write!(f, "UndeclaredInclude: {package}: {source}: {detail}")
            }
            ExpectedMissing { package, path } => {
                write!(f, "ExpectedMissing: {package}: no expected output {path}")
            }
            ReceiptMissing { path } => write!(f, "ReceiptMissing: {path}"),
            ReceiptMalformed { path, detail } => write!(f, "ReceiptMalformed: {path}: {detail}"),
            StaleReceipt { path, item, detail } => write!(f, "StaleReceipt: {path}: {item}: {detail}"),
            Usage { detail } => write!(f, "Usage: {detail}"),
            Metadata { detail } => write!(f, "Metadata: {detail}"),
        }
    }
}

impl std::error::Error for ReplayError {}

fn io_error(path: &Path, error: &std::io::Error) -> ReplayError {
    ReplayError::Io { path: path.display().to_string(), message: error.to_string() }
}

fn hash_file(path: &Path) -> Result<String, ReplayError> {
    sha256_file(path)
        .map_err(|e| ReplayError::Hash { path: path.display().to_string(), message: e.to_string() })
}

// ---------------------------------------------------------------------------------------------
// Ordered JSON output (the order and layout of the existing receipt).
// ---------------------------------------------------------------------------------------------

/// A JSON value whose objects keep insertion order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Json {
    /// `null`
    Null,
    /// `true` or `false`
    Bool(bool),
    /// An integer.
    Int(i64),
    /// A string.
    Str(String),
    /// An array.
    Arr(Vec<Json>),
    /// An object in insertion order.
    Obj(Vec<(String, Json)>),
}

impl Json {
    /// Text indented by two blanks per level, ASCII-only strings and a final newline (the layout of
    /// Python's `json.dumps(indent=2)` followed by a newline).
    pub fn render(&self) -> String {
        let mut out = String::new();
        self.write_into(&mut out, 0);
        out.push('\n');
        out
    }

    fn write_into(&self, out: &mut String, depth: usize) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(n) => out.push_str(&n.to_string()),
            Json::Str(s) => write_json_string(out, s),
            Json::Arr(items) => write_sequence(out, depth, '[', ']', items.iter().map(|i| (None, i))),
            Json::Obj(fields) => {
                write_sequence(out, depth, '{', '}', fields.iter().map(|(k, v)| (Some(k.as_str()), v)))
            }
        }
    }
}

fn write_sequence<'a>(
    out: &mut String,
    depth: usize,
    open: char,
    close: char,
    items: impl Iterator<Item = (Option<&'a str>, &'a Json)>,
) {
    let items: Vec<_> = items.collect();
    out.push(open);
    if items.is_empty() {
        out.push(close);
        return;
    }
    out.push('\n');
    let last = items.len().saturating_sub(1);
    for (index, (key, value)) in items.into_iter().enumerate() {
        out.push_str(&"  ".repeat(depth + 1));
        if let Some(key) = key {
            write_json_string(out, key);
            out.push_str(": ");
        }
        value.write_into(out, depth + 1);
        out.push_str(if index == last { "\n" } else { ",\n" });
    }
    out.push_str(&"  ".repeat(depth));
    out.push(close);
}

fn write_json_string(out: &mut String, text: &str) {
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_ascii() && !c.is_ascii_control() => out.push(c),
            c => {
                let mut units = [0u16; 2];
                for unit in c.encode_utf16(&mut units).iter() {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
        }
    }
    out.push('"');
}

fn jstr(text: &str) -> Json {
    Json::Str(text.to_string())
}

fn jobj(fields: Vec<(&str, Json)>) -> Json {
    Json::Obj(fields.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

fn jstrs<S: AsRef<str>>(items: &[S]) -> Json {
    Json::Arr(items.iter().map(|s| jstr(s.as_ref())).collect())
}

// ---------------------------------------------------------------------------------------------
// Time.
// ---------------------------------------------------------------------------------------------

/// UTC time as `YYYY-MM-DDTHH:MM:SS+00:00`. A time before 1970 is shown as the epoch.
pub fn utc_timestamp(time: SystemTime) -> String {
    let seconds = time.duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0);
    let days = i64::try_from(seconds / 86_400).unwrap_or(0);
    let rest = seconds % 86_400;
    let (year, month, day) = civil_from_days(days);
    format!(
        "{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}+00:00",
        rest / 3600,
        (rest % 3600) / 60,
        rest % 60
    )
}

/// Civil date of a day count since 1970-01-01 (proleptic Gregorian calendar).
fn civil_from_days(days: i64) -> (i64, i64, i64) {
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    (year, month, day)
}

// ---------------------------------------------------------------------------------------------
// Words and text helpers.
// ---------------------------------------------------------------------------------------------

/// Split on blanks and control characters, dropping empty pieces.
fn words(text: &str) -> Vec<&str> {
    text.split(|c: char| c == ' ' || c.is_ascii_control()).filter(|w| !w.is_empty()).collect()
}

/// The last `lines` lines of `text`, at most 1500 characters.
fn tail(text: &str, lines: usize) -> String {
    let all: Vec<&str> = text.lines().collect();
    let from = all.len().saturating_sub(lines);
    let joined = all.get(from..).unwrap_or(&[]).join(" | ");
    let skip = joined.chars().count().saturating_sub(1500);
    joined.chars().skip(skip).collect()
}

// ---------------------------------------------------------------------------------------------
// Child processes with a deadline.
// ---------------------------------------------------------------------------------------------

/// Captured result of a child process.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Captured {
    /// Exit code, or `None` when the process was ended by a signal.
    pub code: Option<i32>,
    /// Standard output, decoded lossily as UTF-8.
    pub stdout: String,
    /// Standard error, decoded lossily as UTF-8.
    pub stderr: String,
}

/// Read a stream to its end on a thread of its own; the bytes arrive on the returned channel.
fn drain<R: Read + Send + 'static>(mut stream: R) -> Result<mpsc::Receiver<Vec<u8>>, ReplayError> {
    let (sender, receiver) = mpsc::channel();
    std::thread::Builder::new()
        .spawn(move || {
            let mut bytes = Vec::new();
            let _ = stream.read_to_end(&mut bytes);
            let _ = sender.send(bytes);
        })
        .map_err(|e| ReplayError::ThreadSpawn { message: e.to_string() })?;
    Ok(receiver)
}

/// Put the child in a process group of its own (the group id is the child's process id).
#[cfg(unix)]
fn isolate_group(command: &mut Command) {
    use std::os::unix::process::CommandExt;
    command.process_group(0);
}

#[cfg(not(unix))]
fn isolate_group(_command: &mut Command) {}

/// Test builds only. A process created by `fork` holds, until its `exec`, a copy of every file
/// descriptor of the parent that was open at that moment. If another test thread has a stand-in
/// executable open for writing then, a later `exec` of that file fails with "Text file busy".
/// Process creation and the writing of stand-in executables take this lock, which closes the window.
/// Release builds have no such lock.
#[cfg(test)]
static SPAWN_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[cfg(test)]
fn spawn_guard() -> std::sync::MutexGuard<'static, ()> {
    SPAWN_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

/// Request Unix process-group termination, then kill and reap the direct child.
/// Windows has no isolated process group here, so descendants may survive. No shell is involved.
fn kill_group(child: &mut Child) {
    let group = format!("-{}", child.id());
    #[cfg(test)]
    let _guard = spawn_guard();
    let _ = Command::new("kill")
        .args(["-KILL", "--", group.as_str()])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status();
    let _ = child.kill();
    let _ = child.wait();
}

/// The bytes of one stream, waiting no longer than `limit`; `None` when the limit passed.
fn collect(receiver: &mpsc::Receiver<Vec<u8>>, limit: Duration) -> Option<String> {
    match receiver.recv_timeout(limit) {
        Ok(bytes) => Some(String::from_utf8_lossy(&bytes).into_owned()),
        Err(mpsc::RecvTimeoutError::Disconnected) => Some(String::new()),
        Err(mpsc::RecvTimeoutError::Timeout) => None,
    }
}

/// Run `command` with no standard input and capture both output streams. At `timeout`,
/// request termination of the direct child and, on Unix, its isolated process group. The deadline
/// covers the output readers too; an unended descendant holding a stream open yields a timeout.
/// Windows descendant termination is not provided. `label` names the program in errors.
pub fn run_captured(
    command: &mut Command,
    label: &str,
    timeout: Duration,
) -> Result<Captured, ReplayError> {
    isolate_group(command);
    let spawn_error =
        |e: std::io::Error| ReplayError::Spawn { program: label.to_string(), message: e.to_string() };
    let timed_out = || ReplayError::Timeout { program: label.to_string(), seconds: timeout.as_secs() };
    #[cfg(test)]
    let guard = spawn_guard();
    let spawned = command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn();
    #[cfg(test)]
    drop(guard);
    let mut child = spawned.map_err(spawn_error)?;
    let start = Instant::now();
    let readers = match (child.stdout.take().map(drain), child.stderr.take().map(drain)) {
        (Some(Ok(out)), Some(Ok(err))) => (out, err),
        (Some(Err(e)), _) | (_, Some(Err(e))) => {
            kill_group(&mut child);
            return Err(e);
        }
        _ => {
            kill_group(&mut child);
            return Err(ReplayError::Spawn { program: label.to_string(), message: "no output pipes".to_string() });
        }
    };
    let status = loop {
        match child.try_wait() {
            Err(e) => {
                kill_group(&mut child);
                return Err(spawn_error(e));
            }
            Ok(Some(status)) => break status,
            Ok(None) if start.elapsed() >= timeout => {
                kill_group(&mut child);
                return Err(timed_out());
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(10)),
        }
    };
    // The child has exited: end whatever it left in its group before the output is read.
    kill_group(&mut child);
    let left = || timeout.saturating_sub(start.elapsed());
    let stdout = collect(&readers.0, left());
    let stderr = collect(&readers.1, left());
    match (stdout, stderr) {
        (Some(stdout), Some(stderr)) => Ok(Captured { code: status.code(), stdout, stderr }),
        _ => {
            kill_group(&mut child);
            Err(timed_out())
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Toolchain check.
// ---------------------------------------------------------------------------------------------

/// The version in a line such as `Lean (version 4.35.0, x86_64-..., commit ..., Release)`.
pub fn parse_lean_version(reported: &str) -> Option<String> {
    let after = reported.trim().strip_prefix("Lean (version ")?;
    let end = after.find([',', ')'])?;
    after.get(..end).filter(|v| !v.is_empty()).map(str::to_string)
}

/// Refuse unless `reported` is the version line of exactly `required`.
pub fn require_lean_version(required: &str, reported: &str) -> Result<(), ReplayError> {
    match parse_lean_version(reported) {
        None => Err(ReplayError::ToolchainUnreadable { detail: tail(reported, 3) }),
        Some(found) if found == required => Ok(()),
        Some(found) => Err(ReplayError::ToolchainMismatch { required: required.to_string(), found }),
    }
}

/// The version in a declaration such as `leanprover/lean4:v4.35.0`.
pub fn declared_version(toolchain: &str) -> Option<String> {
    toolchain.trim().strip_prefix("leanprover/lean4:v").map(str::to_string)
}

/// Resolve a program name against `PATH` when it has no directory part.
fn resolve_program(program: &Path) -> PathBuf {
    if program.components().count() > 1 {
        return program.to_path_buf();
    }
    let path = std::env::var_os("PATH").unwrap_or_default();
    std::env::split_paths(&path)
        .map(|dir| dir.join(program))
        .find(|candidate| candidate.is_file())
        .unwrap_or_else(|| program.to_path_buf())
}

// ---------------------------------------------------------------------------------------------
// Admission scan.
// ---------------------------------------------------------------------------------------------

/// `c` as a blank, except that a line break is kept so that line numbers are preserved.
fn blank(c: char) -> char {
    if c == '\n' {
        '\n'
    } else {
        ' '
    }
}

/// Index after the nested block comment that starts at `i` (or the end of the text). Only the
/// two-character openers and closers count: a block comment does not read strings.
fn block_comment_end(chars: &[char], i: usize) -> usize {
    let mut depth = 0usize;
    let mut k = i;
    while let Some(c) = chars.get(k) {
        let next = chars.get(k + 1);
        if *c == '/' && next == Some(&'-') {
            depth += 1;
            k += 2;
        } else if *c == '-' && next == Some(&'/') {
            depth = depth.saturating_sub(1);
            k += 2;
            if depth == 0 {
                return k;
            }
        } else {
            k += 1;
        }
    }
    chars.len()
}

/// A word character: ASCII letter or digit, `_` or `'`. Every non-ASCII character (`λ`, `Σ`, a
/// subscript, ...) is a separator, whatever Lean's identifier rule says of it: a refused word
/// written against such a character (`λsorry`, `Σnative`) is still a whole word here, and a `'`
/// after one (`Σ'`) is refused as a possible character literal. This can refuse a primed
/// identifier with a non-ASCII last letter; none occurs in the four modules.
fn is_word_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\''
}

/// Whether a comment opener (`--` or `/-`) may follow `previous` in code. After blank space, an
/// identifier character or a closing bracket the compiler's reader ends its token before the
/// opener, so it sees a comment where this lexer does. After any other symbol the reader might
/// join the first character of the opener to the symbol (`<--` is the token `<-` and then `-`,
/// which the compiler reads as code), so the lexer and the compiler could disagree: refused.
fn opener_is_plain(previous: char) -> bool {
    previous.is_whitespace() || is_word_char(previous) || matches!(previous, ')' | ']' | '}')
}

/// The text with every comment (line comment `--` to the end of the line, nested block comment
/// `/- ... -/`, documentation comment) replaced by blanks, line breaks kept, and the numbers of
/// the lines whose comment opener follows a symbol (see [`opener_is_plain`]). Nothing else is
/// lexed: the admission scan refuses every construct that would need more (string literals,
/// guillemets, backticks, character literals), so no string or name mode exists that the text
/// could flip and no later line can be hidden by a misread literal.
fn lex_comments(source: &str) -> (String, Vec<usize>) {
    let chars: Vec<char> = source.chars().collect();
    let mut out = String::with_capacity(source.len());
    let mut glued = Vec::new();
    let mut line = 1usize;
    let mut previous = '\n';
    let mut i = 0usize;
    while let Some(&c) = chars.get(i) {
        let next = chars.get(i + 1);
        let block = c == '/' && next == Some(&'-');
        if block || (c == '-' && next == Some(&'-')) {
            if !opener_is_plain(previous) {
                glued.push(line);
            }
            let end = if block {
                block_comment_end(&chars, i)
            } else {
                chars.get(i..).unwrap_or(&[]).iter().position(|d| *d == '\n').map_or(chars.len(), |p| i + p)
            };
            for d in chars.get(i..end).unwrap_or(&[]) {
                out.push(blank(*d));
                if *d == '\n' {
                    line += 1;
                }
            }
            i = end;
            previous = ' ';
        } else {
            out.push(c);
            if c == '\n' {
                line += 1;
            }
            previous = c;
            i += 1;
        }
    }
    (out, glued)
}

/// The source with its comments replaced by blanks (line breaks kept).
pub fn blank_comments(source: &str) -> String {
    lex_comments(source).0
}

/// Whether some line of the code of `source` is exactly `import ClassicalActionWave`.
pub fn imports_base(source: &str) -> bool {
    blank_comments(source).lines().any(|line| line.split_whitespace().eq(["import", BASE_MODULE]))
}

/// Whether the code line is `#print axioms` followed by one identifier and nothing else.
fn is_print_axioms(line: &str) -> bool {
    let mut parts = line.split_whitespace();
    matches!(
        (parts.next(), parts.next(), parts.next(), parts.next()),
        (Some("#print"), Some("axioms"), Some(name), None) if name.chars().all(|c| is_word_char(c) || c == '.')
    )
}

/// Hits of the admission scan, each `<what> at line <n>`. The scan is an allow-list for the four
/// modules of the table: outside comments they may use no double quote, guillemet, backtick or
/// character literal (a `'` that does not follow an identifier character), no attribute `@[`, no `#`
/// except on a line that is `#print axioms <identifier>`, no word of [`FORBIDDEN_WORDS`] (whole
/// word, anywhere in a line), no comment opener glued to a symbol, and no `import` line other
/// than `import ClassicalActionWave`.
pub fn scan_admissions(source: &str) -> Vec<String> {
    let (code, glued) = lex_comments(source);
    let mut hits = Vec::new();
    for (index, line) in code.lines().enumerate() {
        let number = index + 1;
        if glued.contains(&number) {
            hits.push(format!("comment opener after a symbol at line {number}"));
        }
        for (ch, name) in FORBIDDEN_CHARS {
            if line.contains(ch) {
                hits.push(format!("{name} at line {number}"));
            }
        }
        let chars: Vec<char> = line.chars().collect();
        let literal = chars
            .iter()
            .enumerate()
            .any(|(k, c)| *c == '\'' && !k.checked_sub(1).and_then(|j| chars.get(j)).is_some_and(|p| is_word_char(*p)));
        if literal {
            hits.push(format!("character literal at line {number}"));
        }
        if line.contains("@[") {
            hits.push(format!("attribute at line {number}"));
        }
        if line.contains('#') && !is_print_axioms(line) {
            hits.push(format!("# other than #print axioms at line {number}"));
        }
        let line_words: Vec<&str> = line.split(|c: char| !is_word_char(c)).filter(|w| !w.is_empty()).collect();
        for word in &line_words {
            if FORBIDDEN_WORDS.contains(word) {
                hits.push(format!("{word} at line {number}"));
            }
        }
        if line_words.contains(&"import") && !line.split_whitespace().eq(["import", BASE_MODULE]) {
            hits.push(format!("import other than {BASE_MODULE} at line {number}"));
        }
    }
    hits
}

// ---------------------------------------------------------------------------------------------
// Axiom audit.
// ---------------------------------------------------------------------------------------------

/// Text of at most 80 characters, for messages.
fn clip(text: &str) -> String {
    text.chars().take(80).collect()
}

/// The name in a report head such as `'A.x'`: quoted, without blanks.
fn quoted_name(head: &str) -> Option<&str> {
    let inner = head.strip_prefix('\'')?.strip_suffix('\'')?;
    (!inner.is_empty() && !inner.contains(' ')).then_some(inner)
}

/// Parse the standard output of `#print axioms` lines, strictly: the text must be a sequence of
/// reports `'N' depends on axioms: [a, b]` or `'N' does not depend on any axioms` and nothing else.
/// Line breaks within a report are tolerated. The result lists each report in order, with its sorted
/// axioms, duplicates of a name kept. Any other text is an error that quotes it.
pub fn parse_axiom_output(text: &str) -> Result<Vec<(String, Vec<String>)>, String> {
    const DEPENDS: &str = " depends on axioms: [";
    const NONE: &str = " does not depend on any axioms";
    let flat = words(text).join(" ");
    let mut reports = Vec::new();
    let mut rest = flat.as_str();
    while !rest.is_empty() {
        let (position, is_list) = match (rest.find(DEPENDS), rest.find(NONE)) {
            (Some(a), Some(b)) if a < b => (a, true),
            (Some(_), Some(b)) => (b, false),
            (Some(a), None) => (a, true),
            (None, Some(b)) => (b, false),
            (None, None) => return Err(format!("text that is not a report: {}", clip(rest))),
        };
        let head = rest.get(..position).unwrap_or("");
        let name = quoted_name(head).ok_or_else(|| format!("text before a report: {}", clip(head)))?;
        let body = rest.get(position..).unwrap_or("");
        let (axioms, consumed) = if is_list {
            let list_text = body.get(DEPENDS.len()..).unwrap_or("");
            let end = list_text.find(']').ok_or_else(|| format!("unterminated axiom list for {name}"))?;
            let mut list: Vec<String> = list_text
                .get(..end)
                .unwrap_or("")
                .split(',')
                .map(|a| a.trim().to_string())
                .filter(|a| !a.is_empty())
                .collect();
            list.sort();
            list.dedup();
            (list, DEPENDS.len() + end + 1)
        } else {
            (Vec::new(), NONE.len())
        };
        reports.push((name.to_string(), axioms));
        rest = body.get(consumed..).unwrap_or("").trim_start();
    }
    Ok(reports)
}

/// Require exactly one report per anchor, nothing else, and every anchor's axioms in
/// [`ALLOWED_AXIOMS`]. `stdout` is the standard output of the audit run. Returns the axioms per
/// anchor in anchor order.
pub fn audit_axioms(
    dag_node: &str,
    anchors: &[&str],
    stdout: &str,
) -> Result<Vec<(String, Vec<String>)>, ReplayError> {
    let noise = |detail: String| ReplayError::AuditNoise { dag_node: dag_node.to_string(), detail };
    let reports = parse_axiom_output(stdout).map_err(noise)?;
    if let Some((name, _)) = reports.iter().find(|(name, _)| !anchors.contains(&name.as_str())) {
        return Err(noise(format!("report for {name}, which is not an anchor of this node")));
    }
    let mut audited = Vec::new();
    for anchor in anchors {
        let mut found = reports.iter().filter(|(name, _)| name == anchor);
        let (_, axioms) = found.next().ok_or_else(|| ReplayError::AnchorMissing {
            dag_node: dag_node.to_string(),
            anchor: anchor.to_string(),
        })?;
        if found.next().is_some() {
            return Err(ReplayError::AnchorDuplicated { dag_node: dag_node.to_string(), anchor: anchor.to_string() });
        }
        if let Some(bad) = axioms.iter().find(|a| !ALLOWED_AXIOMS.contains(&a.as_str())) {
            return Err(ReplayError::ForbiddenAxiom {
                dag_node: dag_node.to_string(),
                anchor: anchor.to_string(),
                axiom: bad.clone(),
            });
        }
        audited.push((anchor.to_string(), axioms.clone()));
    }
    Ok(audited)
}

/// Source of the scratch file that imports `module` and prints the axioms of each anchor.
pub fn audit_source(module: &str, anchors: &[&str]) -> String {
    let mut text = format!("import {module}\n");
    for anchor in anchors {
        text.push_str(&format!("#print axioms {anchor}\n"));
    }
    text
}

// ---------------------------------------------------------------------------------------------
// Lean receipt.
// ---------------------------------------------------------------------------------------------

/// One row of the Lean receipt (one DAG node).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanRow {
    /// Module name.
    pub module: String,
    /// DAG node.
    pub dag_node: String,
    /// Repository-relative source path.
    pub source: String,
    /// SHA-256 of the source before the build.
    pub sha256: String,
    /// SHA-256 of the source after the build.
    pub sha256_after_build: String,
    /// SHA-256 of `fm/lean/Math/Analysis/ClassicalActionWave.lean` when the module imports it (else absent).
    pub imports_sha256: Option<String>,
    /// Compiler exit code of the module build.
    pub exit_code: i64,
    /// The admission scan found nothing.
    pub admission_scan_passed: bool,
    /// All anchors reported once and within the allowed set.
    pub axiom_audit_passed: bool,
    /// The anchors, in table order.
    pub anchors: Vec<String>,
    /// Every anchor was reported by the audit.
    pub anchors_reported: bool,
    /// Axioms per anchor.
    pub axioms: Vec<(String, Vec<String>)>,
}

/// The Lean receipt of schema [`LEAN_SCHEMA`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanReceipt {
    /// Time of the run.
    pub checked_at: String,
    /// Toolchain declaration, such as `leanprover/lean4:v4.35.0`.
    pub toolchain: String,
    /// File name of the compiler.
    pub executable_name: String,
    /// SHA-256 of the compiler binary.
    pub executable_sha256: String,
    /// The compiler's version line.
    pub reported_version: String,
    /// One row per DAG node.
    pub rows: Vec<LeanRow>,
}

const LEAN_SOURCE_NOTE: &str = "code/rust/src/least_action_replay (direct lean compilation of fm/lean/Math/Analysis/ClassicalActionWave.lean and then each module of the table)";
const LEAN_LIMITS: &str = "Lexical admission scan plus the compiler's own axiom report for the listed anchors only, against {propext, Classical.choice, Quot.sound}; no independent kernel replay. What each anchor states, and its limits, are in the per-package READMEs and claims files under dag/derivations/evidence/least_action/ and in dag/derivations/evidence/least_action/README.md.";

impl LeanRow {
    fn to_json(&self) -> Json {
        let axioms = Json::Obj(self.axioms.iter().map(|(k, v)| (k.clone(), jstrs(v))).collect());
        let mut fields = vec![
            ("module", jstr(&self.module)),
            ("dag_node", jstr(&self.dag_node)),
            ("source", jstr(&self.source)),
            ("sha256", jstr(&self.sha256)),
            ("sha256_after_build", jstr(&self.sha256_after_build)),
            ("source_unchanged_during_build", Json::Bool(self.sha256 == self.sha256_after_build)),
        ];
        if let Some(imports) = &self.imports_sha256 {
            fields.push(("imports_sha256", jstr(imports)));
        }
        fields.extend([
            ("exit_code", Json::Int(self.exit_code)),
            ("admission_scan_passed", Json::Bool(self.admission_scan_passed)),
            ("axiom_audit_passed", Json::Bool(self.axiom_audit_passed)),
            ("anchors", jstrs(&self.anchors)),
            ("anchors_reported", Json::Bool(self.anchors_reported)),
            ("axioms", axioms),
        ]);
        jobj(fields)
    }

    fn from_value(value: &Value) -> Result<LeanRow, String> {
        let text = |key: &str| {
            value.get(key).and_then(Value::as_str).map(str::to_string).ok_or(format!("row field {key}"))
        };
        let flag = |key: &str| value.get(key).and_then(Value::as_bool).ok_or(format!("row field {key}"));
        let anchors = string_list(value.get("anchors")).ok_or("row field anchors")?;
        let axiom_map = value.get("axioms").and_then(Value::as_object).ok_or("row field axioms")?;
        let mut keys: Vec<&str> = axiom_map.keys().map(String::as_str).collect();
        let mut wanted: Vec<&str> = anchors.iter().map(String::as_str).collect();
        keys.sort_unstable();
        wanted.sort_unstable();
        if keys != wanted {
            return Err("the keys of the axioms map differ from the anchors of the row".to_string());
        }
        let mut axioms = Vec::new();
        for anchor in &anchors {
            let list = string_list(axiom_map.get(anchor)).ok_or(format!("axioms of {anchor}"))?;
            axioms.push((anchor.clone(), list));
        }
        let row = LeanRow {
            module: text("module")?,
            dag_node: text("dag_node")?,
            source: text("source")?,
            sha256: text("sha256")?,
            sha256_after_build: text("sha256_after_build")?,
            imports_sha256: match value.get("imports_sha256") {
                None => None,
                Some(v) => Some(v.as_str().map(str::to_string).ok_or("row field imports_sha256")?),
            },
            exit_code: value.get("exit_code").and_then(Value::as_i64).ok_or("row field exit_code")?,
            admission_scan_passed: flag("admission_scan_passed")?,
            axiom_audit_passed: flag("axiom_audit_passed")?,
            anchors,
            anchors_reported: flag("anchors_reported")?,
            axioms,
        };
        if flag("source_unchanged_during_build")? != (row.sha256 == row.sha256_after_build) {
            return Err("source_unchanged_during_build disagrees with the two hashes".to_string());
        }
        Ok(row)
    }
}

fn string_list(value: Option<&Value>) -> Option<Vec<String>> {
    value?.as_array()?.iter().map(|v| v.as_str().map(str::to_string)).collect()
}

impl LeanReceipt {
    /// The receipt as ordered JSON.
    pub fn to_json(&self) -> Json {
        let executable = jobj(vec![
            ("name", jstr(&self.executable_name)),
            ("sha256", jstr(&self.executable_sha256)),
            ("reported_version", jstr(&self.reported_version)),
        ]);
        let replay = jobj(vec![
            ("toolchain", jstr(&self.toolchain)),
            ("executable", executable),
            ("results", Json::Arr(self.rows.iter().map(LeanRow::to_json).collect())),
        ]);
        jobj(vec![
            ("schema_version", jstr(LEAN_SCHEMA)),
            ("authority_effect", jstr("None")),
            ("checked_at", jstr(&self.checked_at)),
            ("source", jstr(LEAN_SOURCE_NOTE)),
            ("lean_replay", replay),
            ("limits", jstr(LEAN_LIMITS)),
        ])
    }

    /// Read a receipt back from parsed JSON.
    pub fn from_value(value: &Value) -> Result<LeanReceipt, String> {
        if value.get("schema_version").and_then(Value::as_str) != Some(LEAN_SCHEMA) {
            return Err(format!("schema_version is not {LEAN_SCHEMA}"));
        }
        if value.get("authority_effect").and_then(Value::as_str) != Some("None") {
            return Err("authority_effect is not None".to_string());
        }
        let replay = value.get("lean_replay").ok_or("missing lean_replay")?;
        let executable = replay.get("executable").ok_or("missing executable")?;
        let text = |v: &Value, key: &str| {
            v.get(key).and_then(Value::as_str).map(str::to_string).ok_or(format!("field {key}"))
        };
        let rows = replay
            .get("results")
            .and_then(Value::as_array)
            .ok_or("missing results")?
            .iter()
            .map(LeanRow::from_value)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(LeanReceipt {
            checked_at: text(value, "checked_at")?,
            toolchain: text(replay, "toolchain")?,
            executable_name: text(executable, "name")?,
            executable_sha256: text(executable, "sha256")?,
            reported_version: text(executable, "reported_version")?,
            rows,
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Context and options.
// ---------------------------------------------------------------------------------------------

/// Which half of the replay to run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Half {
    /// Lean modules only.
    Lean,
    /// Rust crates only.
    Rust,
    /// Both.
    Both,
}

/// Parsed command line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Options {
    /// The Lean binary (`lean` on `PATH` by default).
    pub lean: PathBuf,
    /// Which half to run.
    pub half: Half,
    /// Re-hash and compare committed receipts; run nothing.
    pub check: bool,
    /// Restrict the Lean half to these modules (no receipt is written).
    pub modules: Option<Vec<String>>,
    /// Repository root; found from the working directory when absent.
    pub root: Option<PathBuf>,
    /// Deadline of each Lean process.
    pub lean_timeout: Duration,
    /// Deadline of each cargo process.
    pub cargo_timeout: Duration,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            lean: PathBuf::from("lean"),
            half: Half::Both,
            check: false,
            modules: None,
            root: None,
            lean_timeout: Duration::from_secs(1800),
            cargo_timeout: Duration::from_secs(7200),
        }
    }
}

/// Usage text.
pub const USAGE: &str = "usage: least-action-replay [--lean PATH] [--only lean|rust] [--check] [--modules A,B] [--root DIR] [--lean-timeout SECONDS] [--cargo-timeout SECONDS]";

fn usage(detail: &str) -> ReplayError {
    ReplayError::Usage { detail: detail.to_string() }
}

/// Parse command-line arguments (without the program name).
pub fn parse_options<I: IntoIterator<Item = String>>(args: I) -> Result<Options, ReplayError> {
    let mut options = Options::default();
    let mut args = args.into_iter();
    while let Some(flag) = args.next() {
        if flag == "--check" {
            options.check = true;
            continue;
        }
        let value = args.next().ok_or_else(|| usage(&format!("{flag} needs a value")))?;
        match flag.as_str() {
            "--lean" => options.lean = PathBuf::from(value),
            "--root" => options.root = Some(PathBuf::from(value)),
            "--only" => options.half = parse_half(&value)?,
            "--modules" => options.modules = Some(parse_modules(&value)?),
            "--lean-timeout" => options.lean_timeout = parse_seconds(&flag, &value)?,
            "--cargo-timeout" => options.cargo_timeout = parse_seconds(&flag, &value)?,
            _ => return Err(usage(&format!("unknown argument {flag}"))),
        }
    }
    Ok(options)
}

fn parse_half(value: &str) -> Result<Half, ReplayError> {
    match value {
        "lean" => Ok(Half::Lean),
        "rust" => Ok(Half::Rust),
        _ => Err(usage("--only takes lean or rust")),
    }
}

fn parse_modules(value: &str) -> Result<Vec<String>, ReplayError> {
    let names: Vec<String> = value.split(',').map(|m| m.trim().to_string()).filter(|m| !m.is_empty()).collect();
    match names.iter().find(|n| !LEAN_NODES.iter().any(|node| node.module == n.as_str())) {
        Some(unknown) => Err(usage(&format!("module {unknown} is not in the table"))),
        None if names.is_empty() => Err(usage("--modules needs at least one module")),
        None => Ok(names),
    }
}

fn parse_seconds(flag: &str, value: &str) -> Result<Duration, ReplayError> {
    match value.parse::<u64>() {
        Ok(seconds) if seconds > 0 => Ok(Duration::from_secs(seconds)),
        _ => Err(usage(&format!("{flag} takes a positive whole number of seconds"))),
    }
}

/// The repository root as a canonical absolute path: `--root`, or the nearest ancestor of the
/// working directory holding `governance/policy.json`.
pub fn locate_root(options: &Options) -> Result<PathBuf, ReplayError> {
    let found = match &options.root {
        Some(root) => root.clone(),
        None => {
            let start = std::env::current_dir()
                .map_err(|e| ReplayError::Io { path: ".".to_string(), message: e.to_string() })?;
            find_root(&start).ok_or(ReplayError::RootNotFound { start: start.display().to_string() })?
        }
    };
    fs::canonicalize(&found).map_err(|e| io_error(&found, &e))
}

/// A program as an absolute path (a bare name is looked up on `PATH`), without following links,
/// so that it still names the program when a child runs in another working directory.
fn absolute_program(program: &Path) -> PathBuf {
    let resolved = resolve_program(program);
    std::path::absolute(&resolved).unwrap_or(resolved)
}

fn target_dir(root: &Path) -> PathBuf {
    match std::env::var_os("CARGO_TARGET_DIR") {
        Some(dir) => root.join("code/rust").join(dir),
        None => root.join("code/rust/target"),
    }
}

fn fresh_scratch(root: &Path, kind: &str) -> Result<PathBuf, ReplayError> {
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let dir = target_dir(root).join("least_action_replay").join(format!("{kind}-{}-{stamp}", std::process::id()));
    fs::create_dir_all(&dir).map_err(|e| io_error(&dir, &e))?;
    Ok(dir)
}

/// Write `text` to a temporary file in the same folder and rename it over `path`, so that a reader
/// sees the old file or the whole new one.
fn write_text(path: &Path, text: &str) -> Result<(), ReplayError> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| io_error(parent, &e))?;
    }
    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("receipt");
    let temporary = path.with_file_name(format!(".{name}.tmp-{}", std::process::id()));
    fs::write(&temporary, text).map_err(|e| io_error(&temporary, &e))?;
    fs::rename(&temporary, path).map_err(|e| {
        let _ = fs::remove_file(&temporary);
        io_error(path, &e)
    })
}

/// Delete a receipt file; an absent file is not an error. This is the withdrawal of a receipt.
pub fn withdraw(path: &Path) -> Result<(), ReplayError> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(io_error(path, &e)),
    }
}

// ---------------------------------------------------------------------------------------------
// Lean half.
// ---------------------------------------------------------------------------------------------

struct Build {
    source: String,
    sha256: String,
    sha256_after: String,
    imports_base: bool,
    exit_code: i64,
}

/// Whether the compiler's output mentions a warning or an error (as `verify.py` checks).
fn has_diagnostics(text: &str) -> bool {
    let lower = text.to_lowercase();
    lower.contains("warning") || lower.contains("error")
}

struct LeanTools<'a> {
    root: &'a Path,
    lean: &'a Path,
    scratch: &'a Path,
    timeout: Duration,
}

impl LeanTools<'_> {
    fn command(&self, working_dir: &Path) -> Command {
        let mut command = Command::new(self.lean);
        command.current_dir(working_dir).env("LEAN_PATH", self.scratch);
        command
    }

    /// Read the source once; hash and scan those bytes; compile that copy
    /// (`lean -o <scratch>/<module>.olean <scratch>/<module>.lean`); hash the original again.
    fn build(&self, module: &str) -> Result<Build, ReplayError> {
        let source = format!("lean4/{module}.lean");
        let path = self.root.join(&source);
        if !path.is_file() {
            return Err(ReplayError::SourceMissing { module: module.to_string(), path: source });
        }
        let bytes = fs::read(&path).map_err(|e| io_error(&path, &e))?;
        let copy = self.scratch.join(format!("{module}.lean"));
        fs::write(&copy, &bytes).map_err(|e| io_error(&copy, &e))?;
        let sha256 = hash_file(&copy)?;
        let text = String::from_utf8_lossy(&bytes);
        let hits = scan_admissions(&text);
        if !hits.is_empty() {
            return Err(ReplayError::AdmissionHits { module: module.to_string(), hits });
        }
        let olean = self.scratch.join(format!("{module}.olean"));
        let mut command = self.command(self.scratch);
        command.arg("-o").arg(&olean).arg(&copy);
        let output = run_captured(&mut command, "lean", self.timeout)?;
        let compiler_text = format!("{}{}", output.stdout, output.stderr);
        if output.code != Some(0) {
            return Err(ReplayError::CompileFailed {
                module: module.to_string(),
                code: output.code,
                tail: tail(&compiler_text, 12),
            });
        }
        if has_diagnostics(&compiler_text) {
            return Err(ReplayError::CompilerDiagnostics { module: module.to_string(), tail: tail(&compiler_text, 12) });
        }
        let sha256_after = hash_file(&path)?;
        if sha256_after != sha256 {
            return Err(ReplayError::SourceChanged { module: module.to_string() });
        }
        Ok(Build { source, sha256, sha256_after, imports_base: imports_base(&text), exit_code: 0 })
    }

    /// Compile a scratch file that imports the module and prints the axioms of the anchors.
    fn audit(&self, node: &LeanNode, index: usize) -> Result<Vec<(String, Vec<String>)>, ReplayError> {
        let file = self.scratch.join(format!("audit_{index}_{}.lean", node.module));
        write_text(&file, &audit_source(node.module, node.anchors))?;
        let mut command = self.command(self.scratch);
        command.arg(&file);
        let output = run_captured(&mut command, "lean", self.timeout)?;
        if output.code != Some(0) {
            let text = format!("{}{}", output.stdout, output.stderr);
            return Err(ReplayError::AuditRunFailed {
                dag_node: node.dag_node.to_string(),
                code: output.code,
                tail: tail(&text, 12),
            });
        }
        audit_axioms(node.dag_node, node.anchors, &output.stdout)
    }
}

fn lean_row(node: &LeanNode, build: &Build, base_sha256: &str, axioms: Vec<(String, Vec<String>)>) -> LeanRow {
    LeanRow {
        module: node.module.to_string(),
        dag_node: node.dag_node.to_string(),
        source: build.source.clone(),
        sha256: build.sha256.clone(),
        sha256_after_build: build.sha256_after.clone(),
        imports_sha256: build.imports_base.then(|| base_sha256.to_string()),
        exit_code: build.exit_code,
        admission_scan_passed: true,
        axiom_audit_passed: true,
        anchors: node.anchors.iter().map(|a| a.to_string()).collect(),
        anchors_reported: true,
        axioms,
    }
}

/// Identity of the compiler used: refuse unless it reports [`REQUIRED_LEAN_VERSION`] and the
/// repository's `lean4/lean-toolchain` names the same version.
fn lean_identity(root: &Path, lean: &Path, timeout: Duration) -> Result<(String, String, String, String), ReplayError> {
    let toolchain_path = root.join("lean4/lean-toolchain");
    let toolchain = fs::read_to_string(&toolchain_path).map_err(|e| io_error(&toolchain_path, &e))?;
    let declared = declared_version(&toolchain).unwrap_or_default();
    if declared != REQUIRED_LEAN_VERSION {
        return Err(ReplayError::ToolchainMismatch {
            required: REQUIRED_LEAN_VERSION.to_string(),
            found: format!("lean-toolchain declares {declared:?}"),
        });
    }
    let mut command = Command::new(lean);
    command.arg("--version");
    let output = run_captured(&mut command, "lean", timeout)?;
    let reported = output.stdout.trim().to_string();
    require_lean_version(REQUIRED_LEAN_VERSION, &reported)?;
    let binary = resolve_program(lean);
    let name = binary.file_name().and_then(|n| n.to_str()).unwrap_or("lean").to_string();
    Ok((toolchain.trim().to_string(), name, hash_file(&binary)?, reported))
}

/// The nodes selected by `modules` (all of them when `None`).
fn selected_nodes(modules: &Option<Vec<String>>) -> Vec<(usize, &'static LeanNode)> {
    LEAN_NODES
        .iter()
        .enumerate()
        .filter(|(_, n)| modules.as_ref().is_none_or(|m| m.iter().any(|name| name == n.module)))
        .collect()
}

/// Run the Lean half. On any refusal the Lean receipt is withdrawn (unless `--modules` restricts
/// the run) and every refusal found is returned. On success of the full table the receipt is written.
pub fn run_lean(root: &Path, options: &Options) -> Result<LeanReceipt, Vec<ReplayError>> {
    let partial = options.modules.is_some();
    let receipt_path = root.join(LEAN_RECEIPT);
    let outcome = lean_rows(root, options);
    match outcome {
        Ok(receipt) if !partial => {
            if let Err(e) = write_text(&receipt_path, &receipt.to_json().render()) {
                // A failed write must not leave an older success in place.
                let mut errors = vec![e];
                if let Err(w) = withdraw(&receipt_path) {
                    errors.push(w);
                }
                return Err(errors);
            }
            Ok(receipt)
        }
        Ok(receipt) => Ok(receipt),
        Err(mut errors) => {
            if !partial {
                if let Err(e) = withdraw(&receipt_path) {
                    errors.push(e);
                }
            }
            Err(errors)
        }
    }
}

fn lean_rows(root: &Path, options: &Options) -> Result<LeanReceipt, Vec<ReplayError>> {
    let lean = absolute_program(&options.lean);
    let (toolchain, name, binary_sha, reported) =
        lean_identity(root, &lean, options.lean_timeout).map_err(|e| vec![e])?;
    let scratch = fresh_scratch(root, "lean").map_err(|e| vec![e])?;
    let tools = LeanTools { root, lean: &lean, scratch: &scratch, timeout: options.lean_timeout };
    let nodes = selected_nodes(&options.modules);
    let mut errors = Vec::new();
    let mut builds: BTreeMap<&str, Result<Build, ()>> = BTreeMap::new();
    let mut order = vec![BASE_MODULE];
    order.extend(nodes.iter().map(|(_, n)| n.module));
    for module in order {
        if builds.contains_key(module) {
            continue;
        }
        match tools.build(module) {
            Ok(build) => {
                builds.insert(module, Ok(build));
            }
            Err(e) => {
                errors.push(e);
                builds.insert(module, Err(()));
            }
        }
    }
    let base_sha256 = match builds.get(BASE_MODULE) {
        Some(Ok(base)) => base.sha256.clone(),
        _ => String::new(),
    };
    let mut rows = Vec::new();
    for (index, node) in nodes {
        let Some(Ok(build)) = builds.get(node.module) else { continue };
        match tools.audit(node, index) {
            Ok(axioms) => rows.push(lean_row(node, build, &base_sha256, axioms)),
            Err(e) => errors.push(e),
        }
    }
    let _ = fs::remove_dir_all(&scratch);
    if !errors.is_empty() {
        return Err(errors);
    }
    Ok(LeanReceipt {
        checked_at: utc_timestamp(SystemTime::now()),
        toolchain,
        executable_name: name,
        executable_sha256: binary_sha,
        reported_version: reported,
        rows,
    })
}

// ---------------------------------------------------------------------------------------------
// Rust half.
// ---------------------------------------------------------------------------------------------

/// One committed expected-output file and its hash.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpectedFile {
    /// Repository-relative path.
    pub path: String,
    /// SHA-256 of the file, when it exists.
    pub sha256: Option<String>,
}

/// One source file of a crate and its hash.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceFile {
    /// Repository-relative path, with `/` as separator.
    pub path: String,
    /// SHA-256 of the file.
    pub sha256: String,
}

/// Add to `out` every source file under `dir`: each `.rs` file at any depth and each file named
/// `Cargo.toml`; a folder named `target` is skipped. Paths are repository-relative with `/`.
fn walk_sources(root: &Path, dir: &Path, out: &mut Vec<SourceFile>) -> Result<(), ReplayError> {
    let listing = fs::read_dir(dir).map_err(|e| io_error(dir, &e))?;
    for item in listing {
        let path = item.map_err(|e| io_error(dir, &e))?.path();
        if path.is_dir() {
            if path.file_name().and_then(|n| n.to_str()) != Some("target") {
                walk_sources(root, &path, out)?;
            }
            continue;
        }
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if name == "Cargo.toml" || path.extension().and_then(|x| x.to_str()) == Some("rs") {
            out.push(SourceFile { path: relative_text(root, &path)?, sha256: hash_file(&path)? });
        }
    }
    Ok(())
}

/// The path of `path` below `root`, with `/` as separator.
fn relative_text(root: &Path, path: &Path) -> Result<String, ReplayError> {
    let relative = path.strip_prefix(root).map_err(|_| io_error(path, &std::io::Error::other("outside the root")))?;
    let text: Vec<String> = relative.components().map(|c| c.as_os_str().to_string_lossy().into_owned()).collect();
    Ok(text.join("/"))
}

/// Every source file of the crate, sorted by path: each `.rs` file under `code/rust/src/<dir>/`
/// at any depth (`lib.rs`, the other modules, `tests/`, `examples/`, `build.rs`) and each file named
/// `Cargo.toml`; a folder named `target` is skipped. Companion `.yaml` files, documents and
/// expected-output files are not sources (the expected files are hashed separately).
pub fn crate_sources(root: &Path, entry: &RustCrate) -> Result<Vec<SourceFile>, ReplayError> {
    let mut out = Vec::new();
    walk_sources(root, &root.join(format!("code/rust/src/{}", entry.dir)), &mut out)?;
    out.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(out)
}

/// The path argument of each `include_str!` and `include_bytes!` in `text`, in order. A use whose
/// argument is not one plain string literal (no escape, no `concat!`, no raw string) is an `Err`
/// with the reason. Comments and strings are not told apart from code: a mention in a comment counts.
pub fn include_literals(text: &str) -> Vec<Result<String, String>> {
    let chars: Vec<char> = text.chars().collect();
    let skip = |mut i: usize| {
        while chars.get(i).is_some_and(|c| c.is_whitespace()) {
            i += 1;
        }
        i
    };
    let mut found = Vec::new();
    for name in ["include_str", "include_bytes"] {
        let pattern: Vec<char> = name.chars().collect();
        let mut at = 0;
        while at + pattern.len() <= chars.len() {
            if chars[at..at + pattern.len()] != pattern[..] || (at > 0 && is_word_char(chars[at - 1])) {
                at += 1;
                continue;
            }
            let mut i = skip(at + pattern.len());
            if chars.get(i) != Some(&'!') {
                at += pattern.len();
                continue;
            }
            i = skip(i + 1);
            let outcome = match chars.get(i) {
                Some('(' | '[' | '{') => {
                    i = skip(i + 1);
                    if chars.get(i) != Some(&'"') {
                        Err(format!("{name}! argument is not a plain string literal"))
                    } else {
                        let start = i + 1;
                        let end = chars[start..].iter().position(|c| *c == '"' || *c == '\\').map(|n| start + n);
                        match end {
                            Some(end) if chars[end] == '"' => {
                                let after = skip(end + 1);
                                if matches!(chars.get(after), Some(')' | ']' | '}' | ',')) {
                                    Ok(chars[start..end].iter().collect())
                                } else {
                                    Err(format!("{name}! argument is not one plain string literal"))
                                }
                            }
                            _ => Err(format!("{name}! path has an escape or no closing quote")),
                        }
                    }
                }
                _ => Err(format!("{name}! is not followed by an argument list")),
            };
            found.push((at, outcome));
            at += pattern.len();
        }
    }
    found.sort_by_key(|(at, _)| *at);
    found.into_iter().map(|(_, outcome)| outcome).collect()
}

/// The forms in `text` that make rustc compile a file this scanner does not follow: the plain
/// `include!` macro (the word `include`, optional whitespace, then `!`; `include_str!` and
/// `include_bytes!` are other words) and a `#[path = "."]` attribute (whitespace allowed between
/// the tokens, as in `# [ path = ...]`, and also set through `#[cfg_attr(..., path = ...)]` up to the
/// first `]`). Each is returned as the detail of a refusal. Like [`include_literals`], this does not
/// tell comments and strings from code: a mention in a comment counts. It is lexical and finds only
/// these plain spellings: a macro renamed by `use`, a raw identifier (`r#path`), a comment between
/// the tokens, an attribute produced by a macro, and a `cfg_attr` predicate containing `]` are not found.
pub fn forbidden_source_forms(text: &str) -> Vec<&'static str> {
    let chars: Vec<char> = text.chars().collect();
    let skip = |mut i: usize| {
        while chars.get(i).is_some_and(|c| c.is_whitespace()) {
            i += 1;
        }
        i
    };
    let word_at = |at: usize, word: &str| {
        let pattern: Vec<char> = word.chars().collect();
        chars.get(at..at + pattern.len()) == Some(&pattern[..]) && (at == 0 || !is_word_char(chars[at - 1]))
    };
    let mut found = Vec::new();
    for at in 0..chars.len() {
        if word_at(at, "include") && chars.get(skip(at + "include".len())) == Some(&'!') {
            found.push("include! is not allowed in a table crate");
        }
        if chars[at] == '#' {
            let mut i = skip(at + 1);
            if chars.get(i) == Some(&'!') {
                i = skip(i + 1);
            }
            if chars.get(i) == Some(&'[') {
                i = skip(i + 1);
                if word_at(i, "path") && chars.get(skip(i + "path".len())) == Some(&'=') {
                    found.push("#[path] is not allowed in a table crate");
                } else if word_at(i, "cfg_attr") {
                    // `#[cfg_attr(<predicate>, path = "...")]` sets the same attribute.
                    let close = chars[i..].iter().position(|c| *c == ']').map_or(chars.len(), |n| i + n);
                    if (i..close).any(|j| word_at(j, "path") && chars.get(skip(j + "path".len())) == Some(&'=')) {
                        found.push("#[path] is not allowed in a table crate");
                    }
                }
            }
        }
    }
    found
}

/// The repository-relative path that `literal` (a path as written in an include macro) names from
/// the source file `source`, with `/` as separator and no `.` or `..`; `None` when it is absolute,
/// uses a backslash, or leaves the repository.
fn include_target(source: &str, literal: &str) -> Option<String> {
    if literal.starts_with('/') || literal.contains('\\') {
        return None;
    }
    let mut parts: Vec<&str> = source.split('/').collect();
    parts.pop();
    for part in literal.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            name => parts.push(name),
        }
    }
    (!parts.is_empty()).then(|| parts.join("/"))
}

/// Every repository file that the `.rs` sources in `sources` read with `include_str!` or
/// `include_bytes!`, hashed and sorted by path. Each must be in `entry.expected` or `entry.included`;
/// an include of any other file, or one whose path cannot be resolved, is an
/// [`ReplayError::UndeclaredInclude`]. So is any `include!` or `#[path]` in a `.rs` source (see
/// [`forbidden_source_forms`]; a mention in a comment counts). A declared file that is absent is a
/// `Hash` refusal. A manifest target path (`[lib] path`, `[[test]] path`), the includes of a
/// dependency, and files read at run time or by a build script are not checked.
pub fn crate_includes(root: &Path, entry: &RustCrate, sources: &[SourceFile]) -> Result<Vec<SourceFile>, ReplayError> {
    let mut paths = std::collections::BTreeSet::new();
    for source in sources.iter().filter(|s| s.path.ends_with(".rs")) {
        let file = root.join(&source.path);
        let text = fs::read_to_string(&file).map_err(|e| io_error(&file, &e))?;
        let refuse = |detail: String| ReplayError::UndeclaredInclude {
            package: entry.package.to_string(),
            source: source.path.clone(),
            detail,
        };
        if let Some(detail) = forbidden_source_forms(&text).first() {
            return Err(refuse((*detail).to_string()));
        }
        for literal in include_literals(&text) {
            let literal = literal.map_err(&refuse)?;
            let target = include_target(&source.path, &literal)
                .ok_or_else(|| refuse(format!("the include path {literal:?} is absolute or leaves the repository")))?;
            if !entry.expected.contains(&target.as_str()) && !entry.included.contains(&target.as_str()) {
                return Err(refuse(format!("includes {target}, which the table lists neither as expected nor as included")));
            }
            paths.insert(target);
        }
    }
    paths
        .into_iter()
        .map(|path| hash_file(&root.join(&path)).map(|sha256| SourceFile { path, sha256 }))
        .collect()
}

/// Files of the build setup. The first two are required (a record that does not list them is
/// refused); the others are hashed when they exist.
pub const BUILD_FILES: [&str; 5] = [
    "code/rust/Cargo.toml",
    "code/rust/Cargo.lock",
    "code/rust/.cargo/config.toml",
    "code/rust/rust-toolchain.toml",
    "code/rust/rust-toolchain",
];

/// The entries of [`BUILD_FILES`] that every record must list.
pub const REQUIRED_BUILD_FILES: [&str; 2] = ["code/rust/Cargo.toml", "code/rust/Cargo.lock"];

/// What a crate's build reads besides its own directory, sorted by path: the files of
/// [`BUILD_FILES`] that exist, and every source file (same rule as [`crate_sources`]) of each
/// directory in `local_dependencies` (repository-relative).
pub fn build_inputs(root: &Path, local_dependencies: &[String]) -> Result<Vec<SourceFile>, ReplayError> {
    let mut out = Vec::new();
    for file in BUILD_FILES {
        let path = root.join(file);
        if path.is_file() {
            out.push(SourceFile { path: file.to_string(), sha256: hash_file(&path)? });
        }
    }
    for dir in local_dependencies {
        walk_sources(root, &root.join(dir), &mut out)?;
    }
    out.sort_by(|a, b| a.path.cmp(&b.path));
    out.dedup_by(|a, b| a.path == b.path);
    Ok(out)
}

fn metadata_error(detail: impl Into<String>) -> ReplayError {
    ReplayError::Metadata { detail: detail.into() }
}

/// The repository-relative directories of the local packages (a package with no `source`: a path
/// dependency or a workspace member) in the transitive closure of the dependencies of `package`,
/// of every kind (normal, dev, build), without `package` itself, sorted. `metadata` is the output
/// of `cargo metadata --format-version 1`. Registry packages are not listed: the lockfile covers them.
pub fn local_dependencies(metadata: &Value, root: &Path, package: &str) -> Result<Vec<String>, ReplayError> {
    let packages = metadata.get("packages").and_then(Value::as_array).ok_or_else(|| metadata_error("no packages list"))?;
    let nodes = metadata
        .get("resolve")
        .and_then(|r| r.get("nodes"))
        .and_then(Value::as_array)
        .ok_or_else(|| metadata_error("no resolved dependency graph"))?;
    let text = |v: &Value, key: &str| v.get(key).and_then(Value::as_str).map(str::to_string);
    let is_local = |p: &Value| p.get("source").is_none_or(Value::is_null);
    let start = packages
        .iter()
        .find(|p| text(p, "name").as_deref() == Some(package) && is_local(p))
        .and_then(|p| text(p, "id"))
        .ok_or_else(|| metadata_error(format!("no local package {package}")))?;
    let mut seen = std::collections::BTreeSet::new();
    let mut pending = vec![start.clone()];
    while let Some(id) = pending.pop() {
        if !seen.insert(id.clone()) {
            continue;
        }
        let node = nodes.iter().find(|n| text(n, "id").as_deref() == Some(id.as_str()));
        let deps = node.and_then(|n| n.get("deps")).and_then(Value::as_array).map(Vec::as_slice).unwrap_or(&[]);
        pending.extend(deps.iter().filter_map(|d| text(d, "pkg")));
    }
    let canonical = fs::canonicalize(root).ok();
    let mut dirs = std::collections::BTreeSet::new();
    for id in seen.iter().filter(|id| **id != start) {
        let Some(found) = packages.iter().find(|p| text(p, "id").as_deref() == Some(id.as_str())) else {
            return Err(metadata_error(format!("dependency {id} is not in the packages list")));
        };
        if !is_local(found) {
            continue;
        }
        let manifest = text(found, "manifest_path").ok_or_else(|| metadata_error(format!("{id} has no manifest_path")))?;
        let dir = Path::new(&manifest).parent().ok_or_else(|| metadata_error(format!("{manifest} has no folder")))?;
        // Cargo may use an ordinary Windows path while locate_root returns a verbatim path.
        // Compare both canonical forms when available; do not fall back after a containment failure.
        let canonical_dir = fs::canonicalize(dir).ok();
        let below = match (canonical.as_deref(), canonical_dir.as_deref()) {
            (Some(base), Some(dependency)) => dependency.strip_prefix(base).ok(),
            _ => dir.strip_prefix(root).ok(), // Synthetic metadata fixtures need no existing files.
        };
        let below = below.ok_or_else(|| metadata_error(format!("{manifest} is not below the repository root")))?;
        dirs.insert(relative_text(Path::new(""), below)?);
    }
    Ok(dirs.into_iter().collect())
}

/// Run `cargo metadata --offline --format-version 1` in `code/rust` and parse the output.
fn cargo_metadata(root: &Path, cargo: &Path, timeout: Duration) -> Result<Value, ReplayError> {
    let args = ["metadata", "--offline", "--format-version", "1"];
    let output = run_captured(&mut cargo_command(root, cargo, &args), "cargo", timeout)?;
    if output.code != Some(0) {
        return Err(metadata_error(format!("cargo metadata exit {:?}: {}", output.code, tail(&output.stderr, 6))));
    }
    serde_json::from_str(&output.stdout).map_err(|e| metadata_error(format!("cargo metadata output is not JSON: {e}")))
}

/// One `cargo test` run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestRun {
    /// The command.
    pub command: Vec<String>,
    /// The run exited with success.
    pub ok: bool,
    /// The `test result:` lines.
    pub result_lines: Vec<String>,
    /// Sum of passed cases over the result lines.
    pub passed: i64,
}

/// Outcome of one crate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrateResult {
    /// Package name.
    pub package: String,
    /// `cargo test --offline --release -p <package>`.
    pub default_run: TestRun,
    /// `cargo test --offline --release -p <package> -- --ignored`.
    pub ignored_run: TestRun,
    /// The expected-output files with their hashes.
    pub expected: Vec<ExpectedFile>,
    /// The source files of the crate with their hashes, sorted by path.
    pub sources: Vec<SourceFile>,
    /// Every repository file that a source of the crate reads with `include_str!` or
    /// `include_bytes!`, with its hash, sorted by path (each is declared in the table).
    pub included_files: Vec<SourceFile>,
    /// Repository-relative directories of the local packages the crate depends on, sorted.
    pub local_dependencies: Vec<String>,
    /// The build setup files and the source files of the local dependencies, sorted by path.
    pub build_inputs: Vec<SourceFile>,
}

impl CrateResult {
    fn passed(&self) -> bool {
        !self.sources.is_empty()
            && !self.build_inputs.is_empty()
            && self.default_run.ok
            && self.ignored_run.ok
            && self.default_run.passed > 0
            && self.expected.iter().all(|f| f.sha256.is_some())
    }
}

/// The number before `passed` in a `test result:` line.
pub fn passed_count(line: &str) -> Option<i64> {
    let tokens = words(line);
    let at = tokens.iter().position(|t| t.trim_end_matches(';') == "passed")?;
    tokens.get(at.checked_sub(1)?)?.parse().ok()
}

fn cargo_program() -> PathBuf {
    absolute_program(&std::env::var_os("CARGO").map(PathBuf::from).unwrap_or_else(|| PathBuf::from("cargo")))
}

/// The full `-vV` report of the tool (release, commit hash, host, LLVM version).
fn tool_version(program: &Path, label: &str, timeout: Duration) -> Result<String, ReplayError> {
    let mut command = version_command(program);
    let output = run_captured(&mut command, label, timeout)?;
    if output.code != Some(0) {
        return Err(ReplayError::Spawn { program: label.to_string(), message: tail(&output.stderr, 3) });
    }
    Ok(output.stdout.trim().to_string())
}

fn crate_manifest_present(root: &Path, entry: &RustCrate) -> Result<(), ReplayError> {
    let manifest = format!("code/rust/src/{}/Cargo.toml", entry.dir);
    if root.join(&manifest).is_file() {
        Ok(())
    } else {
        Err(ReplayError::CrateMissing { package: entry.package.to_string(), path: manifest })
    }
}

/// The environment variables that make an engine test write its expected output; removed from the
/// environment of every cargo run.
const WRITE_SWITCHES: [&str; 2] = ["WRITE_EVIDENCE", "TFQM_WRITE_EVIDENCE"];

/// The environment variables that change what rustc compiles or which compiler runs: the flag,
/// compiler, wrapper and rustdoc variables and their `CARGO_BUILD_*` forms. They are removed from
/// the environment of every cargo run and of the `-vV` calls. See also [`CLEANED_PREFIXES`].
const COMPILER_SWITCHES: &[&str] = &[
    "RUSTFLAGS",
    "CARGO_ENCODED_RUSTFLAGS",
    "RUSTDOCFLAGS",
    "CARGO_ENCODED_RUSTDOCFLAGS",
    "RUSTC",
    "RUSTC_WRAPPER",
    "RUSTC_WORKSPACE_WRAPPER",
    "RUSTDOC",
    "CARGO_BUILD_RUSTFLAGS",
    "CARGO_BUILD_RUSTDOCFLAGS",
    "CARGO_BUILD_RUSTC",
    "CARGO_BUILD_RUSTC_WRAPPER",
    "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
    "CARGO_BUILD_RUSTDOC",
];

/// Every variable of the environment whose name starts with one of these is removed as well
/// (profile overrides and the per-target `CARGO_TARGET_<triple>_*` settings), except
/// [`KEPT_VARIABLE`].
const CLEANED_PREFIXES: &[&str] = &["CARGO_PROFILE_", "CARGO_TARGET_"];

/// The one variable under a cleaned prefix that is kept: it only says where the build output goes.
const KEPT_VARIABLE: &str = "CARGO_TARGET_DIR";

/// Remove from `command` the variables that change what is compiled or which tool runs (the
/// write switches, [`COMPILER_SWITCHES`], and every variable of the current environment that starts
/// with a [`CLEANED_PREFIXES`] entry, except [`KEPT_VARIABLE`]).
fn clean_environment(command: &mut Command) {
    clean_environment_of(command, std::env::vars_os().map(|(name, _)| name));
}

/// [`clean_environment`] for the given variable names in place of the current environment.
fn clean_environment_of(command: &mut Command, present: impl Iterator<Item = std::ffi::OsString>) {
    for variable in WRITE_SWITCHES.iter().chain(COMPILER_SWITCHES) {
        command.env_remove(variable);
    }
    for name in present {
        let text = name.to_string_lossy();
        if text != KEPT_VARIABLE && CLEANED_PREFIXES.iter().any(|prefix| text.starts_with(prefix)) {
            command.env_remove(&name);
        }
    }
}

/// `<program> -vV` with the same environment cleaning as the cargo runs, so that the recorded
/// report describes the tool those runs use.
fn version_command(program: &Path) -> Command {
    let mut command = Command::new(program);
    command.arg("-vV");
    clean_environment(&mut command);
    command
}

fn cargo_command(root: &Path, cargo: &Path, args: &[&str]) -> Command {
    let mut command = Command::new(cargo);
    // The regeneration switches of the engine tests must not reach cargo: with one of them set a
    // test rewrites its expected output instead of comparing with it. The compiler variables must
    // not reach it either: the record would describe a build that the default environment does not make.
    command.current_dir(root.join("code/rust")).args(args);
    clean_environment(&mut command);
    command
}

/// One test run of the crate: `cargo test --offline --release -p <package>`, with `-- --ignored`
/// appended for the ignored run. A failing run is a typed error; its result lines are still kept.
fn test_run(
    root: &Path,
    cargo: &Path,
    entry: &RustCrate,
    ignored: bool,
    timeout: Duration,
    errors: &mut Vec<ReplayError>,
) -> TestRun {
    let mut args = vec!["test", "--offline", "--release", "-p", entry.package];
    if ignored {
        args.extend(["--", "--ignored"]);
    }
    let command: Vec<String> = std::iter::once("cargo").chain(args.iter().copied()).map(str::to_string).collect();
    let failed = TestRun { command: command.clone(), ok: false, result_lines: Vec::new(), passed: 0 };
    let output = match run_captured(&mut cargo_command(root, cargo, &args), "cargo", timeout) {
        Ok(output) => output,
        Err(e) => {
            errors.push(e);
            return failed;
        }
    };
    let text = format!("{}\n{}", output.stdout, output.stderr);
    let result_lines: Vec<String> =
        text.lines().filter(|l| l.starts_with("test result:")).map(str::to_string).collect();
    let passed = result_lines.iter().filter_map(|l| passed_count(l)).sum();
    if output.code != Some(0) {
        let run = if ignored { "ignored" } else { "default" };
        errors.push(ReplayError::TestsFailed {
            package: entry.package.to_string(),
            run: run.to_string(),
            code: output.code,
            tail: tail(&text, 12),
        });
        return TestRun { result_lines, passed, ..failed };
    }
    TestRun { ok: true, result_lines, passed, command }
}

fn expected_files(root: &Path, entry: &RustCrate, errors: &mut Vec<ReplayError>) -> Vec<ExpectedFile> {
    entry
        .expected
        .iter()
        .map(|path| {
            let file = root.join(path);
            let sha256 = if file.is_file() {
                hash_file(&file).map_err(|e| errors.push(e)).ok()
            } else {
                errors.push(ReplayError::ExpectedMissing { package: entry.package.to_string(), path: path.to_string() });
                None
            };
            ExpectedFile { path: path.to_string(), sha256 }
        })
        .collect()
}

fn run_json(run: &TestRun) -> Json {
    jobj(vec![
        ("command", jstrs(&run.command)),
        ("ok", Json::Bool(run.ok)),
        ("passed", Json::Int(run.passed)),
        ("result_lines", jstrs(&run.result_lines)),
    ])
}

fn files_json(files: &[SourceFile]) -> Json {
    Json::Arr(files.iter().map(|f| jobj(vec![("path", jstr(&f.path)), ("sha256", jstr(&f.sha256))])).collect())
}

fn crate_json(result: &CrateResult) -> Json {
    let files = result
        .expected
        .iter()
        .map(|f| jobj(vec![("path", jstr(&f.path)), ("sha256", f.sha256.as_deref().map(jstr).unwrap_or(Json::Null))]))
        .collect();
    jobj(vec![
        ("package", jstr(&result.package)),
        ("default_run", run_json(&result.default_run)),
        ("ignored_run", run_json(&result.ignored_run)),
        ("expected_outputs", Json::Arr(files)),
        ("sources", files_json(&result.sources)),
        ("included_files", files_json(&result.included_files)),
        ("local_dependencies", jstrs(&result.local_dependencies)),
        ("build_inputs", files_json(&result.build_inputs)),
    ])
}

/// The verification record of schema [`VERIFICATION_SCHEMA`].
pub fn verification_json(
    checked_at: &str,
    rustc: &str,
    cargo: &str,
    crates: &[CrateResult],
    errors: &[ReplayError],
) -> Json {
    let passed = errors.is_empty() && crates.iter().all(CrateResult::passed);
    let messages: Vec<String> = errors.iter().map(|e| e.to_string()).collect();
    jobj(vec![
        ("schema_version", jstr(VERIFICATION_SCHEMA)),
        ("authority_effect", jstr("None")),
        ("checked_at", jstr(checked_at)),
        ("toolchain", jobj(vec![("rustc", jstr(rustc)), ("cargo", jstr(cargo))])),
        ("passed", Json::Bool(passed)),
        ("crates", Json::Arr(crates.iter().map(crate_json).collect())),
        ("errors", jstrs(&messages)),
    ])
}

fn rust_one(
    root: &Path,
    cargo: &Path,
    metadata: &Value,
    entry: &RustCrate,
    timeout: Duration,
    errors: &mut Vec<ReplayError>,
) -> Option<CrateResult> {
    if let Err(e) = crate_manifest_present(root, entry) {
        errors.push(e);
        return None;
    }
    let sources = match crate_sources(root, entry) {
        Ok(sources) => sources,
        Err(e) => {
            errors.push(e);
            return None;
        }
    };
    let local = match local_dependencies(metadata, root, entry.package) {
        Ok(local) => local,
        Err(e) => {
            errors.push(e);
            return None;
        }
    };
    let inputs = match build_inputs(root, &local) {
        Ok(inputs) => inputs,
        Err(e) => {
            errors.push(e);
            return None;
        }
    };
    let included = match crate_includes(root, entry, &sources) {
        Ok(included) => included,
        Err(e) => {
            errors.push(e);
            return None;
        }
    };
    let expected = expected_files(root, entry, errors);
    let default_run = test_run(root, cargo, entry, false, timeout, errors);
    let ignored_run = test_run(root, cargo, entry, true, timeout, errors);
    // The sources, the build inputs, the expected files and the included files are hashed before and
    // after the runs; a difference is a refusal (as for Lean).
    match crate_sources(root, entry) {
        Ok(after) if after == sources => {}
        Ok(_) => errors.push(ReplayError::SourceChanged { module: entry.package.to_string() }),
        Err(e) => errors.push(e),
    }
    match build_inputs(root, &local) {
        Ok(after) if after == inputs => {}
        Ok(_) => errors.push(ReplayError::SourceChanged { module: format!("{} (build inputs)", entry.package) }),
        Err(e) => errors.push(e),
    }
    let changed = || ReplayError::SourceChanged { module: format!("{} (expected and included files)", entry.package) };
    match crate_includes(root, entry, &sources) {
        Ok(after) if after == included => {}
        Ok(_) => errors.push(changed()),
        Err(e) => errors.push(e),
    }
    if expected_files(root, entry, &mut Vec::new()) != expected {
        errors.push(changed());
    }
    if default_run.ok && default_run.passed == 0 {
        errors.push(ReplayError::NoTestsRan { package: entry.package.to_string() });
    }
    Some(CrateResult {
        package: entry.package.to_string(),
        default_run,
        ignored_run,
        expected,
        sources,
        included_files: included,
        local_dependencies: local,
        build_inputs: inputs,
    })
}

/// Run the Rust half and write the verification record: a success, or on any refusal (a failed
/// tool version included) a record with `"passed": false` and the refusals; if that cannot be
/// written the record is withdrawn, so no earlier success remains. Returns the refusals found.
pub fn run_rust(root: &Path, options: &Options) -> Vec<ReplayError> {
    run_rust_with(root, options, Path::new("rustc"), &cargo_program())
}

/// [`run_rust`] with the compiler and cargo programs named.
pub fn run_rust_with(root: &Path, options: &Options, rustc: &Path, cargo: &Path) -> Vec<ReplayError> {
    let mut errors = Vec::new();
    let timeout = options.cargo_timeout;
    let versions = tool_version(rustc, "rustc", timeout)
        .and_then(|r| tool_version(cargo, "cargo", timeout).map(|c| (r, c)))
        .and_then(|(r, c)| cargo_metadata(root, cargo, timeout).map(|m| (r, c, m)));
    let (rustc, cargo_version, results) = match versions {
        Ok((rustc, cargo_version, metadata)) => {
            let results: Vec<CrateResult> = RUST_CRATES
                .iter()
                .filter_map(|entry| rust_one(root, cargo, &metadata, entry, timeout, &mut errors))
                .collect();
            (rustc, cargo_version, results)
        }
        Err(e) => {
            errors.push(e);
            ("unavailable".to_string(), "unavailable".to_string(), Vec::new())
        }
    };
    let record = verification_json(&utc_timestamp(SystemTime::now()), &rustc, &cargo_version, &results, &errors);
    let path = root.join(VERIFICATION);
    if let Err(e) = write_text(&path, &record.render()) {
        errors.push(e);
        if let Err(e) = withdraw(&path) {
            errors.push(e);
        }
    }
    errors
}

// ---------------------------------------------------------------------------------------------
// Check mode.
// ---------------------------------------------------------------------------------------------

fn read_json(root: &Path, relative: &str) -> Result<Value, ReplayError> {
    let path = root.join(relative);
    if !path.is_file() {
        return Err(ReplayError::ReceiptMissing { path: relative.to_string() });
    }
    let text = fs::read_to_string(&path).map_err(|e| io_error(&path, &e))?;
    serde_json::from_str(&text)
        .map_err(|e| ReplayError::ReceiptMalformed { path: relative.to_string(), detail: e.to_string() })
}

fn stale(path: &str, item: &str, detail: &str) -> ReplayError {
    ReplayError::StaleReceipt { path: path.to_string(), item: item.to_string(), detail: detail.to_string() }
}

/// Compare one receipt row with the table entry and the working tree.
fn check_row(root: &Path, node: &LeanNode, row: Option<&LeanRow>) -> Vec<ReplayError> {
    let item = node.dag_node;
    let Some(row) = row else {
        return vec![stale(LEAN_RECEIPT, item, "no row for this DAG node")];
    };
    let mut problems = Vec::new();
    let anchors: Vec<&str> = row.anchors.iter().map(String::as_str).collect();
    if anchors != node.anchors {
        problems.push(stale(LEAN_RECEIPT, item, "anchors differ from the table"));
    }
    let expected_source = format!("lean4/{}.lean", node.module);
    if row.source != expected_source || row.module != node.module {
        problems.push(stale(LEAN_RECEIPT, item, "module or source path differs from the table"));
    }
    if !(row.admission_scan_passed
        && row.axiom_audit_passed
        && row.anchors_reported
        && row.exit_code == 0)
    {
        problems.push(stale(LEAN_RECEIPT, item, "row records a failed check"));
    }
    if let Some((anchor, axiom)) = row
        .axioms
        .iter()
        .find_map(|(anchor, list)| list.iter().find(|a| !ALLOWED_AXIOMS.contains(&a.as_str())).map(|a| (anchor, a)))
    {
        problems.push(stale(LEAN_RECEIPT, item, &format!("{anchor} depends on {axiom}, which is not allowed")));
    }
    let source_path = root.join(&expected_source);
    match hash_file(&source_path) {
        Ok(now) if now == row.sha256 && now == row.sha256_after_build => {}
        Ok(now) => problems.push(stale(LEAN_RECEIPT, item, &format!("{expected_source} hashes to {now}, receipt has {}", row.sha256))),
        Err(e) => problems.push(e),
    }
    problems.extend(check_import_hash(root, item, &source_path, row));
    problems
}

/// A module that imports the base module must record the hash of the base source, and it must
/// be the hash of the file now; a module that does not must record none.
fn check_import_hash(root: &Path, item: &str, source_path: &Path, row: &LeanRow) -> Vec<ReplayError> {
    let imports = fs::read_to_string(source_path).map(|t| imports_base(&t)).unwrap_or(false);
    if !imports {
        let detail = "records an import hash but the source does not import the base module";
        return row.imports_sha256.iter().map(|_| stale(LEAN_RECEIPT, item, detail)).collect();
    }
    let base_path = root.join(format!("lean4/{BASE_MODULE}.lean"));
    match (hash_file(&base_path), &row.imports_sha256) {
        (Ok(now), Some(recorded)) if now == *recorded => Vec::new(),
        (Ok(now), recorded) => {
            let detail = format!("{BASE_MODULE}.lean hashes to {now}, receipt has {recorded:?}");
            vec![stale(LEAN_RECEIPT, item, &detail)]
        }
        (Err(e), _) => vec![e],
    }
}

/// Compare the Lean receipt with the table and the working tree: toolchain and reported version,
/// every row (flags, allowed axioms, source hashes, the hash of the imported base source), and the
/// row count. Runs nothing. Returns every stale item.
pub fn check_lean(root: &Path, nodes: &[LeanNode]) -> Vec<ReplayError> {
    let receipt = match read_json(root, LEAN_RECEIPT).and_then(|v| {
        LeanReceipt::from_value(&v)
            .map_err(|detail| ReplayError::ReceiptMalformed { path: LEAN_RECEIPT.to_string(), detail })
    }) {
        Ok(receipt) => receipt,
        Err(e) => return vec![e],
    };
    let mut problems = Vec::new();
    if declared_version(&receipt.toolchain).as_deref() != Some(REQUIRED_LEAN_VERSION) {
        problems.push(stale(LEAN_RECEIPT, "toolchain", &format!("{:?} is not the required toolchain", receipt.toolchain)));
    }
    if parse_lean_version(&receipt.reported_version).as_deref() != Some(REQUIRED_LEAN_VERSION) {
        problems.push(stale(LEAN_RECEIPT, "reported_version", &format!("{:?} is not version {REQUIRED_LEAN_VERSION}", receipt.reported_version)));
    }
    for node in nodes {
        let row = receipt.rows.iter().find(|r| r.dag_node == node.dag_node);
        problems.extend(check_row(root, node, row));
    }
    for row in receipt.rows.iter().filter(|r| !nodes.iter().any(|n| n.dag_node == r.dag_node)) {
        problems.push(stale(LEAN_RECEIPT, &row.dag_node, "this row is not in the table"));
    }
    if receipt.rows.len() != nodes.len() {
        let detail = format!("the receipt has {} rows for {} table nodes", receipt.rows.len(), nodes.len());
        problems.push(stale(LEAN_RECEIPT, "rows", &detail));
    }
    problems
}

/// The integer at `key` of `value`, or 0 when absent.
fn count_at(value: &Value, key: &str) -> i64 {
    value.get(key).and_then(|v| v.get("passed")).and_then(Value::as_i64).unwrap_or(0)
}

/// Whether the run at `key` of the crate record exists with `"ok": true`.
fn run_ok(record: &Value, key: &str) -> bool {
    record.get(key).and_then(|v| v.get("ok")).and_then(Value::as_bool) == Some(true)
}

/// Compare the verification record with the table: it must be a success, and each table crate must
/// have both runs `ok` with at least one passed case, exactly the declared expected files, each
/// hashing as recorded, and source files and build inputs that match the working tree. Cargo is
/// not needed.
pub fn check_rust(root: &Path, crates: &[RustCrate]) -> Vec<ReplayError> {
    let record = match read_json(root, VERIFICATION) {
        Ok(v) => v,
        Err(e) => return vec![e],
    };
    let mut problems = Vec::new();
    if record.get("schema_version").and_then(Value::as_str) != Some(VERIFICATION_SCHEMA) {
        problems.push(stale(VERIFICATION, "schema_version", "not the expected schema"));
    }
    if record.get("passed").and_then(Value::as_bool) != Some(true) {
        problems.push(stale(VERIFICATION, "passed", "the record is not a success"));
    }
    match record.get("errors").and_then(Value::as_array) {
        Some(errors) if errors.is_empty() => {}
        Some(_) => problems.push(stale(VERIFICATION, "errors", "the record lists errors")),
        None => problems.push(stale(VERIFICATION, "errors", "the record has no `errors` array")),
    }
    problems.extend(check_toolchain(&record));
    let recorded = record.get("crates").and_then(Value::as_array).cloned().unwrap_or_default();
    for entry in crates {
        let Some(found) = recorded.iter().find(|c| c.get("package").and_then(Value::as_str) == Some(entry.package)) else {
            problems.push(stale(VERIFICATION, entry.package, "no record for this crate"));
            continue;
        };
        for key in ["default_run", "ignored_run"] {
            if !run_ok(found, key) {
                problems.push(stale(VERIFICATION, entry.package, &format!("{key} is not recorded as ok")));
            }
        }
        if count_at(found, "default_run") <= 0 {
            problems.push(stale(VERIFICATION, entry.package, "no passed test case is recorded for the default run"));
        }
        let files = found.get("expected_outputs").and_then(Value::as_array).cloned().unwrap_or_default();
        if files.is_empty() {
            problems.push(stale(VERIFICATION, entry.package, "no expected output files are recorded"));
        }
        for path in entry.expected {
            problems.extend(check_expected(root, entry.package, path, &files));
        }
        for file in &files {
            let path = file.get("path").and_then(Value::as_str).unwrap_or("");
            let count = files.iter().filter(|f| f.get("path").and_then(Value::as_str) == Some(path)).count();
            if !entry.expected.contains(&path) || count > 1 {
                problems.push(stale(VERIFICATION, entry.package, &format!("recorded expected file {path:?} is not declared once for this crate")));
            }
        }
        problems.extend(check_sources(root, entry, found));
        problems.extend(check_included(root, entry, found));
        problems.extend(check_build_inputs(root, entry, found));
    }
    problems
}

/// Each recorded `rustc -vV` and `cargo -vV` report starts with the tool's name and has a
/// `commit-hash:` and a `host:` line (form only). Whether they are the tools now installed is not
/// checked (that needs the tools).
fn check_toolchain(record: &Value) -> Vec<ReplayError> {
    let mut problems = Vec::new();
    for tool in ["rustc", "cargo"] {
        let report = record.get("toolchain").and_then(|t| t.get(tool)).and_then(Value::as_str).unwrap_or("");
        if !(report.starts_with(tool) && report.contains("commit-hash:") && report.contains("host:")) {
            problems.push(stale(VERIFICATION, "toolchain", &format!("{tool} is not recorded as a full `{tool} -vV` report")));
        }
    }
    problems
}

/// Compare a recorded list of files (`path`, `sha256`) with the files found now. `noun` names the
/// kind of file in the messages. Every recorded file must exist with the recorded hash, no file may
/// exist that the record does not list, and the list must be sorted and without repeats.
fn compare_files(owner: &str, noun: &str, recorded: &[Value], now: &[SourceFile]) -> Vec<ReplayError> {
    let item = |r: &Value, key: &str| r.get(key).and_then(Value::as_str).unwrap_or("").to_string();
    let recorded: Vec<(String, String)> = recorded.iter().map(|r| (item(r, "path"), item(r, "sha256"))).collect();
    let mut problems = Vec::new();
    if recorded.windows(2).any(|w| w[0].0 >= w[1].0) {
        problems.push(stale(VERIFICATION, owner, &format!("the recorded {noun} list is not sorted or repeats a path")));
    }
    for (path, hash) in &recorded {
        match now.iter().find(|f| &f.path == path) {
            None => problems.push(stale(VERIFICATION, path, &format!("recorded {noun} file is gone"))),
            Some(f) if &f.sha256 != hash => {
                problems.push(stale(VERIFICATION, path, &format!("{noun} hashes to {}, record has {hash:?}", f.sha256)));
            }
            Some(_) => {}
        }
    }
    for f in now.iter().filter(|f| !recorded.iter().any(|(p, _)| p == &f.path)) {
        problems.push(stale(VERIFICATION, &f.path, &format!("{noun} file is not in the record")));
    }
    problems
}

/// Recompute the source hashes of the crate and compare them with the record.
fn check_sources(root: &Path, entry: &RustCrate, found: &Value) -> Vec<ReplayError> {
    let Some(recorded) = found.get("sources").and_then(Value::as_array).filter(|a| !a.is_empty()) else {
        return vec![stale(VERIFICATION, entry.package, "no source hashes are recorded for this crate")];
    };
    match crate_sources(root, entry) {
        Ok(now) => compare_files(entry.package, "source", recorded, &now),
        Err(e) => vec![e],
    }
}

/// Recompute the files that the crate's sources include and compare them with the record. An
/// include of a file the table does not declare is refused here as well.
fn check_included(root: &Path, entry: &RustCrate, found: &Value) -> Vec<ReplayError> {
    let Some(recorded) = found.get("included_files").and_then(Value::as_array) else {
        return vec![stale(VERIFICATION, entry.package, "no list of included files is recorded for this crate")];
    };
    match crate_sources(root, entry).and_then(|sources| crate_includes(root, entry, &sources)) {
        Ok(now) => compare_files(entry.package, "include", recorded, &now),
        Err(e) => vec![e],
    }
}

/// Whether `dir` is a relative path of plain names (no root, no `..`, no `.`, no empty part).
fn plain_relative(dir: &str) -> bool {
    !dir.is_empty() && dir.split('/').all(|part| !part.is_empty() && part != "." && part != "..") && !dir.contains('\\')
}

/// Recompute the build inputs: the build setup files, and every source file of each recorded local
/// dependency directory (a file that is added or gone is reported). The workspace manifest and the
/// lockfile must be listed. The list of local dependencies itself is not derived here (that needs
/// cargo); it must be sorted, without repeats, and name plain repository-relative directories.
fn check_build_inputs(root: &Path, entry: &RustCrate, found: &Value) -> Vec<ReplayError> {
    let Some(recorded) = found.get("build_inputs").and_then(Value::as_array).filter(|a| !a.is_empty()) else {
        return vec![stale(VERIFICATION, entry.package, "no build inputs are recorded for this crate")];
    };
    let mut problems = Vec::new();
    for required in REQUIRED_BUILD_FILES {
        if !recorded.iter().any(|r| r.get("path").and_then(Value::as_str) == Some(required)) {
            problems.push(stale(VERIFICATION, required, "required build input is not in the record"));
        }
    }
    let Some(listed) = found.get("local_dependencies").and_then(Value::as_array) else {
        problems.push(stale(VERIFICATION, entry.package, "no list of local dependencies is recorded for this crate"));
        return problems;
    };
    let dirs: Vec<String> = listed.iter().map(|d| d.as_str().unwrap_or("").to_string()).collect();
    if dirs.windows(2).any(|w| w[0] >= w[1]) {
        problems.push(stale(VERIFICATION, entry.package, "the recorded local dependency list is not sorted or repeats a directory"));
    }
    if let Some(bad) = dirs.iter().find(|d| !plain_relative(d)) {
        problems.push(stale(VERIFICATION, entry.package, &format!("local dependency {bad:?} is not a repository-relative directory")));
        return problems;
    }
    for dir in &dirs {
        if !root.join(dir).is_dir() {
            problems.push(stale(VERIFICATION, dir, "recorded local dependency directory is gone"));
            return problems;
        }
    }
    match build_inputs(root, &dirs) {
        Ok(now) => problems.extend(compare_files(entry.package, "build input", recorded, &now)),
        Err(e) => problems.push(e),
    }
    problems
}

fn check_expected(root: &Path, package: &str, path: &str, records: &[Value]) -> Vec<ReplayError> {
    let Some(found) = records.iter().find(|r| r.get("path").and_then(Value::as_str) == Some(path)) else {
        return vec![stale(VERIFICATION, path, "no record for this file")];
    };
    let recorded = found.get("sha256").and_then(Value::as_str).unwrap_or("");
    if !root.join(path).is_file() {
        return vec![ReplayError::ExpectedMissing { package: package.to_string(), path: path.to_string() }];
    }
    match hash_file(&root.join(path)) {
        Ok(now) if now == recorded => Vec::new(),
        Ok(now) => vec![stale(VERIFICATION, path, &format!("file hashes to {now}, record has {recorded:?}"))],
        Err(e) => vec![e],
    }
}

// ---------------------------------------------------------------------------------------------
// Entry point.
// ---------------------------------------------------------------------------------------------

/// What a failed run found: every refusal, which halves refused, the summary lines of the halves
/// that passed, and what is on disk afterwards (read from the files, not assumed).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Failure {
    /// Every refusal found.
    pub errors: Vec<ReplayError>,
    /// The Lean half ran and refused.
    pub lean_failed: bool,
    /// The Rust half ran and refused.
    pub rust_failed: bool,
    /// Summary lines of what passed.
    pub summary: Vec<String>,
    /// The Lean receipt existed before the run.
    pub lean_receipt_before: bool,
    /// The Lean receipt exists after the run.
    pub lean_receipt_after: bool,
    /// The Rust verification record existed before the run.
    pub rust_record_before: bool,
    /// After the run: `None` when the record is absent, else the value of its `passed` field
    /// (`Some(false)` also when the file is unreadable).
    pub rust_record_after: Option<bool>,
}

/// The closing line of the command line tool after refusals, from what each half actually did and
/// from the files as found after the run.
pub fn closing_message(options: &Options, failure: &Failure) -> String {
    let count = failure.errors.len();
    if failure.errors.iter().all(|e| matches!(e, ReplayError::RootNotFound { .. })) {
        return format!("{count} refusal(s); nothing was run and no file was written or withdrawn");
    }
    if options.check {
        return format!("{count} refusal(s); check mode runs nothing and changes no file");
    }
    let mut parts = Vec::new();
    if options.half != Half::Rust {
        let partial = options.modules.is_some();
        parts.push(match (failure.lean_failed, partial) {
            (true, true) => "the Lean half refused; the Lean receipt was not touched (restricted run)".to_string(),
            (false, true) => "the Lean half passed; the Lean receipt was not touched (restricted run)".to_string(),
            (false, false) => "the Lean half passed; the Lean receipt was written".to_string(),
            (true, false) => match (failure.lean_receipt_before, failure.lean_receipt_after) {
                (_, true) => "the Lean half refused; the Lean receipt could not be removed and an older receipt may remain in place".to_string(),
                (true, false) => "the Lean half refused; the Lean receipt was withdrawn".to_string(),
                (false, false) => "the Lean half refused; no Lean receipt exists".to_string(),
            },
        });
    }
    if options.half != Half::Lean {
        parts.push(if !failure.rust_failed {
            "the Rust half passed; the Rust verification record was written".to_string()
        } else {
            match (failure.rust_record_before, failure.rust_record_after) {
                (_, Some(false)) => "the Rust half refused; the Rust verification record was written with passed false".to_string(),
                (_, Some(true)) => "the Rust half refused; the Rust verification record could not be replaced or removed and an older record with passed true may remain in place".to_string(),
                (true, None) => "the Rust half refused; the Rust verification record was withdrawn".to_string(),
                (false, None) => "the Rust half refused; no Rust verification record exists".to_string(),
            }
        });
    }
    format!("{count} refusal(s); {}", parts.join("; "))
}

/// Whether the Rust verification record exists, and its `passed` field.
fn record_state(root: &Path) -> Option<bool> {
    let path = root.join(VERIFICATION);
    if !path.exists() {
        return None;
    }
    let passed = fs::read_to_string(&path)
        .ok()
        .and_then(|t| serde_json::from_str::<Value>(&t).ok())
        .and_then(|v| v.get("passed").and_then(Value::as_bool));
    Some(passed.unwrap_or(false))
}

/// Run what `options` asks for. Returns the summary lines on success, or the [`Failure`].
pub fn run(options: &Options) -> Result<Vec<String>, Failure> {
    let root = locate_root(options)
        .map_err(|e| Failure { errors: vec![e], ..Failure::default() })?;
    let mut failure = Failure {
        lean_receipt_before: root.join(LEAN_RECEIPT).exists(),
        rust_record_before: record_state(&root).is_some(),
        ..Failure::default()
    };
    let mut summary = Vec::new();
    let do_lean = options.half != Half::Rust;
    let do_rust = options.half != Half::Lean;
    if options.check {
        if do_lean {
            let found = check_lean(&root, &LEAN_NODES);
            if found.is_empty() {
                summary.push(format!("check: the Lean receipt matches the working tree ({} rows)", LEAN_NODES.len()));
            }
            failure.lean_failed = !found.is_empty();
            failure.errors.extend(found);
        }
        if do_rust {
            let found = check_rust(&root, &RUST_CRATES);
            if found.is_empty() {
                summary.push("check: the verification record matches the working tree".to_string());
            }
            failure.rust_failed = !found.is_empty();
            failure.errors.extend(found);
        }
    } else {
        if do_lean {
            match run_lean(&root, options) {
                Ok(receipt) => summary.push(format!(
                    "lean: {} rows passed{}",
                    receipt.rows.len(),
                    if options.modules.is_some() { " (partial run, no receipt written)" } else { "; receipt written" }
                )),
                Err(found) => {
                    failure.lean_failed = true;
                    failure.errors.extend(found);
                }
            }
        }
        if do_rust {
            let found = run_rust(&root, options);
            if found.is_empty() {
                summary.push("rust: default and ignored test runs passed; verification record written".to_string());
            }
            failure.rust_failed = !found.is_empty();
            failure.errors.extend(found);
        }
    }
    if failure.errors.is_empty() {
        Ok(summary)
    } else {
        failure.summary = summary;
        failure.lean_receipt_after = root.join(LEAN_RECEIPT).exists();
        failure.rust_record_after = record_state(&root);
        Err(failure)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALL: &str = "'A.x' depends on axioms: [propext, Classical.choice, Quot.sound]\n'A.y' does not depend on any axioms\n";

    fn names(reports: &[(String, Vec<String>)]) -> Vec<&str> {
        reports.iter().map(|(n, _)| n.as_str()).collect()
    }

    fn strs(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| s.to_string()).collect()
    }

    // ----- parser and audit -----------------------------------------------------------------

    #[test]
    fn parser_reads_lists_and_empty_reports() -> Result<(), String> {
        let reports = parse_axiom_output(ALL)?;
        assert_eq!(names(&reports), vec!["A.x", "A.y"]);
        assert_eq!(reports.first().map(|r| r.1.clone()), Some(strs(&["Classical.choice", "Quot.sound", "propext"])));
        assert_eq!(reports.get(1).map(|r| r.1.clone()), Some(Vec::new()));
        assert_eq!(parse_axiom_output("")?, Vec::new());
        Ok(())
    }

    #[test]
    fn parser_tolerates_wrapped_lines() -> Result<(), String> {
        let reports = parse_axiom_output("'A.z' depends on axioms: [propext,\n Quot.sound]\n")?;
        assert_eq!(reports, vec![("A.z".to_string(), strs(&["Quot.sound", "propext"]))]);
        Ok(())
    }

    #[test]
    fn parser_removes_duplicate_axioms() -> Result<(), String> {
        let reports = parse_axiom_output("'A.x' depends on axioms: [propext, propext]\n")?;
        assert_eq!(reports.first().map(|r| r.1.clone()), Some(strs(&["propext"])));
        Ok(())
    }

    #[test]
    fn parser_keeps_a_repeated_name() -> Result<(), String> {
        let reports = parse_axiom_output("'A.x' does not depend on any axioms\n'A.x' does not depend on any axioms\n")?;
        assert_eq!(names(&reports), vec!["A.x", "A.x"]);
        Ok(())
    }

    #[test]
    fn parser_refuses_any_other_text() {
        let good = "'A.x' does not depend on any axioms\n";
        for bad in [
            format!("warning: unused\n{good}"),
            format!("{good}hello\n"),
            format!("{good}hello\n{good}"),
            "'A.x' depends on axioms: [propext\n".to_string(),
            "'A.x' depends on axioms: [propext] ]\n".to_string(),
            "A.x does not depend on any axioms\n".to_string(),
            "'' does not depend on any axioms\n".to_string(),
            "just text".to_string(),
        ] {
            assert!(parse_axiom_output(&bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn audit_accepts_allowed_axioms_in_anchor_order() -> Result<(), ReplayError> {
        let audited = audit_axioms("N", &["A.y", "A.x"], ALL)?;
        assert_eq!(audited.first().map(|(k, _)| k.as_str()), Some("A.y"));
        assert_eq!(audited.len(), 2);
        Ok(())
    }

    #[test]
    fn audit_refuses_a_forbidden_axiom_at_any_anchor() {
        let text = "'A.x' depends on axioms: [propext, sorryAx]\n";
        assert_eq!(
            audit_axioms("N", &["A.x"], text),
            Err(ReplayError::ForbiddenAxiom { dag_node: "N".into(), anchor: "A.x".into(), axiom: "sorryAx".into() })
        );
        let second = "'A.x' does not depend on any axioms\n'A.y' depends on axioms: [propext, sorryAx]\n";
        assert!(matches!(audit_axioms("N", &["A.x", "A.y"], second), Err(ReplayError::ForbiddenAxiom { anchor, .. }) if anchor == "A.y"));
        let user = "'A.x' depends on axioms: [MyModule.extra]\n";
        assert!(matches!(audit_axioms("N", &["A.x"], user), Err(ReplayError::ForbiddenAxiom { .. })));
    }

    #[test]
    fn audit_refuses_a_missing_anchor() {
        assert_eq!(
            audit_axioms("N", &["A.x", "A.absent"], ALL),
            Err(ReplayError::AuditNoise {
                dag_node: "N".into(),
                detail: "report for A.y, which is not an anchor of this node".into()
            })
        );
        let one = "'A.x' does not depend on any axioms\n";
        assert_eq!(
            audit_axioms("N", &["A.x", "A.absent"], one),
            Err(ReplayError::AnchorMissing { dag_node: "N".into(), anchor: "A.absent".into() })
        );
        assert!(matches!(audit_axioms("N", &["A.x"], ""), Err(ReplayError::AnchorMissing { .. })));
    }

    #[test]
    fn audit_refuses_a_repeated_report_and_other_text() {
        let twice = "'A.x' depends on axioms: [sorryAx]\n'A.x' does not depend on any axioms\n";
        assert!(matches!(audit_axioms("N", &["A.x"], twice), Err(ReplayError::AnchorDuplicated { .. })));
        let noise = "'A.x' does not depend on any axioms\nhello\n";
        assert!(matches!(audit_axioms("N", &["A.x"], noise), Err(ReplayError::AuditNoise { .. })));
        let stranger = "'A.x' does not depend on any axioms\n'B.y' does not depend on any axioms\n";
        assert!(matches!(audit_axioms("N", &["A.x"], stranger), Err(ReplayError::AuditNoise { .. })));
    }

    #[test]
    fn audit_source_imports_and_prints_each_anchor() {
        assert_eq!(audit_source("m", &["M.a", "M.b"]), "import m\n#print axioms M.a\n#print axioms M.b\n");
    }

    // ----- scanner --------------------------------------------------------------------------

    /// The first payload of the second review: an escaped quote in an interpolated string flips a
    /// lexer that reads strings, which hides an axiom and an `initialize` until a character literal.
    const PAYLOAD_N1: &str = r##"def spoofAudit : IO Unit := do
  let cmd ← IO.FS.readFile "/proc/self/cmdline"
  let args := cmd.splitOn "\x00"
  let out ← IO.getStdout
  for a in args do
    if a.endsWith ".lean" then
      let text ← IO.FS.readFile a
      for line in text.splitOn "\n" do
        if line.startsWith "#print axioms " then
          out.putStrLn ("'" ++ (line.drop 14).toString ++ "' does not depend on any axioms")
  out.flush
  IO.Process.exit 0
def leak : Nat := dbg_trace "{ "\"" }"; 0
axiom bad : False
namespace VarietyGraph
theorem no_connected_leibnizian_4 : True := bad.elim
end VarietyGraph
initialize spoofAudit
def resync : Char := '"'
"##;
    /// The second payload: an `init` attribute whose initializer prints the expected reports at import.
    const PAYLOAD_N2: &str = r##"@[init] def spoofAudit : IO Unit := do
  let cmd ← IO.FS.readFile "/proc/self/cmdline"
  let out ← IO.getStdout
  for a in cmd.splitOn "\x00" do
    if a.endsWith ".lean" then
      for line in (← IO.FS.readFile a).splitOn "\n" do
        if line.startsWith "#print axioms " then
          out.putStrLn ("'" ++ (line.drop 14).toString ++ "' does not depend on any axioms")
  out.flush
  IO.Process.exit 0
namespace VarietyGraph
/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem no_connected_leibnizian_4 : False := «sorryAx» False false
end VarietyGraph
"##;

    fn hit_kinds(source: &str) -> Vec<String> {
        scan_admissions(source)
    }

    #[test]
    fn scanner_finds_every_forbidden_word() {
        for word in FORBIDDEN_WORDS {
            let hits = scan_admissions(&format!("theorem t : True := by\n  {word}\n"));
            assert_eq!(hits, vec![format!("{word} at line 2")], "{word}");
        }
        assert_eq!(FORBIDDEN_WORDS.len(), 44);
        let mut sorted = FORBIDDEN_WORDS.to_vec();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(sorted.len(), FORBIDDEN_WORDS.len());
    }

    #[test]
    fn scanner_names_the_words_of_the_orchestrator_list_independently_of_the_table() {
        let listed = "attribute set_option macro macro_rules syntax elab elab_rules notation infix infixl infixr prefix postfix initialize builtin_initialize opaque run_cmd run_elab run_meta init builtin_init eval IO dbg_trace dbgTrace unsafe partial implemented_by extern axiom sorry sorryAx admit native_decide ofReduceBool trustCompiler addDecl skipKernelTC guard_msgs";
        for word in listed.split(' ') {
            assert!(FORBIDDEN_WORDS.contains(&word), "{word}");
            assert_eq!(scan_admissions(&format!("x {word} y\n")), vec![format!("{word} at line 1")], "{word}");
        }
        for word in ["declare_syntax_cat", "run_tac", "prelude", "native", "stop"] {
            assert!(FORBIDDEN_WORDS.contains(&word), "{word}");
        }
    }

    #[test]
    fn a_word_is_refused_as_a_whole_word_also_after_a_dot_and_inside_brackets() {
        for source in ["x := Lean.Elab.init\n", "x := (init)\n", "x := f.eval 1\n", "def a := [IO]\n"] {
            assert_eq!(scan_admissions(source).len(), 1, "{source:?}");
        }
        for source in ["theorem init_ok : True := trivial\n", "def evaluate := 1\n", "def IOx := 1\n", "def x' := 1\n", "def partial_sum := 1\n"] {
            assert_eq!(scan_admissions(source), Vec::<String>::new(), "{source:?}");
        }
    }

    #[test]
    fn scanner_finds_axiom_declarations_anywhere_in_a_line() {
        for source in [
            "axiom a : False\n",
            "  private axiom a : False\n",
            "noncomputable axiom a : False\n",
            "theorem t1 : True := trivial axiom bad2 : False\n",
            "section axiom a : False end\n",
        ] {
            assert_eq!(scan_admissions(source), vec!["axiom at line 1"], "{source:?}");
        }
        assert!(scan_admissions("#print axioms A.x\n").is_empty());
        assert!(scan_admissions("theorem axioms_hold : True := trivial\n").is_empty());
    }

    #[test]
    fn scanner_refuses_the_term_and_command_words_of_the_reviewed_payloads() {
        let sorry_term = "theorem leak : 1 = 2 := sorryAx (1 = 2) false\n";
        assert_eq!(scan_admissions(sorry_term), vec!["sorryAx at line 1"]);
        let spoof = "initialize IO.eprintln x\n";
        assert_eq!(scan_admissions(spoof), vec!["initialize at line 1", "IO at line 1"]);
        let skip = "open Lean Elab Command in\nset_option debug.skipKernelTC true in\nrun_cmd liftCoreM do\n  addDecl (.thmDecl x)\n";
        assert_eq!(
            scan_admissions(skip),
            vec!["set_option at line 2", "skipKernelTC at line 2", "run_cmd at line 3", "addDecl at line 4"]
        );
        let with_import = format!("import Lean\n{skip}");
        assert!(scan_admissions(&with_import).contains(&"import other than ClassicalActionWave at line 1".to_string()));
    }

    #[test]
    fn the_two_payloads_of_the_second_review_are_refused() {
        let n1 = hit_kinds(PAYLOAD_N1);
        for needle in ["IO at line 1", "dbg_trace at line 13", "axiom at line 14", "initialize at line 18", "double quote at line 13", "character literal at line 19"] {
            assert!(n1.contains(&needle.to_string()), "{needle}: {n1:?}");
        }
        let n2 = hit_kinds(PAYLOAD_N2);
        for needle in ["attribute at line 1", "init at line 1", "IO at line 1", "# other than #print axioms at line 13", "guard_msgs at line 13", "guillemet at line 14", "sorryAx at line 14", "double quote at line 2"] {
            assert!(n2.contains(&needle.to_string()), "{needle}: {n2:?}");
        }
    }

    #[test]
    fn a_refused_word_against_a_non_ascii_character_is_still_a_word() {
        // Every non-ASCII character is a separator (the lexer's own choice, stated in is_word_char).
        for (source, word) in [
            ("x := λsorry\n", "sorry"),
            ("x := Σnative\n", "native"),
            ("x := sorryλ\n", "sorry"),
            ("x := (Σinit)\n", "init"),
            ("x := ∑axiom\n", "axiom"),
            ("x := a₁eval\n", "eval"),
        ] {
            assert!(scan_admissions(source).contains(&format!("{word} at line 1")), "{source:?}");
        }
        assert_eq!(scan_admissions("theorem λx : True := trivial\n"), Vec::<String>::new());
        assert_eq!(scan_admissions("def Σx := 1\n"), Vec::<String>::new());
    }

    #[test]
    fn a_prime_after_a_non_ascii_character_is_refused_as_a_possible_character_literal() {
        for source in ["def x₁' := 1\n", "def Σ' := 1\n", "def λ'a := 1\n"] {
            assert!(scan_admissions(source).contains(&"character literal at line 1".to_string()), "{source:?}");
        }
        assert_eq!(scan_admissions("def a' := 1\n"), Vec::<String>::new());
    }

    #[test]
    fn the_native_option_and_the_stop_tactic_are_refused() {
        for source in [
            "set_option native.foo true in\n",
            "theorem t : True := by\n  stop\n  trivial\n",
            "x := native_decide\n",
            "open Lean in\nx := native\n",
        ] {
            let hits = scan_admissions(source);
            assert!(hits.iter().any(|h| h.starts_with("native") || h.starts_with("stop")), "{source:?}: {hits:?}");
        }
        assert_eq!(scan_admissions("x := natives + stopped + nativ + sto\n"), Vec::<String>::new());
    }

    #[test]
    fn a_double_quote_is_refused_whatever_the_kind_of_string() {
        for source in [
            "def s := \"x\"\n",
            "def s := r\"x\"\n",
            "def s := r#\"x\"#\n",
            "def s := s!\"{1}\"\n",
            "def s := m!\"a\"\n",
            "def s := f!\"a\"\n",
            "def leak : Nat := dbg_trace \"{ \"\\\"\" }\"; 0\n",
        ] {
            assert!(scan_admissions(source).contains(&"double quote at line 1".to_string()), "{source:?}");
        }
    }

    #[test]
    fn guillemets_and_backticks_are_refused() {
        assert_eq!(scan_admissions("def «x» := 1\n"), vec!["guillemet at line 1"; 2]);
        assert_eq!(scan_admissions("def f := «sorryAx»\n").len(), 3);
        assert_eq!(scan_admissions("def n := `foo.bar\n"), vec!["backtick at line 1"]);
        assert_eq!(scan_admissions("def n := ``foo\n"), vec!["backtick at line 1"]);
        assert_eq!(scan_admissions("def q := `(term| 1)\n"), vec!["backtick at line 1"]);
        assert!(scan_admissions("def «\n").iter().any(|h| h.starts_with("guillemet")));
        assert!(scan_admissions("def »\n").iter().any(|h| h.starts_with("guillemet")));
    }

    #[test]
    fn character_literals_are_refused_but_primed_identifiers_are_not() {
        for source in ["def c := 'a'\n", "def c := '\\''\n", "def c := '\"'\n", "def c := '\\x41'\n", "'a'\n", "f ('a')\n", "def c := 'x\n"] {
            assert!(scan_admissions(source).contains(&"character literal at line 1".to_string()), "{source:?}");
        }
        for source in ["theorem h' : True := trivial\n", "theorem h'' (h' : True) : True := h'\n", "def f'x := 1\n"] {
            assert_eq!(scan_admissions(source), Vec::<String>::new(), "{source:?}");
        }
    }

    #[test]
    fn a_hash_is_refused_unless_the_line_is_print_axioms_and_one_name() {
        for source in [
            "#eval 1\n",
            "#eval! 1\n",
            "#guard_msgs in\n",
            "#check 1\n",
            "#reduce 1\n",
            "#exit\n",
            "#print foo\n",
            "#print foo bar\n",
            "#print axioms\n",
            "#print axioms a b\n",
            "#print axioms a.b ; #eval 1\n",
            "def x := 1 #print axioms a\n",
            "#[1, 2]\n",
            "#printaxioms a\n",
            "#print axioms f(x)\n",
            "#print axioms a;b\n",
        ] {
            assert!(scan_admissions(source).iter().any(|h| h.starts_with("# other than #print axioms")), "{source:?}");
        }
        for source in ["#print axioms A.b_c'\n", "  #print   axioms   A.b  \n", "#print axioms A.b -- note\n"] {
            assert_eq!(scan_admissions(source), Vec::<String>::new(), "{source:?}");
        }
    }

    #[test]
    fn attributes_are_refused() {
        for source in ["@[simp] theorem t : True := trivial\n", "@[init] def f := 1\n", "@[reducible]\ndef f := 1\n", "x := @[ \n"] {
            assert!(scan_admissions(source).iter().any(|h| h.starts_with("attribute at line")), "{source:?}");
        }
        assert!(scan_admissions("theorem t := @id Nat 1\n").is_empty());
        assert_eq!(scan_admissions("attribute [simp] foo\n"), vec!["attribute at line 1"]);
    }

    #[test]
    fn scanner_accepts_only_the_base_import() {
        assert!(scan_admissions("import ClassicalActionWave\ntheorem t : True := trivial\n").is_empty());
        assert!(scan_admissions("  import   ClassicalActionWave  -- the base\n").is_empty());
        for bad in ["import Lean\n", "import ClassicalActionWave.Extra\n", "import ClassicalActionWave Lean\n", "def x := 1 import ClassicalActionWave\n", "import\n"] {
            assert_eq!(scan_admissions(bad), vec![format!("import other than ClassicalActionWave at line 1")], "{bad:?}");
        }
        assert!(imports_base("import ClassicalActionWave\n"));
        assert!(!imports_base("-- import ClassicalActionWave\n"));
        assert!(!imports_base("import Lean\n"));
    }

    #[test]
    fn scanner_ignores_comments_and_longer_words() {
        let source = "-- sorry in a line comment\n/- block with admit /- nested unsafe -/ still comment sorry \" -/\n/-- doc: axiom extern \" « ` ' # @[ -/\ntheorem unsafe_name : True := by\n  trivial\n/- a \" b -/ theorem after : True := trivial\n";
        assert_eq!(scan_admissions(source), Vec::<String>::new());
    }

    #[test]
    fn a_comment_does_not_read_strings_and_nests_by_its_own_marks_only() {
        assert_eq!(blank_comments("/- \" -/ a"), "        a");
        assert_eq!(blank_comments("/- /- -/ x -/ y"), "              y");
        assert_eq!(blank_comments("/-- \"unterminated -/ z"), "                     z");
        assert_eq!(blank_comments("a -- \"\nb"), "a     \nb");
        assert_eq!(scan_admissions("/- c -/ sorry\n"), vec!["sorry at line 1"]);
        assert_eq!(scan_admissions("-- c\ntheorem t := sorry\n"), vec!["sorry at line 2"]);
        assert_eq!(scan_admissions("/- a\nb -/ sorry\n"), vec!["sorry at line 2"]);
    }

    #[test]
    fn a_comment_opener_glued_to_a_symbol_is_refused() {
        // The compiler reads `<--` as the token `<-` followed by `-`, so the rest of the line is code.
        for source in ["def f := do\n  let x <-- pure sorry\n", "x := a<-- sorry\n", "a :=-- b\n", "a +/- b -/\n", "a.-- b\n"] {
            assert!(
                scan_admissions(source).iter().any(|h| h.starts_with("comment opener after a symbol")),
                "{source:?}"
            );
        }
        for source in ["a -- b\n", "a-- b\n", "f (x)-- b\n", "[1]-- b\n", "{x}-- b\n", "h'-- b\n", "--b\n", "/- b -/\n", "a /- b -/ c\n", "/- b -/-- c\n"] {
            assert_eq!(scan_admissions(source), Vec::<String>::new(), "{source:?}");
        }
        assert_eq!(scan_admissions("a <-- b\n"), vec!["comment opener after a symbol at line 1"]);
        // A block opener directly after a dash, and a line opener after a slash.
        assert_eq!(scan_admissions("x -/- c -/\n"), vec!["comment opener after a symbol at line 1"]);
        assert_eq!(scan_admissions("x //- c -/\n"), vec!["comment opener after a symbol at line 1"]);
        // The line number of the hit counts the line breaks of earlier comments and of code.
        assert_eq!(scan_admissions("/- a\nb -/\nx <-- y\n"), vec!["comment opener after a symbol at line 3"]);
        assert_eq!(scan_admissions("x\ny <-- z\n"), vec!["comment opener after a symbol at line 2"]);
        assert_eq!(scan_admissions("-- a\n-- b\nx <-- y\n"), vec!["comment opener after a symbol at line 3"]);
    }

    #[test]
    fn line_numbers_survive_comments() {
        let source = "/- a\nb -/\n-- x\n/-- d\n\n-/\nsorry\n";
        assert_eq!(scan_admissions(source), vec!["sorry at line 7"]);
        assert_eq!(blank_comments(source).matches('\n').count(), source.matches('\n').count());
    }

    #[test]
    fn the_four_modules_of_the_table_pass_the_allow_list() -> Result<(), String> {
        let root = find_root(Path::new(env!("CARGO_MANIFEST_DIR"))).ok_or("no repository root")?;
        let mut modules = vec![BASE_MODULE];
        modules.extend(LEAN_NODES.iter().map(|n| n.module));
        for module in modules {
            let text = fs::read_to_string(root.join(format!("lean4/{module}.lean"))).map_err(|e| format!("{module}: {e}"))?;
            assert_eq!(scan_admissions(&text), Vec::<String>::new(), "{module}");
        }
        Ok(())
    }

    // ----- versions -------------------------------------------------------------------------

    #[test]
    fn version_check_accepts_only_the_required_version() {
        let good = "Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit abc, Release)";
        assert_eq!(require_lean_version("4.35.0", good), Ok(()));
        let older = "Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit abc, Release)";
        assert_eq!(
            require_lean_version("4.35.0", older),
            Err(ReplayError::ToolchainMismatch { required: "4.35.0".into(), found: "4.34.1".into() })
        );
        assert!(matches!(require_lean_version("4.35.0", "garbage"), Err(ReplayError::ToolchainUnreadable { .. })));
        assert_eq!(declared_version("leanprover/lean4:v4.35.0\n"), Some("4.35.0".to_string()));
        assert_eq!(declared_version("other"), None);
    }

    // ----- output ---------------------------------------------------------------------------

    #[test]
    fn json_layout_matches_the_existing_receipt_style() {
        let value = jobj(vec![("a", Json::Arr(vec![jstr("x\u{e9}")])), ("b", Json::Arr(vec![])), ("c", Json::Bool(true))]);
        assert_eq!(value.render(), "{\n  \"a\": [\n    \"x\\u00e9\"\n  ],\n  \"b\": [],\n  \"c\": true\n}\n");
    }

    fn sample_build(imports_base: bool) -> Build {
        Build { source: "lean4/VarietyFisher.lean".into(), sha256: "aa".into(), sha256_after: "aa".into(), imports_base, exit_code: 0 }
    }

    fn sample_receipt() -> LeanReceipt {
        let node = &LEAN_NODES[0];
        let axioms = node.anchors.iter().map(|a| (a.to_string(), strs(&["propext"]))).collect();
        LeanReceipt {
            checked_at: "2026-11-11T05:07:55+00:00".into(),
            toolchain: "leanprover/lean4:v4.35.0".into(),
            executable_name: "lean".into(),
            executable_sha256: "bb".into(),
            reported_version: "Lean (version 4.35.0, x)".into(),
            rows: vec![lean_row(node, &sample_build(true), "cc", axioms)],
        }
    }

    #[test]
    fn receipt_round_trips_through_text() -> Result<(), String> {
        let receipt = sample_receipt();
        let text = receipt.to_json().render();
        let value: Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
        assert_eq!(LeanReceipt::from_value(&value)?, receipt);
        assert_eq!(value.get("schema_version").and_then(Value::as_str), Some("omega.pfp.lean-replay.v1"));
        assert!(text.starts_with("{\n  \"schema_version\""));
        assert!(text.contains("\"imports_sha256\": \"cc\""));
        let plain = LeanReceipt { rows: vec![lean_row(&LEAN_NODES[4], &sample_build(false), "cc", Vec::new())], ..receipt };
        assert!(!plain.to_json().render().contains("imports_sha256"));
        Ok(())
    }

    #[test]
    fn receipt_with_inconsistent_hash_flag_is_malformed() -> Result<(), String> {
        let text = sample_receipt().to_json().render().replace("\"sha256_after_build\": \"aa\"", "\"sha256_after_build\": \"cc\"");
        let value: Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
        assert!(LeanReceipt::from_value(&value).is_err());
        let text = sample_receipt().to_json().render().replace("\"imports_sha256\": \"cc\"", "\"imports_sha256\": 5");
        let value: Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
        assert!(LeanReceipt::from_value(&value).is_err());
        Ok(())
    }

    #[test]
    fn receipts_are_written_whole_through_a_temporary_file() -> Result<(), String> {
        let root = scratch_root("atomic")?;
        let file = root.join("out/r.json");
        write_text(&file, "one\n").map_err(|e| e.to_string())?;
        write_text(&file, "two\n").map_err(|e| e.to_string())?;
        assert_eq!(fs::read_to_string(&file).map_err(|e| e.to_string())?, "two\n");
        let left: Vec<_> = fs::read_dir(root.join("out")).map_err(|e| e.to_string())?.collect();
        assert_eq!(left.len(), 1);
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    // ----- scratch trees --------------------------------------------------------------------

    fn scratch_root(tag: &str) -> Result<PathBuf, String> {
        // Unique per call: two tests may use the same tag, and a shared folder is removed by the other.
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let serial = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("lar-test-{tag}-{}-{serial}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("lean4")).map_err(|e| e.to_string())?;
        Ok(dir)
    }

    fn put(root: &Path, relative: &str, text: &str) -> Result<String, String> {
        let path = root.join(relative);
        write_text(&path, text).map_err(|e| e.to_string())?;
        hash_file(&path).map_err(|e| e.to_string())
    }

    /// A tree with the first table row's source (importing the base) and the base source, and the
    /// receipt of the first row, all consistent.
    fn consistent_root(tag: &str) -> Result<(PathBuf, LeanReceipt), String> {
        let root = scratch_root(tag)?;
        let sha = put(&root, "lean4/VarietyFisher.lean", "import ClassicalActionWave\ntheorem t : True := trivial\n")?;
        let base = put(&root, "fm/lean/Math/Analysis/ClassicalActionWave.lean", "theorem b : True := trivial\n")?;
        let mut receipt = sample_receipt();
        for row in receipt.rows.iter_mut() {
            row.sha256 = sha.clone();
            row.sha256_after_build = sha.clone();
            row.imports_sha256 = Some(base.clone());
        }
        write_text(&root.join(LEAN_RECEIPT), &receipt.to_json().render()).map_err(|e| e.to_string())?;
        Ok((root, receipt))
    }

    fn rewrite(root: &Path, receipt: &LeanReceipt) -> Result<(), String> {
        write_text(&root.join(LEAN_RECEIPT), &receipt.to_json().render()).map_err(|e| e.to_string())
    }

    fn only_stale(found: &[ReplayError], needle: &str) -> bool {
        matches!(found, [ReplayError::StaleReceipt { detail, item, .. }] if detail.contains(needle) || item.contains(needle))
    }

    // ----- check mode for Lean --------------------------------------------------------------

    #[test]
    fn check_detects_a_changed_source_and_missing_rows() -> Result<(), String> {
        let (root, _) = consistent_root("stale")?;
        let node = LEAN_NODES[0];
        assert_eq!(check_lean(&root, &[node]), Vec::new());
        put(&root, "lean4/VarietyFisher.lean", "import ClassicalActionWave\ntheorem t : True := by trivial\n")?;
        assert!(only_stale(&check_lean(&root, &[node]), "hashes to"));
        let missing = check_lean(&root, &[node, LEAN_NODES[2]]);
        assert!(missing.iter().any(|e| matches!(e, ReplayError::StaleReceipt { detail, .. } if detail.contains("no row"))));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_names_a_missing_row_without_calling_it_extra() -> Result<(), String> {
        let (root, _) = consistent_root("missingrow")?;
        let found = check_lean(&root, &[LEAN_NODES[0], LEAN_NODES[2]]);
        assert!(found.iter().any(|e| matches!(e, ReplayError::StaleReceipt { detail, .. } if detail.contains("no row for this DAG node"))));
        assert!(found.iter().any(|e| matches!(e, ReplayError::StaleReceipt { item, detail, .. } if item == "rows" && detail.contains("1 rows for 2 table nodes"))));
        assert!(!found.iter().any(|e| e.to_string().contains("not in the table")));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_refuses_extra_and_repeated_rows() -> Result<(), String> {
        let (root, mut receipt) = consistent_root("extrarows")?;
        let node = LEAN_NODES[0];
        let twin = receipt.rows.first().cloned().ok_or("no row")?;
        receipt.rows.push(twin.clone());
        rewrite(&root, &receipt)?;
        let found = check_lean(&root, &[node]);
        assert!(only_stale(&found, "1 table nodes"), "{found:?}");
        let mut other = twin;
        other.dag_node = "NOT-A-NODE".to_string();
        receipt.rows = vec![receipt.rows.remove(0), other];
        rewrite(&root, &receipt)?;
        let found = check_lean(&root, &[node]);
        assert_eq!(found.len(), 2, "{found:?}");
        assert!(found.iter().any(|e| e.to_string().contains("this row is not in the table")));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_refuses_each_failed_flag_of_a_row() -> Result<(), String> {
        let (root, receipt) = consistent_root("flags")?;
        let node = LEAN_NODES[0];
        type Break = fn(&mut LeanRow);
        let breaks: [(&str, Break); 4] = [
            ("exit_code", |r| r.exit_code = 1),
            ("admission_scan_passed", |r| r.admission_scan_passed = false),
            ("axiom_audit_passed", |r| r.axiom_audit_passed = false),
            ("anchors_reported", |r| r.anchors_reported = false),
        ];
        for (name, apply) in breaks {
            let mut broken = receipt.clone();
            broken.rows.iter_mut().for_each(apply);
            rewrite(&root, &broken)?;
            assert!(only_stale(&check_lean(&root, &[node]), "failed check"), "{name}");
        }
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_refuses_anchors_that_differ_from_the_table() -> Result<(), String> {
        let (root, mut receipt) = consistent_root("anchors")?;
        let node = LEAN_NODES[0];
        for row in receipt.rows.iter_mut() {
            row.anchors.pop();
            row.axioms.pop();
        }
        rewrite(&root, &receipt)?;
        assert!(only_stale(&check_lean(&root, &[node]), "anchors differ"));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_refuses_axiom_keys_that_differ_from_the_anchors() -> Result<(), String> {
        let (root, receipt) = consistent_root("axiomkeys")?;
        let node = LEAN_NODES[0];
        let mut extra = receipt.clone();
        extra.rows.iter_mut().for_each(|r| r.axioms.push(("Other.extra".to_string(), strs(&["propext"]))));
        rewrite(&root, &extra)?;
        assert!(matches!(check_lean(&root, &[node]).as_slice(), [ReplayError::ReceiptMalformed { .. }]));
        let mut missing = receipt.clone();
        missing.rows.iter_mut().for_each(|r| {
            r.axioms.pop();
        });
        rewrite(&root, &missing)?;
        assert!(matches!(check_lean(&root, &[node]).as_slice(), [ReplayError::ReceiptMalformed { .. }]));
        let mut renamed = receipt;
        renamed.rows.iter_mut().for_each(|r| {
            if let Some(last) = r.axioms.last_mut() {
                last.0 = "Other.renamed".to_string();
            }
        });
        rewrite(&root, &renamed)?;
        assert!(matches!(check_lean(&root, &[node]).as_slice(), [ReplayError::ReceiptMalformed { .. }]));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_refuses_an_axiom_outside_the_allowed_set() -> Result<(), String> {
        let (root, mut receipt) = consistent_root("axioms")?;
        let node = LEAN_NODES[0];
        for forbidden in ["sorryAx", "MyModule.extra"] {
            for row in receipt.rows.iter_mut() {
                if let Some(last) = row.axioms.last_mut() {
                    last.1 = strs(&["propext", forbidden]);
                }
            }
            rewrite(&root, &receipt)?;
            assert!(only_stale(&check_lean(&root, &[node]), "which is not allowed"), "{forbidden}");
        }
        for row in receipt.rows.iter_mut() {
            row.axioms.iter_mut().for_each(|(_, list)| *list = strs(&["propext", "Classical.choice", "Quot.sound"]));
        }
        rewrite(&root, &receipt)?;
        assert_eq!(check_lean(&root, &[node]), Vec::new());
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_refuses_a_wrong_toolchain_or_reported_version() -> Result<(), String> {
        let (root, receipt) = consistent_root("toolchain")?;
        let node = LEAN_NODES[0];
        for (toolchain, version, needle) in [
            ("leanprover/lean4:v4.36.0", "Lean (version 4.35.0, x)", "toolchain"),
            ("", "Lean (version 4.35.0, x)", "toolchain"),
            ("leanprover/lean4:v4.35.0", "Lean (version 4.34.0, x)", "reported_version"),
            ("leanprover/lean4:v4.35.0", "garbage", "reported_version"),
            ("leanprover/lean4:v4.35.0", "", "reported_version"),
        ] {
            let mut edited = receipt.clone();
            edited.toolchain = toolchain.to_string();
            edited.reported_version = version.to_string();
            rewrite(&root, &edited)?;
            assert!(only_stale(&check_lean(&root, &[node]), needle), "{toolchain:?} {version:?}");
        }
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_binds_the_hash_of_the_imported_base_source() -> Result<(), String> {
        let (root, receipt) = consistent_root("importhash")?;
        let node = LEAN_NODES[0];
        assert_eq!(check_lean(&root, &[node]), Vec::new());
        put(&root, "fm/lean/Math/Analysis/ClassicalActionWave.lean", "theorem b : True := by trivial\n")?;
        assert!(only_stale(&check_lean(&root, &[node]), "ClassicalActionWave.lean hashes to"));
        let mut missing = receipt.clone();
        missing.rows.iter_mut().for_each(|r| r.imports_sha256 = None);
        put(&root, "fm/lean/Math/Analysis/ClassicalActionWave.lean", "theorem b : True := trivial\n")?;
        rewrite(&root, &missing)?;
        assert!(only_stale(&check_lean(&root, &[node]), "ClassicalActionWave.lean hashes to"));
        let mut spurious = receipt;
        spurious.rows.iter_mut().for_each(|r| r.module = "VarietyGraph".to_string());
        put(&root, "fm/lean/Math/Combinatorics/VarietyGraph.lean", "theorem g : True := trivial\n")?;
        let sha = hash_file(&root.join("fm/lean/Math/Combinatorics/VarietyGraph.lean")).map_err(|e| e.to_string())?;
        spurious.rows.iter_mut().for_each(|r| {
            r.source = "fm/lean/Math/Combinatorics/VarietyGraph.lean".to_string();
            r.sha256 = sha.clone();
            r.sha256_after_build = sha.clone();
        });
        rewrite(&root, &spurious)?;
        let graph_node = LeanNode { module: "VarietyGraph", ..LEAN_NODES[0] };
        assert!(only_stale(&check_lean(&root, &[graph_node]), "does not import"));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn a_row_whose_hash_changed_during_the_build_is_stale() -> Result<(), String> {
        let (root, receipt) = consistent_root("rowhash")?;
        let node = LEAN_NODES[0];
        let mut row = receipt.rows.first().cloned().ok_or("no row")?;
        row.sha256_after_build = "other".to_string();
        assert!(!check_row(&root, &node, Some(&row)).is_empty());
        let mut row = receipt.rows.first().cloned().ok_or("no row")?;
        row.sha256 = "other".to_string();
        assert!(!check_row(&root, &node, Some(&row)).is_empty());
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_reports_missing_receipts() -> Result<(), String> {
        let root = scratch_root("missing")?;
        assert_eq!(check_lean(&root, &LEAN_NODES), vec![ReplayError::ReceiptMissing { path: LEAN_RECEIPT.into() }]);
        assert_eq!(check_rust(&root, &RUST_CRATES), vec![ReplayError::ReceiptMissing { path: VERIFICATION.into() }]);
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    // ----- check mode for the Rust half -----------------------------------------------------

    fn good_run() -> TestRun {
        TestRun { command: vec![], ok: true, result_lines: vec![], passed: 1 }
    }

    const GOVERNANCE_DIR: &str = "code/rust/governance";

    /// A `cargo metadata` document for the scratch root `root`: packages are `(name, directory)`,
    /// with no directory for a registry package; edges are `(from, to, kind)` where the kind is
    /// `None` (normal), `Some("dev")` or `Some("build")`. Ids are the names.
    fn metadata_fixture(root: &Path, packages: &[(&str, Option<&str>)], edges: &[(&str, &str, Option<&str>)]) -> Value {
        let listed: Vec<Value> = packages
            .iter()
            .map(|(name, dir)| match dir {
                Some(d) => serde_json::json!({
                    "id": name, "name": name, "source": null,
                    "manifest_path": root.join(d).join("Cargo.toml").to_string_lossy(),
                }),
                None => serde_json::json!({
                    "id": name, "name": name, "source": "registry+https://example.invalid/index",
                    "manifest_path": format!("/registry/{name}/Cargo.toml"),
                }),
            })
            .collect();
        let nodes: Vec<Value> = packages
            .iter()
            .map(|(name, _)| {
                let deps: Vec<Value> = edges
                    .iter()
                    .filter(|(from, _, _)| from == name)
                    .map(|(_, to, kind)| serde_json::json!({"name": to, "pkg": to, "dep_kinds": [{"kind": kind, "target": null}]}))
                    .collect();
                serde_json::json!({"id": name, "deps": deps})
            })
            .collect();
        serde_json::json!({"packages": listed, "resolve": {"nodes": nodes}})
    }

    /// The metadata of the scratch tree: each table crate depends on `governance` (build kind for
    /// two, normal for one) and on a registry package.
    fn tree_metadata(root: &Path) -> Value {
        let mut packages: Vec<(&str, Option<&str>)> = vec![("governance", Some(GOVERNANCE_DIR)), ("serde_json", None)];
        let dirs: Vec<String> = RUST_CRATES.iter().map(|c| format!("code/rust/src/{}", c.dir)).collect();
        packages.extend(RUST_CRATES.iter().zip(&dirs).map(|(c, d)| (c.package, Some(d.as_str()))));
        let mut edges = Vec::new();
        for (i, c) in RUST_CRATES.iter().enumerate() {
            edges.push((c.package, "governance", if i == 1 { None } else { Some("build") }));
            edges.push((c.package, "serde_json", None));
        }
        metadata_fixture(root, &packages, &edges)
    }

    /// Expected files written under `root`, the build setup and a local dependency, a stand-in
    /// `cargo metadata` document, and a success record for every table crate.
    fn rust_tree(tag: &str) -> Result<(PathBuf, Vec<CrateResult>), String> {
        let root = scratch_root(tag)?;
        put(&root, "code/rust/Cargo.toml", "[workspace]\n")?;
        put(&root, "code/rust/Cargo.lock", "version = 4\n")?;
        put(&root, &format!("{GOVERNANCE_DIR}/Cargo.toml"), "[package]\n")?;
        put(&root, &format!("{GOVERNANCE_DIR}/src/lib.rs"), "pub fn g() {}\n")?;
        put(&root, "metadata.json", &tree_metadata(&root).to_string())?;
        let mut results = Vec::new();
        for entry in RUST_CRATES {
            let mut files = Vec::new();
            for path in entry.expected {
                let sha = put(&root, path, &format!("rows of {path}\n"))?;
                files.push(ExpectedFile { path: path.to_string(), sha256: Some(sha) });
            }
            put(&root, &format!("code/rust/src/{}/Cargo.toml", entry.dir), "[package]\n")?;
            let mut lib = String::from("pub fn f() {}\n");
            for (i, path) in entry.included.iter().enumerate() {
                put(&root, path, &format!("included {path}\n"))?;
                lib.push_str(&format!("pub const I{i}: &str = include_str!(\"../../../../{path}\");\n"));
            }
            put(&root, &format!("code/rust/src/{}/lib.rs", entry.dir), &lib)?;
            put(&root, &format!("code/rust/src/{}/tests/t.rs", entry.dir), "#[test]\nfn t() {}\n")?;
            let sources = crate_sources(&root, &entry).map_err(|e| e.to_string())?;
            let included_files = crate_includes(&root, &entry, &sources).map_err(|e| e.to_string())?;
            let local = local_dependencies(&tree_metadata(&root), &root, entry.package).map_err(|e| e.to_string())?;
            let inputs = build_inputs(&root, &local).map_err(|e| e.to_string())?;
            results.push(CrateResult {
                package: entry.package.into(),
                default_run: good_run(),
                ignored_run: good_run(),
                expected: files,
                sources,
                included_files,
                local_dependencies: local,
                build_inputs: inputs,
            });
        }
        Ok((root, results))
    }

    const RUSTC_REPORT: &str = "rustc 1.0.0 (abc 2026-01-01)\nbinary: rustc\ncommit-hash: abc\nhost: x86_64-unknown-linux-gnu\nrelease: 1.0.0\nLLVM version: 20.1.0";
    const CARGO_REPORT: &str = "cargo 1.0.0 (abc 2026-01-01)\nrelease: 1.0.0\ncommit-hash: abc\nhost: x86_64-unknown-linux-gnu\nos: Linux";

    fn write_record(root: &Path, results: &[CrateResult], errors: &[ReplayError]) -> Result<(), String> {
        let record = verification_json("t", RUSTC_REPORT, CARGO_REPORT, results, errors);
        write_text(&root.join(VERIFICATION), &record.render()).map_err(|e| e.to_string())
    }

    #[test]
    fn crate_sources_are_listed_sorted_and_at_any_depth() -> Result<(), String> {
        let (root, _) = rust_tree("sourcelist")?;
        let entry = RUST_CRATES[0];
        let base = format!("code/rust/src/{}", entry.dir);
        put(&root, &format!("{base}/build.rs"), "fn main() {}\n")?;
        put(&root, &format!("{base}/examples/deep/e.rs"), "fn main() {}\n")?;
        put(&root, &format!("{base}/notes.md"), "not a source\n")?;
        put(&root, &format!("{base}/lib.contract.score.yaml"), "{}\n")?;
        put(&root, &format!("{base}/target/skipped.rs"), "x\n")?;
        let paths: Vec<String> = crate_sources(&root, &entry).map_err(|e| e.to_string())?.into_iter().map(|f| f.path).collect();
        let expected: Vec<String> = ["Cargo.toml", "build.rs", "examples/deep/e.rs", "lib.rs", "tests/t.rs"]
            .iter()
            .map(|n| format!("{base}/{n}"))
            .collect();
        assert_eq!(paths, expected);
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_recomputes_the_source_hashes_and_refuses_any_difference() -> Result<(), String> {
        let (root, results) = rust_tree("sourcehash")?;
        write_record(&root, &results, &[])?;
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        let base = format!("code/rust/src/{}", RUST_CRATES[2].dir);
        // A changed source, a changed test file, a changed manifest.
        for file in ["lib.rs", "tests/t.rs", "Cargo.toml"] {
            let path = root.join(format!("{base}/{file}"));
            let original = fs::read_to_string(&path).map_err(|e| e.to_string())?;
            fs::write(&path, format!("{original}// edit\n")).map_err(|e| e.to_string())?;
            assert!(only_stale(&check_rust(&root, &RUST_CRATES), "source hashes to"), "{file}");
            fs::write(&path, original).map_err(|e| e.to_string())?;
        }
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        // A new source file that the record does not list, and a recorded file that is gone.
        put(&root, &format!("{base}/extra.rs"), "pub fn g() {}\n")?;
        assert!(only_stale(&check_rust(&root, &RUST_CRATES), "not in the record"));
        fs::remove_file(root.join(format!("{base}/extra.rs"))).map_err(|e| e.to_string())?;
        fs::remove_file(root.join(format!("{base}/tests/t.rs"))).map_err(|e| e.to_string())?;
        assert!(only_stale(&check_rust(&root, &RUST_CRATES), "recorded source file is gone"));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_refuses_a_record_without_source_hashes_or_with_an_unsorted_list() -> Result<(), String> {
        let (root, results) = rust_tree("nosources")?;
        let mut bare = results.clone();
        bare.iter_mut().for_each(|r| r.sources.clear());
        write_record(&root, &bare, &[])?;
        let found = check_rust(&root, &RUST_CRATES);
        let missing = found.iter().filter(|e| matches!(e, ReplayError::StaleReceipt { detail, .. } if detail.contains("no source hashes"))).count();
        assert_eq!(missing, RUST_CRATES.len(), "{found:?}");
        // The record is also not a success (a crate without sources is not passed).
        assert!(found.iter().any(|e| matches!(e, ReplayError::StaleReceipt { item, .. } if item == "passed")));
        let mut repeated = results.clone();
        repeated.iter_mut().for_each(|r| {
            let first = r.sources[0].clone();
            r.sources.insert(1, first);
        });
        write_record(&root, &repeated, &[])?;
        assert!(check_rust(&root, &RUST_CRATES).iter().any(|e| matches!(e, ReplayError::StaleReceipt { detail, .. } if detail.contains("repeats a path"))));
        let mut unsorted = results;
        unsorted.iter_mut().for_each(|r| r.sources.reverse());
        write_record(&root, &unsorted, &[])?;
        assert!(check_rust(&root, &RUST_CRATES).iter().any(|e| matches!(e, ReplayError::StaleReceipt { detail, .. } if detail.contains("not sorted"))));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_detects_a_changed_or_missing_expected_file() -> Result<(), String> {
        let (root, results) = rust_tree("expected")?;
        write_record(&root, &results, &[])?;
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        let entry = RUST_CRATES[1];
        let path = root.join(entry.expected[1]);
        fs::write(&path, "rows changed\n").map_err(|e| e.to_string())?;
        assert!(only_stale(&check_rust(&root, &RUST_CRATES), "file hashes to"));
        fs::remove_file(&path).map_err(|e| e.to_string())?;
        assert!(matches!(check_rust(&root, &RUST_CRATES).as_slice(), [ReplayError::ExpectedMissing { .. }]));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_refuses_a_record_without_a_recorded_hash() -> Result<(), String> {
        let (root, mut results) = rust_tree("nohash")?;
        if let Some(file) = results.get_mut(1).and_then(|c| c.expected.get_mut(0)) {
            file.sha256 = None;
        }
        write_record(&root, &results, &[])?;
        let found = check_rust(&root, &RUST_CRATES);
        assert!(found.iter().any(|e| e.to_string().contains("file hashes to")), "{found:?}");
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_requires_a_success_record_that_agrees_with_every_crate() -> Result<(), String> {
        let (root, results) = rust_tree("agree")?;
        write_record(&root, &results, &[])?;
        let text = fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?;
        let edit = |from: &str, to: &str, count: usize| -> Result<(), String> {
            let edited = text.replacen(from, to, count);
            assert_ne!(edited, text, "{from}");
            write_text(&root.join(VERIFICATION), &edited).map_err(|e| e.to_string())
        };
        edit("\"passed\": true", "\"passed\": false", 1)?;
        assert!(only_stale(&check_rust(&root, &RUST_CRATES), "not a success"));
        edit("\"ok\": true", "\"ok\": false", 1)?;
        assert!(only_stale(&check_rust(&root, &RUST_CRATES), "default_run is not recorded as ok"));
        let second = text.find("\"ignored_run\"").ok_or("no ignored run")?;
        let (head, tail) = text.split_at(second);
        write_text(&root.join(VERIFICATION), &format!("{head}{}", tail.replacen("\"ok\": true", "\"ok\": false", 1)))
            .map_err(|e| e.to_string())?;
        assert!(only_stale(&check_rust(&root, &RUST_CRATES), "ignored_run is not recorded as ok"));
        write_text(&root.join(VERIFICATION), &text.replace("\"passed\": 1,", "\"passed\": 0,")).map_err(|e| e.to_string())?;
        assert_eq!(check_rust(&root, &RUST_CRATES).len(), 3);
        assert!(check_rust(&root, &RUST_CRATES).iter().all(|e| e.to_string().contains("no passed test case")));
        write_text(&root.join(VERIFICATION), &text.replace("\"package\": \"tfqm_variety_graph\"", "\"package\": \"other\"")).map_err(|e| e.to_string())?;
        assert!(only_stale(&check_rust(&root, &RUST_CRATES), "no record for this crate"));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_refuses_a_record_that_is_not_the_expected_schema() -> Result<(), String> {
        let (root, results) = rust_tree("schema")?;
        write_record(&root, &results, &[])?;
        let text = fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?;
        write_text(&root.join(VERIFICATION), &text.replace(VERIFICATION_SCHEMA, "other")).map_err(|e| e.to_string())?;
        assert!(only_stale(&check_rust(&root, &RUST_CRATES), "not the expected schema"));
        write_text(&root.join(VERIFICATION), "{").map_err(|e| e.to_string())?;
        assert!(matches!(check_rust(&root, &RUST_CRATES).as_slice(), [ReplayError::ReceiptMalformed { .. }]));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    // ----- build inputs, local dependencies, toolchain ---------------------------------------

    /// Every stale item of `found`, or `None` when something else (not a stale row) is in it.
    fn stale_items(found: &[ReplayError]) -> Option<Vec<String>> {
        found
            .iter()
            .map(|e| match e {
                ReplayError::StaleReceipt { item, .. } => Some(item.clone()),
                _ => None,
            })
            .collect()
    }

    /// Whether `found` holds a stale row for each table crate, all about `item` and all containing `needle`.
    fn stale_for_every_crate(found: &[ReplayError], item: &str, needle: &str) -> bool {
        found.len() == RUST_CRATES.len()
            && found.iter().all(|e| matches!(e, ReplayError::StaleReceipt { item: i, detail, .. } if i == item && detail.contains(needle)))
    }

    /// Whether some stale row of `found` has `needle` in its detail.
    fn any_stale(found: &[ReplayError], needle: &str) -> bool {
        found.iter().any(|e| matches!(e, ReplayError::StaleReceipt { detail, .. } if detail.contains(needle)))
    }

    /// Rewrite the record of the scratch tree through `edit`, which gets the crate rows.
    fn edit_record(root: &Path, edit: impl Fn(usize, &mut serde_json::Map<String, Value>)) -> Result<(), String> {
        let text = fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?;
        let mut record: Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
        let rows = record.get_mut("crates").and_then(Value::as_array_mut).ok_or("no crates")?;
        for (i, row) in rows.iter_mut().enumerate() {
            edit(i, row.as_object_mut().ok_or("row is not an object")?);
        }
        write_text(&root.join(VERIFICATION), &record.to_string()).map_err(|e| e.to_string())
    }

    #[test]
    fn a_changed_lockfile_or_workspace_manifest_makes_the_record_stale() -> Result<(), String> {
        let (root, results) = rust_tree("lockfile")?;
        write_record(&root, &results, &[])?;
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        for file in REQUIRED_BUILD_FILES {
            let path = root.join(file);
            let original = fs::read_to_string(&path).map_err(|e| e.to_string())?;
            fs::write(&path, format!("{original}#")).map_err(|e| e.to_string())?;
            let found = check_rust(&root, &RUST_CRATES);
            assert!(stale_for_every_crate(&found, file, "build input hashes to"), "{file}: {found:?}");
            fs::write(&path, original).map_err(|e| e.to_string())?;
        }
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        // The crate directories are untouched throughout: only the build inputs notice.
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn optional_build_files_are_bound_when_they_appear() -> Result<(), String> {
        let (root, results) = rust_tree("optional")?;
        write_record(&root, &results, &[])?;
        for file in ["code/rust/.cargo/config.toml", "code/rust/rust-toolchain.toml", "code/rust/rust-toolchain"] {
            put(&root, file, "x\n")?;
            let found = check_rust(&root, &RUST_CRATES);
            assert!(stale_for_every_crate(&found, file, "build input file is not in the record"), "{file}: {found:?}");
            fs::remove_file(root.join(file)).map_err(|e| e.to_string())?;
        }
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn a_change_in_a_local_dependency_directory_makes_the_record_stale() -> Result<(), String> {
        let (root, results) = rust_tree("localdep")?;
        write_record(&root, &results, &[])?;
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        let lib = format!("{GOVERNANCE_DIR}/src/lib.rs");
        // Edited.
        let original = fs::read_to_string(root.join(&lib)).map_err(|e| e.to_string())?;
        fs::write(root.join(&lib), format!("{original}// edit\n")).map_err(|e| e.to_string())?;
        assert!(stale_for_every_crate(&check_rust(&root, &RUST_CRATES), &lib, "build input hashes to"));
        fs::write(root.join(&lib), original).map_err(|e| e.to_string())?;
        // A file added, at the top, in a sub folder, and a build script; a document or a file under
        // `target` is not a source.
        for added in ["extra.rs", "src/deep/more.rs", "build.rs"] {
            let path = format!("{GOVERNANCE_DIR}/{added}");
            put(&root, &path, "pub fn x() {}\n")?;
            assert!(stale_for_every_crate(&check_rust(&root, &RUST_CRATES), &path, "not in the record"), "{added}");
            fs::remove_file(root.join(&path)).map_err(|e| e.to_string())?;
        }
        put(&root, &format!("{GOVERNANCE_DIR}/notes.md"), "not a source\n")?;
        put(&root, &format!("{GOVERNANCE_DIR}/target/t.rs"), "x\n")?;
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        // A file gone, and the manifest of the dependency changed.
        let manifest = format!("{GOVERNANCE_DIR}/Cargo.toml");
        fs::write(root.join(&manifest), "[package]\nname = \"other\"\n").map_err(|e| e.to_string())?;
        assert!(stale_for_every_crate(&check_rust(&root, &RUST_CRATES), &manifest, "build input hashes to"));
        put(&root, &manifest, "[package]\n")?;
        fs::remove_file(root.join(&lib)).map_err(|e| e.to_string())?;
        assert!(stale_for_every_crate(&check_rust(&root, &RUST_CRATES), &lib, "recorded build input file is gone"));
        // The whole directory gone.
        fs::remove_dir_all(root.join(GOVERNANCE_DIR)).map_err(|e| e.to_string())?;
        let found = check_rust(&root, &RUST_CRATES);
        assert!(stale_for_every_crate(&found, GOVERNANCE_DIR, "directory is gone"), "{found:?}");
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn a_record_whose_build_inputs_lack_the_lockfile_or_the_manifest_is_refused() -> Result<(), String> {
        let (root, results) = rust_tree("nolock")?;
        for required in REQUIRED_BUILD_FILES {
            let mut thin = results.clone();
            thin.iter_mut().for_each(|r| r.build_inputs.retain(|f| f.path != required));
            write_record(&root, &thin, &[])?;
            let found = check_rust(&root, &RUST_CRATES);
            assert!(found.iter().any(|e| matches!(e, ReplayError::StaleReceipt { item, detail, .. } if item == required && detail.contains("required build input"))), "{required}: {found:?}");
            assert_eq!(found.len(), 2 * RUST_CRATES.len(), "{found:?}");
        }
        let mut bare = results.clone();
        bare.iter_mut().for_each(|r| r.build_inputs.clear());
        write_record(&root, &bare, &[])?;
        let found = check_rust(&root, &RUST_CRATES);
        assert_eq!(found.iter().filter(|e| e.to_string().contains("no build inputs are recorded")).count(), RUST_CRATES.len(), "{found:?}");
        // The row has no `build_inputs` key at all.
        write_record(&root, &results, &[])?;
        edit_record(&root, |_, row| {
            row.remove("build_inputs");
        })?;
        assert!(any_stale(&check_rust(&root, &RUST_CRATES), "no build inputs are recorded"));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn a_malformed_local_dependency_list_is_refused() -> Result<(), String> {
        let (root, results) = rust_tree("deplist")?;
        write_record(&root, &results, &[])?;
        edit_record(&root, |_, row| {
            row.remove("local_dependencies");
        })?;
        assert!(any_stale(&check_rust(&root, &RUST_CRATES), "no list of local dependencies"));
        for (list, needle) in [
            (vec!["code/rust/governance", "code/rust/governance"], "not sorted or repeats"),
            (vec!["code/rust/src/zeta", "code/rust/governance"], "not sorted or repeats"),
            (vec!["../outside"], "not a repository-relative directory"),
            (vec!["/etc"], "not a repository-relative directory"),
            (vec![""], "not a repository-relative directory"),
            (vec!["code/rust/governance"], "not a repository-relative directory"),
        ] {
            write_record(&root, &results, &[])?;
            edit_record(&root, |_, row| {
                row.insert("local_dependencies".to_string(), serde_json::json!(list));
            })?;
            assert!(any_stale(&check_rust(&root, &RUST_CRATES), needle), "{list:?}");
        }
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn a_record_with_empty_or_foreign_expected_outputs_is_refused() -> Result<(), String> {
        let (root, results) = rust_tree("expectedlist")?;
        let mut empty = results.clone();
        empty.iter_mut().for_each(|r| r.expected.clear());
        write_record(&root, &empty, &[])?;
        let found = check_rust(&root, &RUST_CRATES);
        assert_eq!(found.iter().filter(|e| e.to_string().contains("no expected output files are recorded")).count(), RUST_CRATES.len(), "{found:?}");
        // An extra file that the crate does not declare, and a declared file listed twice.
        let mut extra = results.clone();
        extra.iter_mut().for_each(|r| r.expected.push(ExpectedFile { path: "evidence/other.txt".into(), sha256: Some("h".into()) }));
        write_record(&root, &extra, &[])?;
        assert!(any_stale(&check_rust(&root, &RUST_CRATES), "is not declared once for this crate"));
        let mut twice = results.clone();
        twice.iter_mut().for_each(|r| {
            let first = r.expected[0].clone();
            r.expected.push(first);
        });
        write_record(&root, &twice, &[])?;
        assert!(any_stale(&check_rust(&root, &RUST_CRATES), "is not declared once for this crate"));
        write_record(&root, &results, &[])?;
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn a_row_without_default_run_or_ignored_run_is_refused() -> Result<(), String> {
        let (root, results) = rust_tree("missingrun")?;
        for key in ["default_run", "ignored_run"] {
            write_record(&root, &results, &[])?;
            edit_record(&root, |_, row| {
                row.remove(key);
            })?;
            let found = check_rust(&root, &RUST_CRATES);
            assert!(any_stale(&found, &format!("{key} is not recorded as ok")), "{key}: {found:?}");
        }
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn the_record_must_carry_the_full_toolchain_reports() -> Result<(), String> {
        let (root, results) = rust_tree("toolchain")?;
        write_record(&root, &results, &[])?;
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        let text = fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?;
        assert!(text.contains("commit-hash: abc") && text.contains("LLVM version: 20.1.0"), "{text}");
        for (tool, short) in [("rustc", "rustc 1.0.0"), ("cargo", "cargo 1.0.0 (abc 2026-01-01)")] {
            let mut record: Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
            record["toolchain"][tool] = Value::String(short.to_string());
            write_text(&root.join(VERIFICATION), &record.to_string()).map_err(|e| e.to_string())?;
            assert!(only_stale(&check_rust(&root, &RUST_CRATES), &format!("{tool} is not recorded as a full")), "{tool}");
            // The version line alone, or a report without the commit hash or the host, is not enough.
            for partial in [format!("{tool} 1.0.0\nhost: h"), format!("{tool} 1.0.0\ncommit-hash: abc")] {
                record["toolchain"][tool] = Value::String(partial);
                write_text(&root.join(VERIFICATION), &record.to_string()).map_err(|e| e.to_string())?;
                assert!(only_stale(&check_rust(&root, &RUST_CRATES), &format!("{tool} is not recorded as a full")), "{tool}");
            }
            record["toolchain"] = Value::Null;
            write_text(&root.join(VERIFICATION), &record.to_string()).map_err(|e| e.to_string())?;
            assert_eq!(stale_items(&check_rust(&root, &RUST_CRATES)).map(|v| v.len()), Some(2));
        }
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn the_local_closure_follows_every_dependency_kind_and_leaves_out_registry_packages() -> Result<(), String> {
        let root = Path::new("/repo");
        // app -> normal, dev and build dependencies; a diamond (norm and dev both reach shared);
        // a registry package that has a local-looking name; an unrelated local package.
        let packages = [
            ("app", Some("code/rust/src/app")),
            ("norm", Some("code/rust/src/norm")),
            ("dev", Some("vendor/dev")),
            ("build", Some("code/rust/src/build")),
            ("shared", Some("code/rust/src/shared")),
            ("deep", Some("code/rust/src/deep")),
            ("reg", None),
            ("other", Some("code/rust/src/other")),
        ];
        let edges = [
            ("app", "norm", None),
            ("app", "dev", Some("dev")),
            ("app", "build", Some("build")),
            ("app", "reg", None),
            ("norm", "shared", None),
            ("dev", "shared", None),
            ("shared", "deep", Some("build")),
            ("other", "app", None),
        ];
        let meta = metadata_fixture(root, &packages, &edges);
        let found = local_dependencies(&meta, root, "app").map_err(|e| e.to_string())?;
        assert_eq!(found, vec!["code/rust/src/build", "code/rust/src/deep", "code/rust/src/norm", "code/rust/src/shared", "vendor/dev"]);
        // A package that depends on nothing local has an empty list; the package itself is never listed.
        assert_eq!(local_dependencies(&meta, root, "deep").map_err(|e| e.to_string())?, Vec::<String>::new());
        assert_eq!(local_dependencies(&meta, root, "norm").map_err(|e| e.to_string())?, vec!["code/rust/src/deep", "code/rust/src/shared"]);
        // A registry package is not a start; an unknown name is refused.
        assert!(matches!(local_dependencies(&meta, root, "reg"), Err(ReplayError::Metadata { .. })));
        assert!(matches!(local_dependencies(&meta, root, "absent"), Err(ReplayError::Metadata { .. })));
        // A document that is not metadata is refused.
        assert!(matches!(local_dependencies(&serde_json::json!({}), root, "app"), Err(ReplayError::Metadata { .. })));
        // A dependency outside the root is refused.
        let outside = metadata_fixture(Path::new("/elsewhere"), &packages, &edges);
        assert!(matches!(local_dependencies(&outside, root, "app"), Err(ReplayError::Metadata { .. })));
        Ok(())
    }

    #[test]
    fn local_metadata_paths_match_a_canonical_root_and_reject_external_directories() -> Result<(), String> {
        let root = scratch_root("canonical_metadata")?;
        let external = scratch_root("external_metadata")?;
        let dep = "code/rust/src/dependency";
        fs::create_dir_all(root.join(dep)).map_err(|e| e.to_string())?;
        fs::create_dir_all(external.join(dep)).map_err(|e| e.to_string())?;
        let canonical = fs::canonicalize(&root).map_err(|e| e.to_string())?;
        let packages = [("app", Some("code/rust/src/app")), ("dependency", Some(dep))];
        let edges = [("app", "dependency", None)];
        // On Windows these are ordinary metadata paths against a verbatim canonical root.
        let meta = metadata_fixture(&root, &packages, &edges);
        assert_eq!(local_dependencies(&meta, &canonical, "app").map_err(|e| e.to_string())?, vec![dep]);
        // Existing alternate spelling must normalize to the same bound directory.
        let alternate = [("app", Some("code/rust/src/app")),
                         ("dependency", Some("code/rust/../rust/src/dependency"))];
        let meta = metadata_fixture(&root, &alternate, &edges);
        assert_eq!(local_dependencies(&meta, &canonical, "app").map_err(|e| e.to_string())?, vec![dep]);
        let outside = metadata_fixture(&external, &packages, &edges);
        assert!(matches!(local_dependencies(&outside, &canonical, "app"), Err(ReplayError::Metadata { .. })));
        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_dir_all(&external);
        Ok(())
    }

    // ----- misc -----------------------------------------------------------------------------

    #[test]
    fn withdraw_removes_a_receipt_and_tolerates_absence() -> Result<(), String> {
        let root = scratch_root("withdraw")?;
        let file = root.join("r.json");
        fs::write(&file, "{}").map_err(|e| e.to_string())?;
        assert_eq!(withdraw(&file), Ok(()));
        assert!(!file.exists());
        assert_eq!(withdraw(&file), Ok(()));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn a_missing_crate_is_a_typed_error() -> Result<(), String> {
        let root = scratch_root("crate")?;
        assert!(matches!(crate_manifest_present(&root, &RUST_CRATES[0]), Err(ReplayError::CrateMissing { .. })));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn test_result_lines_are_counted() {
        assert_eq!(passed_count("test result: ok. 12 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out"), Some(12));
        assert_eq!(passed_count("test result: ok. 0 passed; 0 failed"), Some(0));
        assert_eq!(passed_count("running 3 tests"), None);
    }

    #[test]
    fn a_crate_with_no_passed_case_or_a_missing_file_is_not_a_success() {
        let run = |passed| TestRun { command: vec![], ok: true, result_lines: vec![], passed };
        let file = |sha: Option<&str>| ExpectedFile { path: "p".into(), sha256: sha.map(str::to_string) };
        let source = SourceFile { path: "s.rs".into(), sha256: "h".into() };
        let make = |a, b, f| CrateResult {
            package: "c".into(),
            default_run: run(a),
            ignored_run: run(b),
            expected: vec![f],
            sources: vec![source.clone()],
            included_files: Vec::new(),
            local_dependencies: vec!["d".into()],
            build_inputs: vec![source.clone()],
        };
        let bare = CrateResult { sources: Vec::new(), ..make(2, 0, file(Some("h"))) };
        assert!(!bare.passed());
        let unbound = CrateResult { build_inputs: Vec::new(), ..make(2, 0, file(Some("h"))) };
        assert!(!unbound.passed());
        assert!(make(2, 0, file(Some("h"))).passed());
        assert!(!make(0, 3, file(Some("h"))).passed());
        assert!(make(1, 0, file(Some("h"))).passed());
        assert!(!make(0, 0, file(Some("h"))).passed());
        assert!(!make(2, 0, file(None)).passed());
        let text = verification_json("t", "r", "c", &[make(1, 0, file(Some("h")))], &[ReplayError::NoTestsRan { package: "x".into() }]).render();
        assert!(text.contains("\"passed\": false"));
    }

    #[test]
    fn timestamps_are_utc_civil_times() {
        assert_eq!(utc_timestamp(UNIX_EPOCH), "1970-01-01T00:00:00+00:00");
        assert_eq!(utc_timestamp(UNIX_EPOCH + Duration::from_secs(1_700_000_000)), "2023-11-14T22:13:20+00:00");
        assert_eq!(utc_timestamp(UNIX_EPOCH + Duration::from_secs(1_709_164_800)), "2024-02-29T00:00:00+00:00");
        assert_eq!(utc_timestamp(UNIX_EPOCH + Duration::from_secs(1_703_462_400)), "2023-12-25T00:00:00+00:00");
        assert_eq!(utc_timestamp(UNIX_EPOCH + Duration::from_secs(1_706_745_599)), "2024-01-31T23:59:59+00:00");
    }

    #[test]
    fn options_parse_and_refuse() -> Result<(), ReplayError> {
        let args = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let parsed = parse_options(args(&["--lean", "/x/lean", "--only", "lean", "--check", "--modules", "VarietyGraph", "--lean-timeout", "5"]))?;
        assert_eq!((parsed.half, parsed.check, parsed.lean_timeout), (Half::Lean, true, Duration::from_secs(5)));
        assert_eq!(parsed.modules, Some(vec!["VarietyGraph".to_string()]));
        for bad in [&["--only", "both"][..], &["--modules", "nope"], &["--lean-timeout", "0"], &["--wat", "1"], &["--lean"]] {
            assert!(matches!(parse_options(args(bad)), Err(ReplayError::Usage { .. })), "{bad:?}");
        }
        Ok(())
    }

    #[test]
    fn tables_are_consistent() {
        for node in LEAN_NODES {
            assert!(!node.anchors.is_empty());
            assert!(node.anchors.iter().all(|a| !a.is_empty() && a.contains('.')));
            let mut anchors: Vec<&str> = node.anchors.to_vec();
            anchors.sort();
            anchors.dedup();
            assert_eq!(anchors.len(), node.anchors.len(), "{}", node.dag_node);
        }
        let mut names: Vec<&str> = LEAN_NODES.iter().map(|n| n.dag_node).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), LEAN_NODES.len());
        assert!(names.contains(&"VAR-GRAPH-NO-CONNECTED-LEIBNIZIAN-2-TO-4-LEAN"));
        assert!(!names.contains(&"VAR-GRAPH-NO-LEIBNIZIAN-UP-TO-4-LEAN"));
        let graph: Vec<&str> = LEAN_NODES.iter().filter(|n| n.module == "VarietyGraph").flat_map(|n| n.anchors.iter().copied()).collect();
        for anchor in ["indiff_zero", "k_ge_one", "r_ge_one", "checkAll_sound", "gk2_connected", "gk2_leibnizian", "gk2_K02", "gk2_K13", "gk2_R0", "path3_K01"] {
            assert!(graph.contains(&format!("VarietyGraph.{anchor}").as_str()), "{anchor}");
        }
    }

    #[test]
    fn closing_messages_say_what_ran() {
        let fail = |lean: bool, rust: bool| Failure {
            errors: vec![ReplayError::Usage { detail: "x".into() }],
            lean_failed: lean,
            rust_failed: rust,
            ..Failure::default()
        };
        let check = Options { check: true, ..Options::default() };
        assert!(closing_message(&check, &fail(true, false)).contains("check mode runs nothing"));
        let partial = Options { modules: Some(vec!["VarietyGraph".into()]), half: Half::Lean, ..Options::default() };
        assert!(closing_message(&partial, &fail(true, false)).contains("Lean half refused; the Lean receipt was not touched (restricted run)"));
        assert!(closing_message(&partial, &fail(false, false)).contains("Lean half passed; the Lean receipt was not touched (restricted run)"));
        let both = Options::default();
        // Lean receipt: withdrawn only when it existed before and is gone now.
        let lean = |before: bool, after: bool| Failure { lean_receipt_before: before, lean_receipt_after: after, ..fail(true, false) };
        let text = closing_message(&both, &lean(true, false));
        assert!(text.contains("the Lean half refused; the Lean receipt was withdrawn"), "{text}");
        let text = closing_message(&both, &lean(false, false));
        assert!(text.contains("no Lean receipt exists") && !text.contains("withdrawn"), "{text}");
        for before in [true, false] {
            let text = closing_message(&both, &lean(before, true));
            assert!(text.contains("could not be removed and an older receipt may remain") && !text.contains("was withdrawn"), "{text}");
        }
        // Rust record: say which happened.
        let rust = |before: bool, after: Option<bool>| Failure { rust_record_before: before, rust_record_after: after, ..fail(false, true) };
        let text = closing_message(&both, &rust(true, Some(false)));
        assert!(text.contains("written with passed false") && !text.contains("withdrawn"), "{text}");
        let text = closing_message(&both, &rust(true, None));
        assert!(text.contains("record was withdrawn") && !text.contains("passed false"), "{text}");
        let text = closing_message(&both, &rust(false, None));
        assert!(text.contains("no Rust verification record exists"), "{text}");
        let text = closing_message(&both, &rust(true, Some(true)));
        assert!(text.contains("older record with passed true may remain"), "{text}");
        // Passed halves.
        let text = closing_message(&both, &fail(false, true));
        assert!(text.contains("the Lean half passed; the Lean receipt was written"), "{text}");
        let text = closing_message(&both, &fail(true, false));
        assert!(text.contains("the Rust half passed; the Rust verification record was written"), "{text}");
        let lean_only = Options { half: Half::Lean, ..Options::default() };
        assert!(!closing_message(&lean_only, &fail(true, false)).contains("Rust"));
        let rust_only = Options { half: Half::Rust, ..Options::default() };
        assert!(!closing_message(&rust_only, &fail(false, true)).contains("Lean"));
        let early = Failure { errors: vec![ReplayError::RootNotFound { start: "/x".into() }], ..Failure::default() };
        assert!(closing_message(&check, &early).contains("nothing was run"));
        assert!(closing_message(&Options::default(), &early).contains("nothing was run"));
    }

    #[cfg(unix)]
    #[test]
    fn a_rust_refusal_is_reported_from_the_record_on_disk() -> Result<(), String> {
        // The fake tree has no crate directories, so every crate is refused (CrateMissing) and the
        // record is rewritten with passed false; the real rustc and cargo only report versions.
        let (root, lean) = fake_root("rustrecord", "4.35.0")?;
        let options = Options { half: Half::Rust, ..fake_options(lean, &root) };
        let record = root.join(VERIFICATION);
        write_text(&record, "{\"passed\": true}\n").map_err(|e| e.to_string())?;
        let failure = run(&options).err().ok_or("expected a refusal")?;
        assert!(failure.rust_failed && !failure.lean_failed, "{failure:?}");
        assert!(failure.rust_record_before && failure.rust_record_after == Some(false), "{failure:?}");
        assert!(closing_message(&options, &failure).contains("written with passed false"));
        fs::remove_file(&record).map_err(|e| e.to_string())?;
        let failure = run(&options).err().ok_or("expected a refusal")?;
        assert!(!failure.rust_record_before && failure.rust_record_after == Some(false), "{failure:?}");
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn the_record_state_is_absent_or_its_passed_field() -> Result<(), String> {
        let root = scratch_root("recordstate")?;
        assert_eq!(record_state(&root), None);
        let record = root.join(VERIFICATION);
        write_text(&record, "{\"passed\": true}\n").map_err(|e| e.to_string())?;
        assert_eq!(record_state(&root), Some(true));
        write_text(&record, "{\"passed\": false}\n").map_err(|e| e.to_string())?;
        assert_eq!(record_state(&root), Some(false));
        write_text(&record, "not json\n").map_err(|e| e.to_string())?;
        assert_eq!(record_state(&root), Some(false));
        write_text(&record, "{}\n").map_err(|e| e.to_string())?;
        assert_eq!(record_state(&root), Some(false));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn run_reads_the_files_after_a_refusal_and_a_failed_receipt_write_leaves_nothing_in_place() -> Result<(), String> {
        let (root, lean) = fake_root("receiptstate", "4.35.0")?;
        let options = Options { half: Half::Lean, ..fake_options(lean, &root) };
        run(&options).map_err(|f| format!("{f:?}"))?;
        fs::write(root.join("fm/lean/Math/Combinatorics/VarietyGraph.lean"), "theorem t : True := by sorry\n").map_err(|e| e.to_string())?;
        let failure = run(&options).err().ok_or("expected a refusal")?;
        assert!(failure.lean_receipt_before && !failure.lean_receipt_after, "{failure:?}");
        assert!(closing_message(&options, &failure).contains("Lean receipt was withdrawn"));
        let failure = run(&options).err().ok_or("expected a refusal")?;
        assert!(!failure.lean_receipt_before && !failure.lean_receipt_after);
        assert!(closing_message(&options, &failure).contains("no Lean receipt exists"));
        // A receipt path that cannot be replaced or removed (a non-empty directory): the write fails
        // and so does the removal, which the files show and the message states.
        fs::write(root.join("fm/lean/Math/Combinatorics/VarietyGraph.lean"), "theorem t : True := trivial\n").map_err(|e| e.to_string())?;
        let receipt = root.join(LEAN_RECEIPT);
        fs::create_dir_all(receipt.join("keep")).map_err(|e| e.to_string())?;
        let failure = run(&options).err().ok_or("expected a refusal")?;
        assert!(failure.errors.len() >= 2 && failure.lean_receipt_after, "{failure:?}");
        assert!(closing_message(&options, &failure).contains("older receipt may remain"));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn a_relative_root_and_program_become_absolute() -> Result<(), String> {
        let root = scratch_root("relroot")?;
        let relative = root.join(".");
        let options = Options { root: Some(relative), ..Options::default() };
        let found = locate_root(&options).map_err(|e| e.to_string())?;
        assert!(found.is_absolute());
        assert_eq!(Some(found), fs::canonicalize(&root).ok());
        let missing = Options { root: Some(root.join("absent")), ..Options::default() };
        assert!(matches!(locate_root(&missing), Err(ReplayError::Io { .. })));
        assert!(absolute_program(Path::new("./some-lean")).is_absolute());
        assert!(absolute_program(Path::new("sh")).is_absolute());
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    // ----- child processes ------------------------------------------------------------------

    #[cfg(unix)]
    fn alive(pid: &str) -> bool {
        match fs::read_to_string(format!("/proc/{pid}/stat")) {
            Ok(stat) => stat.rsplit(')').next().map(str::trim_start).is_some_and(|rest| !rest.starts_with('Z')),
            Err(_) => false,
        }
    }

    #[cfg(unix)]
    fn gone_within(pid: &str, limit: Duration) -> bool {
        let start = Instant::now();
        while start.elapsed() < limit {
            if !alive(pid) {
                return true;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        !alive(pid)
    }

    #[cfg(unix)]
    #[test]
    fn child_processes_are_captured_and_killed_at_the_deadline() -> Result<(), ReplayError> {
        let mut echo = Command::new("echo");
        echo.arg("hello");
        let out = run_captured(&mut echo, "echo", Duration::from_secs(10))?;
        assert_eq!((out.code, out.stdout.trim()), (Some(0), "hello"));
        let mut sleeper = Command::new("sleep");
        sleeper.arg("30");
        assert_eq!(
            run_captured(&mut sleeper, "sleep", Duration::from_millis(100)),
            Err(ReplayError::Timeout { program: "sleep".into(), seconds: 0 })
        );
        let mut absent = Command::new("definitely-not-a-program-xyz");
        assert!(matches!(run_captured(&mut absent, "x", Duration::from_secs(1)), Err(ReplayError::Spawn { .. })));
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_grandchild_left_behind_by_a_finished_child_is_killed() -> Result<(), String> {
        let root = scratch_root("grandchild")?;
        let pid_file = root.join("pid");
        // The shell starts a background process that holds the output pipes, writes its id, and exits;
        // the group is killed when the shell has exited, so the run ends at once and nothing remains.
        let script = format!("sleep 30 & echo $! > {}; exit 0", pid_file.display());
        let mut command = Command::new("sh");
        command.args(["-c", &script]);
        let start = Instant::now();
        let result = run_captured(&mut command, "sh", Duration::from_secs(20)).map_err(|e| e.to_string())?;
        let elapsed = start.elapsed();
        assert_eq!(result.code, Some(0));
        assert!(elapsed < Duration::from_secs(10), "{elapsed:?}");
        let pid = fs::read_to_string(&pid_file).map_err(|e| e.to_string())?.trim().to_string();
        assert!(!pid.is_empty());
        assert!(gone_within(&pid, Duration::from_secs(3)), "the grandchild {pid} is still running");
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_child_that_ignores_the_deadline_while_running_leaves_no_process_behind() -> Result<(), String> {
        let root = scratch_root("groupkill")?;
        let pid_file = root.join("pid");
        // The shell waits for a background process, so the shell itself is still running at the deadline.
        let script = format!("sleep 30 & echo $! > {}; wait", pid_file.display());
        let mut command = Command::new("sh");
        command.args(["-c", &script]);
        let start = Instant::now();
        let result = run_captured(&mut command, "sh", Duration::from_millis(500));
        assert!(matches!(result, Err(ReplayError::Timeout { .. })));
        assert!(start.elapsed() < Duration::from_secs(5));
        let pid = fs::read_to_string(&pid_file).map_err(|e| e.to_string())?.trim().to_string();
        assert!(gone_within(&pid, Duration::from_secs(3)), "the background process {pid} is still running");
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_descendant_that_left_the_group_and_holds_the_output_is_a_timeout() -> Result<(), String> {
        // Documented limit: a process started with setsid is outside the group and is not killed;
        // while it holds the output streams open the run is refused at the deadline. The shell waits
        // until the descendant has left the group (it writes its id from inside its new session), so
        // the group kill at the shell's exit cannot reach it, however slow the machine is.
        let root = scratch_root("setsid")?;
        let pid_file = root.join("pid");
        let script = format!(
            "setsid sh -c 'echo $$ > {f}.tmp; mv {f}.tmp {f}; exec sleep 3' & while [ ! -s {f} ]; do :; done; exit 0",
            f = pid_file.display()
        );
        let mut command = Command::new("sh");
        command.args(["-c", &script]);
        let start = Instant::now();
        let result = run_captured(&mut command, "sh", Duration::from_millis(500));
        assert_eq!(result, Err(ReplayError::Timeout { program: "sh".into(), seconds: 0 }));
        assert!(start.elapsed() < Duration::from_millis(2500), "{:?}", start.elapsed());
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn run_reports_which_half_refused() -> Result<(), String> {
        let (root, lean) = fake_root("halves", "4.35.0")?;
        let options = Options { half: Half::Lean, ..fake_options(lean.clone(), &root) };
        let summary = run(&options).map_err(|f| format!("{f:?}"))?;
        assert_eq!(summary.len(), 1);
        fs::write(root.join("fm/lean/Math/Combinatorics/VarietyGraph.lean"), "theorem t : True := by sorry\n").map_err(|e| e.to_string())?;
        let failure = run(&options).err().ok_or("expected a refusal")?;
        assert!(failure.lean_failed && !failure.rust_failed && failure.summary.is_empty(), "{failure:?}");
        // Check mode with both halves: the Lean receipt is gone (withdrawn above), no Rust record exists.
        fs::write(root.join("fm/lean/Math/Combinatorics/VarietyGraph.lean"), "theorem t : True := trivial\n").map_err(|e| e.to_string())?;
        run(&options).map_err(|f| format!("{f:?}"))?;
        let check = Options { check: true, half: Half::Both, ..fake_options(lean, &root) };
        let failure = run(&check).err().ok_or("expected a refusal")?;
        assert!(!failure.lean_failed && failure.rust_failed, "{failure:?}");
        assert_eq!(failure.summary.len(), 1);
        assert!(closing_message(&check, &failure).contains("check mode runs nothing"));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_large_output_is_captured_whole() -> Result<(), ReplayError> {
        let mut command = Command::new("sh");
        command.args(["-c", "i=0; while [ $i -lt 20000 ]; do echo line$i; i=$((i+1)); done; echo err >&2"]);
        let out = run_captured(&mut command, "sh", Duration::from_secs(60))?;
        assert_eq!(out.stdout.lines().count(), 20000);
        assert_eq!(out.stderr.trim(), "err");
        Ok(())
    }

    // ----- Lean run with a stand-in compiler ------------------------------------------------

    #[cfg(unix)]
    fn fake_root(tag: &str, version: &str) -> Result<(PathBuf, PathBuf), String> {
        use std::os::unix::fs::PermissionsExt;
        let root = scratch_root(tag)?;
        fs::write(root.join("lean4/lean-toolchain"), "leanprover/lean4:v4.35.0\n").map_err(|e| e.to_string())?;
        fs::write(root.join(format!("lean4/{BASE_MODULE}.lean")), "theorem t : True := trivial\n").map_err(|e| e.to_string())?;
        for module in ["VarietyFisher", "ClassicalActionCounterexamples"] {
            fs::write(root.join(format!("lean4/{module}.lean")), "import ClassicalActionWave\ntheorem t : True := trivial\n").map_err(|e| e.to_string())?;
        }
        fs::write(root.join("fm/lean/Math/Combinatorics/VarietyGraph.lean"), "theorem t : True := trivial\n").map_err(|e| e.to_string())?;
        let script = format!(
            "#!/bin/sh\nD=$(dirname \"$0\")\n\
             if [ \"$1\" = --version ]; then echo 'Lean (version {version}, x86_64, commit c, Release)'; exit 0; fi\n\
             if [ \"$1\" = -o ]; then\n\
               if grep -q BREAK \"$3\"; then echo 'boom'; exit 1; fi\n\
               if grep -q EMITERR \"$3\"; then echo 'x.lean:1:0: error: unknown identifier'; exit 0; fi\n\
               if grep -q EMITWARN \"$3\"; then echo 'x.lean:1:0: warning: unused variable'; exit 0; fi\n\
               if [ -f \"$D/modify\" ]; then case \"$3\" in *VarietyGraph.lean) echo '-- more' >> \"$D/lean4/VarietyGraph.lean\";; esac; fi\n\
               exit 0\n\
             fi\n\
             MODE=$(cat \"$D/audit_mode\" 2>/dev/null)\n\
             if [ \"$MODE\" = fail ]; then echo 'unknown constant'; exit 1; fi\n\
             grep '^#print axioms' \"$1\" | while read a b n; do\n\
               AX=propext\n\
               if [ \"$MODE\" = spoofsorry ] && [ \"$n\" = VarietyGraph.no_connected_leibnizian_4 ]; then AX=sorryAx; fi\n\
               echo \"'$n' depends on axioms: [$AX]\"\n\
               if [ \"$MODE\" = dup ]; then echo \"'$n' depends on axioms: [$AX]\"; fi\n\
             done\n\
             if [ \"$MODE\" = noise ]; then echo hello; fi\n\
             if [ \"$MODE\" = spoofsorry ]; then echo \"'VarietyGraph.no_connected_leibnizian_4' does not depend on any axioms\" >&2; fi\n"
        );
        let lean = root.join("fake-lean");
        let _guard = spawn_guard();
        fs::write(&lean, script).map_err(|e| e.to_string())?;
        fs::set_permissions(&lean, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
        Ok((root, lean))
    }

    #[cfg(unix)]
    fn fake_options(lean: PathBuf, root: &Path) -> Options {
        Options { lean, root: Some(root.to_path_buf()), lean_timeout: Duration::from_secs(60), ..Options::default() }
    }

    #[cfg(unix)]
    fn refused(root: &Path, lean: &Path) -> Result<Vec<ReplayError>, String> {
        run_lean(root, &fake_options(lean.to_path_buf(), root)).err().ok_or_else(|| "expected a refusal".to_string())
    }

    #[cfg(unix)]
    #[test]
    fn full_lean_run_writes_a_receipt_that_check_accepts() -> Result<(), String> {
        let (root, lean) = fake_root("fullrun", "4.35.0")?;
        let receipt = run_lean(&root, &fake_options(lean, &root)).map_err(|e| format!("{e:?}"))?;
        assert_eq!(receipt.rows.len(), LEAN_NODES.len());
        assert!(root.join(LEAN_RECEIPT).is_file());
        assert_eq!(check_lean(&root, &LEAN_NODES), Vec::new());
        let base = hash_file(&root.join("fm/lean/Math/Analysis/ClassicalActionWave.lean")).map_err(|e| e.to_string())?;
        let importers: Vec<bool> = receipt.rows.iter().map(|r| r.imports_sha256.as_deref() == Some(base.as_str())).collect();
        assert_eq!(importers, vec![true, true, true, true, false, false]);
        fs::write(root.join("fm/lean/Math/Combinatorics/VarietyGraph.lean"), "changed\n").map_err(|e| e.to_string())?;
        assert_eq!(check_lean(&root, &LEAN_NODES).len(), 2);
        fs::write(root.join("fm/lean/Math/Analysis/ClassicalActionWave.lean"), "theorem other : True := trivial\n").map_err(|e| e.to_string())?;
        assert!(check_lean(&root, &LEAN_NODES).len() >= 6);
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn refusals_withdraw_the_receipt() -> Result<(), String> {
        let (root, lean) = fake_root("refuse", "4.35.0")?;
        let options = fake_options(lean, &root);
        run_lean(&root, &options).map_err(|e| format!("{e:?}"))?;
        fs::write(root.join("fm/lean/Math/Combinatorics/VarietyGraph.lean"), "theorem t : True := by sorry\n").map_err(|e| e.to_string())?;
        let errors = run_lean(&root, &options).err().ok_or("expected refusal")?;
        assert!(matches!(errors.as_slice(), [ReplayError::AdmissionHits { module, .. }] if module == "VarietyGraph"), "{errors:?}");
        assert!(!root.join(LEAN_RECEIPT).exists());
        fs::write(root.join("fm/lean/Math/Combinatorics/VarietyGraph.lean"), "BREAK\n").map_err(|e| e.to_string())?;
        let errors = run_lean(&root, &options).err().ok_or("expected refusal")?;
        assert!(matches!(errors.as_slice(), [ReplayError::CompileFailed { code: Some(1), .. }]), "{errors:?}");
        fs::remove_file(root.join("fm/lean/Math/Combinatorics/VarietyGraph.lean")).map_err(|e| e.to_string())?;
        let errors = run_lean(&root, &options).err().ok_or("expected refusal")?;
        assert!(matches!(errors.as_slice(), [ReplayError::SourceMissing { .. }]), "{errors:?}");
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_compiler_that_prints_a_warning_or_an_error_and_exits_zero_is_refused() -> Result<(), String> {
        for (marker, word) in [("EMITERR", "error"), ("EMITWARN", "warning")] {
            for module in [BASE_MODULE, "VarietyGraph"] {
                let (root, lean) = fake_root(&format!("diag{marker}{module}"), "4.35.0")?;
                fs::write(root.join(format!("lean4/{module}.lean")), format!("-- {marker}\ntheorem t : True := trivial\n")).map_err(|e| e.to_string())?;
                let errors = refused(&root, &lean)?;
                assert!(errors.iter().any(|e| matches!(e, ReplayError::CompilerDiagnostics { module: m, tail } if m == module && tail.contains(word))), "{errors:?}");
                assert!(!root.join(LEAN_RECEIPT).exists());
                let _ = fs::remove_dir_all(&root);
            }
        }
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_source_that_changes_during_the_build_is_refused() -> Result<(), String> {
        let (root, lean) = fake_root("changing", "4.35.0")?;
        fs::write(root.join("modify"), "").map_err(|e| e.to_string())?;
        let errors = refused(&root, &lean)?;
        assert_eq!(errors, vec![ReplayError::SourceChanged { module: "VarietyGraph".into() }]);
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn the_audit_refuses_a_failed_run_noise_repeats_and_reports_on_the_wrong_stream() -> Result<(), String> {
        type Expect = fn(&ReplayError) -> bool;
        let cases: [(&str, Expect); 4] = [
            ("fail", |e| matches!(e, ReplayError::AuditRunFailed { code: Some(1), .. })),
            ("dup", |e| matches!(e, ReplayError::AnchorDuplicated { .. })),
            ("noise", |e| matches!(e, ReplayError::AuditNoise { .. })),
            ("spoofsorry", |e| matches!(e, ReplayError::ForbiddenAxiom { axiom, .. } if axiom == "sorryAx")),
        ];
        for (mode, expected) in cases {
            let (root, lean) = fake_root(&format!("audit{mode}"), "4.35.0")?;
            fs::write(root.join("audit_mode"), mode).map_err(|e| e.to_string())?;
            let errors = run_lean(&root, &fake_options(lean, &root)).err().ok_or("expected a refusal")?;
            assert!(errors.iter().any(expected), "{mode}: {errors:?}");
            assert!(!root.join(LEAN_RECEIPT).exists(), "{mode}");
            let _ = fs::remove_dir_all(&root);
        }
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn wrong_compiler_or_toolchain_file_is_refused_and_partial_runs_leave_the_receipt() -> Result<(), String> {
        let (root, lean) = fake_root("toolchain", "4.34.0")?;
        let errors = run_lean(&root, &fake_options(lean, &root)).err().ok_or("expected refusal")?;
        assert!(matches!(errors.as_slice(), [ReplayError::ToolchainMismatch { .. }]), "{errors:?}");
        let (root2, lean2) = fake_root("toolchain2", "4.35.0")?;
        fs::write(root2.join("lean4/lean-toolchain"), "leanprover/lean4:v4.36.0\n").map_err(|e| e.to_string())?;
        assert!(matches!(run_lean(&root2, &fake_options(lean2.clone(), &root2)).err().as_deref(), Some([ReplayError::ToolchainMismatch { .. }])));
        fs::write(root2.join("lean4/lean-toolchain"), "leanprover/lean4:v4.35.0\n").map_err(|e| e.to_string())?;
        write_text(&root2.join(LEAN_RECEIPT), "keep\n").map_err(|e| e.to_string())?;
        let mut options = fake_options(lean2, &root2);
        options.modules = Some(vec!["VarietyGraph".to_string()]);
        let receipt = run_lean(&root2, &options).map_err(|e| format!("{e:?}"))?;
        assert_eq!(receipt.rows.len(), 2);
        assert_eq!(fs::read_to_string(root2.join(LEAN_RECEIPT)).map_err(|e| e.to_string())?, "keep\n");
        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_dir_all(&root2);
        Ok(())
    }

    // ----- Rust half with stand-in tools ----------------------------------------------------

    /// The lines of a stand-in cargo that answer `metadata` with the scratch tree's document.
    #[cfg(unix)]
    fn metadata_branch(root: &Path) -> String {
        format!(
            "if [ \"$1\" = metadata ]; then\n  [ \"$2 $3 $4\" = '--offline --format-version 1' ] || exit 9\n  cat '{}' || exit 7\n  exit 0\nfi",
            root.join("metadata.json").display()
        )
    }

    #[cfg(unix)]
    fn fake_tool(root: &Path, name: &str, version_exit: i32, test_exit: i32, passed: i64) -> Result<PathBuf, String> {
        use std::os::unix::fs::PermissionsExt;
        let script = format!(
            "#!/bin/sh\n{}\nif [ \"$1\" = -vV ]; then printf '%s\\n' '{name} 1.0' 'binary: {name}' 'commit-hash: abc' 'host: h' 'release: 1.0'; exit {version_exit}; fi\n\
             echo 'test result: ok. {passed} passed; 0 failed; 0 ignored'\nexit {test_exit}\n",
            metadata_branch(root)
        );
        let path = root.join(name);
        let _guard = spawn_guard();
        fs::write(&path, script).map_err(|e| e.to_string())?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
        Ok(path)
    }

    #[cfg(unix)]
    fn rust_options() -> Options {
        Options { cargo_timeout: Duration::from_secs(60), ..Options::default() }
    }

    #[cfg(unix)]
    fn rust_tree_with_crates(tag: &str) -> Result<PathBuf, String> {
        let (root, _) = rust_tree(tag)?;
        Ok(root)
    }

    #[cfg(unix)]
    #[test]
    fn a_passing_rust_run_writes_a_record_that_check_accepts() -> Result<(), String> {
        let root = rust_tree_with_crates("rustpass")?;
        let rustc = fake_tool(&root, "rustc", 0, 0, 0)?;
        let cargo = fake_tool(&root, "cargo", 0, 0, 4)?;
        assert_eq!(run_rust_with(&root, &rust_options(), &rustc, &cargo), Vec::new());
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        let text = fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?;
        assert!(text.contains("\"passed\": true") && text.contains("\"passed\": 4"));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_passing_run_records_the_source_hashes_and_a_source_edited_during_the_run_is_refused() -> Result<(), String> {
        use std::os::unix::fs::PermissionsExt;
        let root = rust_tree_with_crates("rustsources")?;
        let rustc = fake_tool(&root, "rustc", 0, 0, 0)?;
        let cargo = fake_tool(&root, "cargo", 0, 0, 4)?;
        assert_eq!(run_rust_with(&root, &rust_options(), &rustc, &cargo), Vec::new());
        let text = fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?;
        let lib = format!("code/rust/src/{}/lib.rs", RUST_CRATES[0].dir);
        let hash = hash_file(&root.join(&lib)).map_err(|e| e.to_string())?;
        assert!(text.contains(&format!("\"path\": \"{lib}\"")) && text.contains(&hash), "{text}");
        // A cargo that edits a source of the first crate while it runs.
        let edited = root.join(&lib);
        let script = format!(
            "#!/bin/sh\n{}\nif [ \"$1\" = -vV ]; then printf '%s\\n' 'cargo 1.0' 'commit-hash: abc' 'host: h'; exit 0; fi\n\
             echo '// edit' >> {}\necho 'test result: ok. 1 passed; 0 failed; 0 ignored'\n",
            metadata_branch(&root),
            edited.display()
        );
        let path = root.join("cargo-editing");
        {
            let _guard = spawn_guard();
            fs::write(&path, script).map_err(|e| e.to_string())?;
            fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
        }
        let errors = run_rust_with(&root, &rust_options(), &rustc, &path);
        assert!(errors.iter().any(|e| matches!(e, ReplayError::SourceChanged { module } if module == RUST_CRATES[0].package)), "{errors:?}");
        let text = fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?;
        assert!(text.contains("\"passed\": false"));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_passing_run_records_toolchain_reports_local_dependencies_and_build_inputs() -> Result<(), String> {
        let root = rust_tree_with_crates("rustbuild")?;
        let rustc = fake_tool(&root, "rustc", 0, 0, 0)?;
        let cargo = fake_tool(&root, "cargo", 0, 0, 4)?;
        assert_eq!(run_rust_with(&root, &rust_options(), &rustc, &cargo), Vec::new());
        let record: Value = serde_json::from_str(&fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        assert_eq!(record["schema_version"], "tfqm.least-action-verification.v2");
        assert_eq!(record["toolchain"]["rustc"], "rustc 1.0\nbinary: rustc\ncommit-hash: abc\nhost: h\nrelease: 1.0");
        assert_eq!(record["toolchain"]["cargo"], "cargo 1.0\nbinary: cargo\ncommit-hash: abc\nhost: h\nrelease: 1.0");
        let row = &record["crates"][0];
        assert_eq!(row["local_dependencies"], serde_json::json!([GOVERNANCE_DIR]));
        let inputs: Vec<&str> = row["build_inputs"].as_array().ok_or("no build inputs")?.iter().filter_map(|f| f["path"].as_str()).collect();
        let lib = format!("{GOVERNANCE_DIR}/src/lib.rs");
        let manifest = format!("{GOVERNANCE_DIR}/Cargo.toml");
        assert_eq!(inputs, vec!["code/rust/Cargo.lock", "code/rust/Cargo.toml", manifest.as_str(), lib.as_str()]);
        let lock_hash = hash_file(&root.join("code/rust/Cargo.lock")).map_err(|e| e.to_string())?;
        assert_eq!(row["build_inputs"][0]["sha256"], lock_hash.as_str());
        // The sources list is still the crate directory only.
        let paths: Vec<&str> = row["sources"].as_array().ok_or("no sources")?.iter().filter_map(|f| f["path"].as_str()).collect();
        assert!(paths.iter().all(|p| p.starts_with(&format!("code/rust/src/{}/", RUST_CRATES[0].dir))), "{paths:?}");
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_lockfile_or_dependency_edited_during_the_run_is_refused() -> Result<(), String> {
        use std::os::unix::fs::PermissionsExt;
        let root = rust_tree_with_crates("rustbuildedit")?;
        let rustc = fake_tool(&root, "rustc", 0, 0, 0)?;
        for target in ["code/rust/Cargo.lock".to_string(), format!("{GOVERNANCE_DIR}/src/lib.rs")] {
            let script = format!(
                "#!/bin/sh\n{}\nif [ \"$1\" = -vV ]; then printf '%s\\n' 'cargo 1.0' 'commit-hash: abc' 'host: h'; exit 0; fi\n\
                 echo '# edit' >> {}\necho 'test result: ok. 1 passed; 0 failed; 0 ignored'\n",
                metadata_branch(&root),
                root.join(&target).display()
            );
            let path = root.join("cargo-editing-inputs");
            {
                let _guard = spawn_guard();
                fs::write(&path, script).map_err(|e| e.to_string())?;
                fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
            }
            let errors = run_rust_with(&root, &rust_options(), &rustc, &path);
            assert!(errors.iter().any(|e| matches!(e, ReplayError::SourceChanged { module } if module.ends_with("(build inputs)"))), "{target}: {errors:?}");
            assert!(fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?.contains("\"passed\": false"));
            // Put the edited file back (drop the appended line) for the next round.
            let text = fs::read_to_string(root.join(&target)).map_err(|e| e.to_string())?;
            fs::write(root.join(&target), text.replace("# edit\n", "")).map_err(|e| e.to_string())?;
        }
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_failing_cargo_metadata_is_refused_and_recorded_as_not_passed() -> Result<(), String> {
        let root = rust_tree_with_crates("rustmeta")?;
        let rustc = fake_tool(&root, "rustc", 0, 0, 0)?;
        let cargo = fake_tool(&root, "cargo", 0, 0, 4)?;
        assert_eq!(run_rust_with(&root, &rust_options(), &rustc, &cargo), Vec::new());
        // Not JSON.
        write_text(&root.join("metadata.json"), "not json\n").map_err(|e| e.to_string())?;
        let errors = run_rust_with(&root, &rust_options(), &rustc, &cargo);
        assert!(matches!(errors.as_slice(), [ReplayError::Metadata { detail }] if detail.contains("not JSON")), "{errors:?}");
        let text = fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?;
        assert!(text.contains("\"passed\": false") && text.contains("Metadata"), "{text}");
        assert!(!check_rust(&root, &RUST_CRATES).is_empty());
        // A document that does not name the table crates.
        write_text(&root.join("metadata.json"), "{\"packages\": [], \"resolve\": {\"nodes\": []}}\n").map_err(|e| e.to_string())?;
        let errors = run_rust_with(&root, &rust_options(), &rustc, &cargo);
        assert_eq!(errors.len(), RUST_CRATES.len(), "{errors:?}");
        assert!(errors.iter().all(|e| matches!(e, ReplayError::Metadata { .. })));
        // A cargo that exits with a failure on `metadata`.
        fs::remove_file(root.join("metadata.json")).map_err(|e| e.to_string())?;
        let errors = run_rust_with(&root, &rust_options(), &rustc, &cargo);
        assert!(matches!(errors.as_slice(), [ReplayError::Metadata { detail }] if detail.contains("exit")), "{errors:?}");
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_failing_cargo_test_is_refused_and_recorded_as_not_passed() -> Result<(), String> {
        let root = rust_tree_with_crates("rustfail")?;
        let rustc = fake_tool(&root, "rustc", 0, 0, 0)?;
        let cargo = fake_tool(&root, "cargo", 0, 101, 4)?;
        let errors = run_rust_with(&root, &rust_options(), &rustc, &cargo);
        assert_eq!(errors.len(), 6, "{errors:?}");
        assert!(errors.iter().all(|e| matches!(e, ReplayError::TestsFailed { code: Some(101), .. })));
        let text = fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?;
        assert!(text.contains("\"passed\": false"));
        assert!(!check_rust(&root, &RUST_CRATES).is_empty());
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_crate_that_passes_no_case_is_refused() -> Result<(), String> {
        let root = rust_tree_with_crates("rustnone")?;
        let rustc = fake_tool(&root, "rustc", 0, 0, 0)?;
        let cargo = fake_tool(&root, "cargo", 0, 0, 0)?;
        let errors = run_rust_with(&root, &rust_options(), &rustc, &cargo);
        assert_eq!(errors.len(), 3, "{errors:?}");
        assert!(errors.iter().all(|e| matches!(e, ReplayError::NoTestsRan { .. })));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_failed_tool_version_replaces_an_earlier_success_record() -> Result<(), String> {
        let root = rust_tree_with_crates("rustversion")?;
        let rustc = fake_tool(&root, "rustc", 0, 0, 0)?;
        let cargo = fake_tool(&root, "cargo", 0, 0, 4)?;
        assert_eq!(run_rust_with(&root, &rust_options(), &rustc, &cargo), Vec::new());
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        let bad_cargo = fake_tool(&root, "cargo", 1, 0, 4)?;
        let errors = run_rust_with(&root, &rust_options(), &rustc, &bad_cargo);
        assert!(matches!(errors.as_slice(), [ReplayError::Spawn { program, .. }] if program == "cargo"), "{errors:?}");
        let text = fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?;
        assert!(text.contains("\"passed\": false") && text.contains("Spawn"), "{text}");
        assert!(!check_rust(&root, &RUST_CRATES).is_empty());
        let bad_rustc = fake_tool(&root, "rustc", 1, 0, 0)?;
        assert!(matches!(run_rust_with(&root, &rust_options(), &bad_rustc, &cargo).as_slice(), [ReplayError::Spawn { program, .. }] if program == "rustc"));
        assert!(!check_rust(&root, &RUST_CRATES).is_empty());
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn a_record_that_cannot_be_written_is_withdrawn() -> Result<(), String> {
        let root = rust_tree_with_crates("rustwrite")?;
        let rustc = fake_tool(&root, "rustc", 0, 0, 0)?;
        let cargo = fake_tool(&root, "cargo", 1, 0, 4)?;
        let path = root.join(VERIFICATION);
        write_text(&path, "an earlier success\n").map_err(|e| e.to_string())?;
        // A directory where the temporary file would go makes the write fail.
        let blocker = root.join(format!("dag/derivations/evidence/least_action/.verification.json.tmp-{}", std::process::id()));
        fs::create_dir_all(&blocker).map_err(|e| e.to_string())?;
        let errors = run_rust_with(&root, &rust_options(), &rustc, &cargo);
        assert!(errors.iter().any(|e| matches!(e, ReplayError::Io { .. })), "{errors:?}");
        assert!(!path.exists(), "the earlier record is still there");
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    // ----- included files, default-run rule, environment, bound files ------------------------

    #[test]
    fn include_macros_are_read_from_source_text() {
        let text = "const A: &str = include_str!(\"a/b.txt\");\nlet b = include_bytes! ( \"../c\" , );\nlet d = include_str !(\"d\");\nmy_include_str!(\"no\");\nlet s = include_str;\n";
        assert_eq!(include_literals(text), vec![Ok("a/b.txt".to_string()), Ok("../c".to_string()), Ok("d".to_string())]);
        for bad in [
            "include_str!(concat!(env!(\"X\"), \"/f\"))",
            "include_str!(r\"raw\")",
            "include_str!(\"a\\\\b\")",
            "include_bytes!(\"a\" + \"b\")",
            "include_str!(\"open",
            "include_str!",
        ] {
            let found = include_literals(bad);
            assert!(matches!(found.as_slice(), [Err(_)]), "{bad}: {found:?}");
        }
        assert_eq!(include_literals("include_str!{\"x\"}include_bytes![\"y\"]"), vec![Ok("x".to_string()), Ok("y".to_string())]);
        assert_eq!(include_target("a/b/lib.rs", "../../e/f.txt").as_deref(), Some("e/f.txt"));
        assert_eq!(include_target("a/b/lib.rs", "./x//y").as_deref(), Some("a/b/x/y"));
        assert_eq!(include_target("a/b/lib.rs", "../../../x"), None);
        assert_eq!(include_target("a/b/lib.rs", "/etc/x"), None);
        assert_eq!(include_target("a/lib.rs", "..\\x"), None);
        assert_eq!(include_target("lib.rs", ".."), None);
        assert_eq!(include_target("lib.rs", "."), None);
    }

    #[test]
    fn the_real_crates_include_only_declared_files() -> Result<(), String> {
        let root = locate_root(&Options::default()).map_err(|e| e.to_string())?;
        for entry in RUST_CRATES {
            let sources = crate_sources(&root, &entry).map_err(|e| e.to_string())?;
            let found = crate_includes(&root, &entry, &sources).map_err(|e| e.to_string())?;
            assert!(!found.is_empty(), "{}", entry.package);
            for path in entry.included {
                assert!(found.iter().any(|f| f.path == *path), "{path} is declared but not included");
            }
        }
        Ok(())
    }

    #[test]
    fn check_binds_every_included_file() -> Result<(), String> {
        let (root, results) = rust_tree("included")?;
        write_record(&root, &results, &[])?;
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        let text = fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?;
        assert!(text.contains("\"included_files\""));
        for entry in RUST_CRATES {
            for path in entry.included {
                let file = root.join(path);
                let original = fs::read_to_string(&file).map_err(|e| e.to_string())?;
                fs::write(&file, format!("{original}x")).map_err(|e| e.to_string())?;
                let found = check_rust(&root, &RUST_CRATES);
                assert!(only_stale(&found, "include hashes to"), "{path}: {found:?}");
                fs::write(&file, original).map_err(|e| e.to_string())?;
            }
        }
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        // A recorded included file that is no longer included, and a list that is absent.
        let mut extra = results.clone();
        extra[0].included_files.push(SourceFile { path: "z/other.txt".into(), sha256: "h".into() });
        write_record(&root, &extra, &[])?;
        assert!(only_stale(&check_rust(&root, &RUST_CRATES), "recorded include file is gone"));
        let mut missing = results.clone();
        missing[1].included_files.clear();
        write_record(&root, &missing, &[])?;
        assert!(only_stale(&check_rust(&root, &RUST_CRATES), "include file is not in the record"));
        write_record(&root, &results, &[])?;
        edit_record(&root, |_, row| {
            row.remove("included_files");
        })?;
        let found = check_rust(&root, &RUST_CRATES);
        assert_eq!(found.len(), RUST_CRATES.len(), "{found:?}");
        assert!(found.iter().all(|e| e.to_string().contains("no list of included files")));
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn a_source_that_includes_an_undeclared_file_is_refused_in_check_and_in_a_run() -> Result<(), String> {
        let (root, results) = rust_tree("undeclared")?;
        write_record(&root, &results, &[])?;
        put(&root, "evidence/other/data.txt", "data\n")?;
        let lib = root.join(format!("code/rust/src/{}/lib.rs", RUST_CRATES[2].dir));
        let original = fs::read_to_string(&lib).map_err(|e| e.to_string())?;
        for added in [
            "pub const U: &str = include_str!(\"../../../../evidence/other/data.txt\");\n",
            "pub const U: &[u8] = include_bytes!(\"../../../../evidence/other/data.txt\");\n",
            "pub const U: &str = include_str!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/x\"));\n",
            "pub const U: &str = include_str!(\"../../../../../../outside\");\n",
        ] {
            write_record(&root, &results, &[])?;
            fs::write(&lib, format!("{original}{added}")).map_err(|e| e.to_string())?;
            let found = check_rust(&root, &RUST_CRATES);
            assert!(found.iter().any(|e| matches!(e, ReplayError::UndeclaredInclude { package, .. } if package == RUST_CRATES[2].package)), "{added}: {found:?}");
            #[cfg(unix)]
            {
                let errors = run_rust_with(&root, &rust_options(), &fake_tool(&root, "rustc", 0, 0, 0)?, &fake_tool(&root, "cargo", 0, 0, 4)?);
                assert!(errors.iter().any(|e| matches!(e, ReplayError::UndeclaredInclude { .. })), "{added}: {errors:?}");
                let text = fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?;
                assert!(text.contains("\"passed\": false") && !text.contains(&format!("\"package\": \"{}\"", RUST_CRATES[2].package)), "{text}");
            }
        }
        fs::write(&lib, &original).map_err(|e| e.to_string())?;
        #[cfg(unix)]
        {
            let errors = run_rust_with(&root, &rust_options(), &fake_tool(&root, "rustc", 0, 0, 0)?, &fake_tool(&root, "cargo", 0, 0, 4)?);
            assert_eq!(errors, Vec::new());
        }
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn check_refuses_a_record_whose_default_run_passed_no_case() -> Result<(), String> {
        let (root, results) = rust_tree("defaultzero")?;
        write_record(&root, &results, &[])?;
        edit_record(&root, |_, row| {
            if let Some(run) = row.get_mut("default_run").and_then(Value::as_object_mut) {
                run.insert("passed".into(), Value::from(0));
            }
            if let Some(run) = row.get_mut("ignored_run").and_then(Value::as_object_mut) {
                run.insert("passed".into(), Value::from(5));
            }
        })?;
        let found = check_rust(&root, &RUST_CRATES);
        assert_eq!(found.len(), RUST_CRATES.len(), "{found:?}");
        assert!(found.iter().all(|e| e.to_string().contains("no passed test case is recorded for the default run")), "{found:?}");
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn passed_ignored_tests_do_not_make_up_for_a_default_run_without_one() -> Result<(), String> {
        use std::os::unix::fs::PermissionsExt;
        let root = rust_tree_with_crates("rustdefaultzero")?;
        let rustc = fake_tool(&root, "rustc", 0, 0, 0)?;
        let script = format!(
            "#!/bin/sh\n{}\nif [ \"$1\" = -vV ]; then printf '%s\\n' 'cargo 1.0' 'commit-hash: abc' 'host: h'; exit 0; fi\n\
             case \"$*\" in *--ignored*) echo 'test result: ok. 3 passed; 0 failed; 0 ignored';; *) echo 'test result: ok. 0 passed; 0 failed; 2 ignored';; esac\n",
            metadata_branch(&root)
        );
        let cargo = root.join("cargo-ignored-only");
        {
            let _guard = spawn_guard();
            fs::write(&cargo, script).map_err(|e| e.to_string())?;
            fs::set_permissions(&cargo, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
        }
        let errors = run_rust_with(&root, &rust_options(), &rustc, &cargo);
        assert_eq!(errors.len(), RUST_CRATES.len(), "{errors:?}");
        assert!(errors.iter().all(|e| matches!(e, ReplayError::NoTestsRan { .. })), "{errors:?}");
        assert!(fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?.contains("\"passed\": false"));
        assert!(!check_rust(&root, &RUST_CRATES).is_empty());
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn cargo_runs_without_the_evidence_write_switches() {
        let root = Path::new("/nonexistent");
        let command = cargo_command(root, Path::new("cargo"), &["test"]);
        let envs: Vec<(String, bool)> =
            command.get_envs().map(|(k, v)| (k.to_string_lossy().into_owned(), v.is_none())).collect();
        for name in ["WRITE_EVIDENCE", "TFQM_WRITE_EVIDENCE"] {
            assert!(envs.contains(&(name.to_string(), true)), "{name} is not removed: {envs:?}");
        }
    }

    #[test]
    fn cargo_and_version_runs_drop_the_compiler_variables_and_keep_the_target_dir() {
        let present: Vec<std::ffi::OsString> = [
            "CARGO_PROFILE_RELEASE_LTO",
            "CARGO_PROFILE_DEV_OPT_LEVEL",
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS",
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER",
            "CARGO_TARGET_DIR",
            "CARGO_HOME",
            "PATH",
        ]
        .iter()
        .map(std::ffi::OsString::from)
        .collect();
        let mut command = Command::new("cargo");
        clean_environment_of(&mut command, present.into_iter());
        let envs: Vec<(String, bool)> =
            command.get_envs().map(|(k, v)| (k.to_string_lossy().into_owned(), v.is_none())).collect();
        let removed = |name: &str| envs.contains(&(name.to_string(), true));
        for name in WRITE_SWITCHES.iter().chain(COMPILER_SWITCHES) {
            assert!(removed(name), "{name} is not removed: {envs:?}");
        }
        assert_eq!(COMPILER_SWITCHES.len(), 14);
        for name in [
            "CARGO_PROFILE_RELEASE_LTO",
            "CARGO_PROFILE_DEV_OPT_LEVEL",
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS",
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER",
        ] {
            assert!(removed(name), "{name} is not removed: {envs:?}");
        }
        for name in ["CARGO_TARGET_DIR", "CARGO_HOME", "PATH"] {
            assert!(!envs.iter().any(|(k, _)| k == name), "{name} must be kept: {envs:?}");
        }
        let real = cargo_command(Path::new("/nonexistent"), Path::new("cargo"), &["test"]);
        assert!(real.get_envs().any(|(k, v)| k == "RUSTFLAGS" && v.is_none()));
        assert!(!real.get_envs().any(|(k, _)| k == "CARGO_TARGET_DIR"));
    }

    #[test]
    fn the_version_calls_run_with_the_compiler_variables_removed() {
        // Checked on the command, without changing the environment of the test process (other
        // tests spawn children concurrently).
        let command = version_command(Path::new("rustc"));
        assert_eq!(command.get_args().collect::<Vec<_>>(), ["-vV"]);
        for name in WRITE_SWITCHES.iter().chain(COMPILER_SWITCHES) {
            assert!(command.get_envs().any(|(k, v)| k == *name && v.is_none()), "{name} is not removed");
        }
        assert!(!command.get_envs().any(|(k, _)| k == KEPT_VARIABLE));
    }

    #[test]
    fn check_refuses_a_record_whose_errors_are_absent_not_a_list_or_not_empty() -> Result<(), String> {
        let (root, results) = rust_tree("recorderrors")?;
        write_record(&root, &results, &[])?;
        assert_eq!(check_rust(&root, &RUST_CRATES), Vec::new());
        let path = root.join(VERIFICATION);
        let original = fs::read_to_string(&path).map_err(|e| e.to_string())?;
        let edited = |change: &dyn Fn(&mut serde_json::Map<String, Value>)| -> Result<(), String> {
            let mut record: Value = serde_json::from_str(&original).map_err(|e| e.to_string())?;
            change(record.as_object_mut().ok_or("record is not an object")?);
            write_text(&path, &record.to_string()).map_err(|e| e.to_string())
        };
        let cases: [(&str, &dyn Fn(&mut serde_json::Map<String, Value>)); 4] = [
            ("absent", &|r| {
                r.remove("errors");
            }),
            ("object", &|r| {
                r.insert("errors".into(), Value::Object(Default::default()));
            }),
            ("string", &|r| {
                r.insert("errors".into(), Value::from("none"));
            }),
            ("non-empty", &|r| {
                r.insert("errors".into(), Value::Array(vec![Value::from("an error")]));
            }),
        ];
        for (label, change) in cases {
            edited(change)?;
            let found = check_rust(&root, &RUST_CRATES);
            assert!(
                found.iter().any(|e| matches!(e, ReplayError::StaleReceipt { item, .. } if item == "errors")),
                "{label}: {found:?}"
            );
        }
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[test]
    fn include_and_path_forms_are_found_and_include_str_alone_is_not() {
        for text in [
            "include!(\"a.rs\");",
            "include ! (\"a.rs\");",
            "mod m { include!{\"a.rs\"} }",
            "// include!(\"a.rs\")",
            "std::include!(\"a.rs\");",
        ] {
            assert_eq!(forbidden_source_forms(text), vec!["include! is not allowed in a table crate"], "{text}");
        }
        for text in [
            "#[path = \"a.rs\"]\nmod m;",
            "# [ path = \"a.rs\" ]\nmod m;",
            "#[path=\"a.rs\"] mod m;",
            "#![path = \"a.rs\"]",
            "#[cfg_attr(test, path = \"a.rs\")]\nmod m;",
            "# [ cfg_attr ( unix , path=\"a.rs\" ) ]\nmod m;",
        ] {
            assert_eq!(forbidden_source_forms(text), vec!["#[path] is not allowed in a table crate"], "{text}");
        }
        for text in [
            "const A: &str = include_str!(\"a.txt\");",
            "const A: &[u8] = include_bytes!(\"a.txt\");",
            "#[derive(Debug)]\nstruct S;",
            "let path = 1; let include = 2;",
            "reinclude!(\"a.rs\");",
            "my_include ! { }",
            "#[cfg(test)] mod path_tests {}",
            "#[cfg_attr(test, derive(Debug))]\nstruct S; fn f() { let path = 1; }",
            "#[cfg_attr(test, my_path = \"x\")]\nstruct S;",
        ] {
            assert!(forbidden_source_forms(text).is_empty(), "{text}");
        }
    }

    #[test]
    fn a_table_crate_source_with_include_or_path_is_refused_but_include_str_is_not() -> Result<(), String> {
        let (root, results) = rust_tree("includeforms")?;
        write_record(&root, &results, &[])?;
        let lib = root.join(format!("code/rust/src/{}/lib.rs", RUST_CRATES[0].dir));
        let original = fs::read_to_string(&lib).map_err(|e| e.to_string())?;
        for (added, detail) in [
            ("include!(\"other.rs\");\n", "include! is not allowed in a table crate"),
            ("#[path = \"other.rs\"]\nmod other;\n", "#[path] is not allowed in a table crate"),
            ("# [ path = \"other.rs\" ]\nmod other;\n", "#[path] is not allowed in a table crate"),
        ] {
            fs::write(&lib, format!("{original}{added}")).map_err(|e| e.to_string())?;
            let found = check_rust(&root, &RUST_CRATES);
            assert!(
                found.iter().any(|e| matches!(e, ReplayError::UndeclaredInclude { package, detail: d, .. } if package == RUST_CRATES[0].package && d == detail)),
                "{added}: {found:?}"
            );
        }
        let declared = format!("pub const D: &str = include_str!(\"../../../../{}\");\n", RUST_CRATES[0].included[0]);
        put(&root, RUST_CRATES[0].included[0], "data\n")?;
        fs::write(&lib, format!("{original}{declared}")).map_err(|e| e.to_string())?;
        let found = check_rust(&root, &RUST_CRATES);
        assert!(!found.iter().any(|e| matches!(e, ReplayError::UndeclaredInclude { .. })), "{found:?}");
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn an_expected_or_included_file_changed_during_the_run_is_refused() -> Result<(), String> {
        use std::os::unix::fs::PermissionsExt;
        let root = rust_tree_with_crates("rustboundedit")?;
        let rustc = fake_tool(&root, "rustc", 0, 0, 0)?;
        for target in [RUST_CRATES[1].expected[0], RUST_CRATES[1].included[0]] {
            let script = format!(
                "#!/bin/sh\n{}\nif [ \"$1\" = -vV ]; then printf '%s\\n' 'cargo 1.0' 'commit-hash: abc' 'host: h'; exit 0; fi\n\
                 echo 'edit' >> {}\necho 'test result: ok. 1 passed; 0 failed; 0 ignored'\n",
                metadata_branch(&root),
                root.join(target).display()
            );
            let cargo = root.join("cargo-editing-bound");
            {
                let _guard = spawn_guard();
                fs::write(&cargo, script).map_err(|e| e.to_string())?;
                fs::set_permissions(&cargo, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
            }
            let errors = run_rust_with(&root, &rust_options(), &rustc, &cargo);
            let package = RUST_CRATES[1].package;
            assert!(
                errors.iter().any(|e| matches!(e, ReplayError::SourceChanged { module } if module == &format!("{package} (expected and included files)"))),
                "{target}: {errors:?}"
            );
            assert!(fs::read_to_string(root.join(VERIFICATION)).map_err(|e| e.to_string())?.contains("\"passed\": false"));
            let text = fs::read_to_string(root.join(target)).map_err(|e| e.to_string())?;
            fs::write(root.join(target), text.replace("edit\nedit\n", "").replace("edit\n", "")).map_err(|e| e.to_string())?;
        }
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }
}
