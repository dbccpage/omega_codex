//! Runner for the Lean statement-mutation suites.
//!
//! A suite names one or more Lean sources and a table of mutations. Each
//! mutation replaces one anchor string (which must occur exactly once in its
//! source) so that a stated fact becomes false; the mutated copy is written to
//! a fresh temporary directory and compiled with plain `lean` from the
//! repository root, with `LEAN_PATH` set to the built library
//! (`.lake/build/lib/lean`). The suite passes when the unmutated source
//! compiles and every mutant fails to compile. The repository's Lean files are
//! never written to.
//!
//! What a pass shows: each listed edit is rejected by Lean. It does not show
//! that the listed edits exhaust the ways a statement could be weakened.
//!
//! Compiling is gated: it runs only when `OMEGA_TEST_LEAN_MUTATIONS=1`.
//! Without it the compile tests print why they were skipped and return. The
//! anchor check ([`anchor_errors`]) needs no Lean and is not gated.

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

/// Environment variable that turns the Lean compiles on (value `1`).
pub const GATE_VAR: &str = "OMEGA_TEST_LEAN_MUTATIONS";

/// One statement mutation: replace `old` (unique in `sources[source]`) by `new`.
pub struct Mutation {
    pub label: &'static str,
    pub source: usize,
    pub old: &'static str,
    pub new: &'static str,
}

/// Limit on one `lean` run. A run that hits the limit is INCONCLUSIVE: it
/// fails the test and is never counted as a rejected mutant.
pub enum Timeout {
    /// No limit.
    None,
    /// A fixed number of seconds.
    Fixed(u64),
    /// Seconds read from an environment variable, with a default.
    Env { var: &'static str, default: u64 },
}

pub struct Suite {
    /// Lean sources, relative to the repository root.
    pub sources: &'static [&'static str],
    /// File name given to each temporary copy.
    pub mutant_file: &'static str,
    /// A `lake build <target>` run once before any compile, when present.
    pub lake_build: Option<&'static str>,
    pub timeout: Timeout,
    pub mutations: &'static [Mutation],
}

/// Whether the Lean compiles are switched on.
pub fn gated_on() -> bool {
    std::env::var(GATE_VAR).as_deref() == Ok("1")
}

fn skip_notice() -> bool {
    if gated_on() {
        return false;
    }
    eprintln!("skipped: set {GATE_VAR}=1 to compile real Lean mutations");
    true
}

/// Source text with line ends normalised to `\n` (the anchors use `\n`).
fn read_source(rel: &str) -> String {
    let path = codex_check_common::repo_path(rel);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    text.replace("\r\n", "\n").replace('\r', "\n")
}

/// Problems with the mutation table that need no Lean: an anchor that does
/// not occur exactly once in its source, a mutation that changes nothing, a
/// repeated label, or an empty table.
pub fn anchor_errors(suite: &Suite) -> Vec<String> {
    let texts: Vec<String> = suite.sources.iter().map(|s| read_source(s)).collect();
    let mut errors = Vec::new();
    if suite.mutations.is_empty() {
        errors.push("no mutations listed".to_string());
    }
    for (n, m) in suite.mutations.iter().enumerate() {
        let count = texts[m.source].matches(m.old).count();
        if count != 1 {
            errors.push(format!("{}: anchor occurs {count} times in {}", m.label, suite.sources[m.source]));
        }
        if m.old == m.new {
            errors.push(format!("{}: replacement equals the anchor", m.label));
        }
        if suite.mutations[..n].iter().any(|other| other.label == m.label) {
            errors.push(format!("{}: label repeated", m.label));
        }
    }
    errors
}

/// Asserts that [`anchor_errors`] is empty.
pub fn assert_anchors(suite: &Suite) {
    let errors = anchor_errors(suite);
    assert!(errors.is_empty(), "{}", errors.join("\n"));
}

/// Gated: every unmutated source compiles.
pub fn assert_originals_compile(suite: &Suite) {
    if skip_notice() {
        return;
    }
    setup(suite);
    for rel in suite.sources {
        match compile(suite, &read_source(rel)) {
            Compiled::Finished { success: true, .. } => {}
            Compiled::Finished { output, .. } => panic!("{rel} does not compile:\n{output}"),
            Compiled::TimedOut(secs) => panic!("{rel}: INCONCLUSIVE: Lean did not finish within {secs} s"),
        }
    }
}

/// Gated: every mutant has a unique anchor and fails to compile. All
/// mutations are tried; the failures are reported together.
pub fn assert_mutations_fail(suite: &Suite) {
    if skip_notice() {
        return;
    }
    setup(suite);
    let texts: Vec<String> = suite.sources.iter().map(|s| read_source(s)).collect();
    let mut failures = Vec::new();
    for m in suite.mutations {
        let original = &texts[m.source];
        let count = original.matches(m.old).count();
        if count != 1 {
            failures.push(format!("{}: anchor occurs {count} times", m.label));
            continue;
        }
        match compile(suite, &original.replacen(m.old, m.new, 1)) {
            Compiled::Finished { success: false, .. } => {}
            Compiled::Finished { .. } => failures.push(format!("{} still compiles", m.label)),
            Compiled::TimedOut(secs) => {
                failures.push(format!("{}: INCONCLUSIVE: Lean did not finish within {secs} s", m.label))
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

enum Compiled {
    Finished { success: bool, output: String },
    TimedOut(u64),
}

/// Runs the suite's `lake build` target once per process, if it has one.
fn setup(suite: &Suite) {
    static DONE: OnceLock<Result<(), String>> = OnceLock::new();
    let Some(target) = suite.lake_build else { return };
    let result = DONE.get_or_init(|| {
        let status = Command::new("lake")
            .args(["build", target])
            .current_dir(codex_check_common::repo_root())
            .stdout(Stdio::null())
            .status()
            .map_err(|e| format!("could not run lake build {target}: {e}"))?;
        if status.success() {
            Ok(())
        } else {
            Err(format!("lake build {target} failed: {status}"))
        }
    });
    if let Err(message) = result {
        panic!("{message}");
    }
}

fn timeout_secs(suite: &Suite) -> Option<u64> {
    match suite.timeout {
        Timeout::None => None,
        Timeout::Fixed(secs) => Some(secs),
        Timeout::Env { var, default } => Some(match std::env::var(var) {
            Ok(text) => text
                .trim()
                .parse()
                .unwrap_or_else(|_| panic!("{var} is not a whole number of seconds: {text:?}")),
            Err(_) => default,
        }),
    }
}

fn temp_dir() -> PathBuf {
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let dir = std::env::temp_dir().join(format!(
        "omega_lean_mutant_{}_{}_{nanos}",
        std::process::id(),
        COUNTER.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    dir
}

/// Compiles `text` as a temporary file; the temporary directory is removed
/// whatever the result.
fn compile(suite: &Suite, text: &str) -> Compiled {
    let dir = temp_dir();
    let result = compile_in(suite, text, &dir);
    let _ = std::fs::remove_dir_all(&dir);
    match result {
        Ok(compiled) => compiled,
        Err(message) => panic!("{message}"),
    }
}

fn compile_in(suite: &Suite, text: &str, dir: &Path) -> Result<Compiled, String> {
    let root = codex_check_common::repo_root();
    let path = dir.join(suite.mutant_file);
    std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut child = Command::new("lean")
        .arg(&path)
        .current_dir(&root)
        .env("LEAN_PATH", root.join(".lake/build/lib/lean"))
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("could not run lean: {e}"))?;
    let mut stdout = child.stdout.take().expect("piped stdout");
    let mut stderr = child.stderr.take().expect("piped stderr");
    let out_reader = std::thread::spawn(move || {
        let mut bytes = Vec::new();
        let _ = stdout.read_to_end(&mut bytes);
        bytes
    });
    let err_reader = std::thread::spawn(move || {
        let mut bytes = Vec::new();
        let _ = stderr.read_to_end(&mut bytes);
        bytes
    });
    let limit = timeout_secs(suite);
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().map_err(|e| format!("waiting for lean: {e}"))? {
            break status;
        }
        if let Some(secs) = limit {
            if started.elapsed() >= Duration::from_secs(secs) {
                let _ = child.kill();
                let _ = child.wait();
                return Ok(Compiled::TimedOut(secs));
            }
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    let mut output = String::from_utf8_lossy(&out_reader.join().unwrap_or_default()).into_owned();
    output.push_str(&String::from_utf8_lossy(&err_reader.join().unwrap_or_default()));
    Ok(Compiled::Finished { success: status.success(), output })
}
