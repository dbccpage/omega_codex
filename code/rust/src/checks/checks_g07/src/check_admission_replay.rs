//! Build and verify the agreed admission-replay slice; emit a fresh, source-bound report.
//! Port of `scripts/check_admission_replay.py`.
//!
//! Steps, each of which must succeed:
//!  1. `lean --version` names 4.33.0 and `lean-toolchain` pins `leanprover/lean4:v4.33.0`.
//!  2. SHA-256 of every Lean source in the import closure of `AdmissionReplay` and of the
//!     files in [`EXTRA_SOURCES`]; the vendored files of the custody record
//!     ([`CUSTODY`]) have the recorded SHA-256 and the recorded git blob id (LF line ends).
//!  3. `lake build AdmissionReplay`.
//!  4. `lean4/AdmissionReplay.lean` has no `axiom`/`opaque` declaration and no `sorry` or
//!     `native_decide`; its theorem names are distinct; `#print axioms` of every theorem
//!     reports no axiom other than `propext` and `Quot.sound`.
//!  5. Six Lean controls: each baseline statement is decided by `decide`, and each mutant
//!     (the same statement with a changed conclusion) is rejected by Lean with a `decide` error.
//!  6. The checker runs the embedded Lean walk from a temporary file. Its JSON output is
//!     checked by the finite oracle `checks_g09::admission_replay_checks` (`verify_walk`,
//!     `mutation_controls`).
//!  7. No bound source changed while the check ran.
//!
//! Scope of a pass (also written into the report): the Omega Item4 replay adapter and finite
//! fixtures, not Rust driver refinement or endogenous continuation. Every Lean command has a
//! 60 second limit, so the library must already be built.
//!
//! Differences from the Python original: the three Python files it bound by hash
//! (`scripts/admission_replay_checks.py`, itself and its test) are replaced by their Rust
//! successors in [`EXTRA_SOURCES`], so `sources_sha256` of a new report has other keys than a
//! report recorded by the Python script.

use checks_g09::admission_replay_checks::{mutation_controls, verify_walk};
use checks_g09::pyjson::{dumps, parse, J};
use codex_check_common::{repo_root, sha256_hex};
use std::io::Read;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const CUSTODY: &str = "dag/derivations/06_wdp/route/evidence/2026-11-06-admission-replay-source-custody.json";
pub const ADAPTER: &str = "lean4/AdmissionReplay.lean";

/// A recognized boundary frame in the DER-33 presentation vocabulary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BoundaryReceipt {
    Mark,
}

impl BoundaryReceipt {
    pub fn literal(self) -> &'static str {
        match self {
            Self::Mark => "<>",
        }
    }
}

/// Read one supplied frame without normalization or framing inference.
pub fn receive_boundary_frame(frame: &[u8]) -> Option<BoundaryReceipt> {
    match frame {
        [0x3c, 0x3e] => Some(BoundaryReceipt::Mark),
        _ => None,
    }
}

/// Check a report over a supplied complete indexed carrier. Scope equality
/// checks the supplied identifiers; the caller supplies their binding.
pub fn licenses_indexed_occurrence(
    frame: &[u8],
    receipt_scope: u64,
    offered: Option<(u64, &[bool])>,
) -> bool {
    let Some((report_scope, report)) = offered else {
        return false;
    };
    receive_boundary_frame(frame).is_some()
        && receipt_scope == report_scope
        && matches!(report, [false, true] | [true, false])
}

const WALK_SOURCE: &str = r#"import AdmissionReplay
import Lean

open Lean OmegaCodex.MinimalSeparation OmegaCodex.AdmissionReplay
open WitnessedDifference.GenerativeHistoryCompression

def stateJson (s : Regime4) : Json := Json.mkObj [
  ("data", toJson s.data), ("forms", toJson s.forms),
  ("instances", toJson (s.insts.map fun (f, args) => (f, args))),
  ("requirements", toJson s.reqs)]

def itemJson : Item4 → Json
  | .newDatum => Json.mkObj [("kind", toJson "datum")]
  | .newForm k => Json.mkObj [("kind", toJson "form"), ("arity", toJson k)]
  | .newInst f args => Json.mkObj [("kind", toJson "instance"), ("form", toJson f), ("args", toJson args)]

def resultJson : Option Regime4 → Json
  | none => Json.null
  | some s => stateJson s

def separatedJson (s : Regime4) : Json := toJson <|
  (List.range s.data).flatMap fun x =>
    (List.range s.data).filterMap fun y =>
      if x < y && !(collapsed4Bool s x y) then some (x, y) else none

/-- Attempt log stops at first refusal, retaining the pre-attempt state. -/
def attemptLog (s : Regime4) : List Item4 → List Json
  | [] => []
  | e :: es =>
    let outcome := applyItem4 s e
    let row := Json.mkObj [("event", itemJson e), ("before", stateJson s),
      ("result", resultJson outcome), ("accepted", toJson outcome.isSome)]
    row :: (match outcome with | none => [] | some next => attemptLog next es)

def runJson (name : String) (s : Regime4) (es : List Item4) : Json :=
  let out := applyDelta4 s es
  Json.mkObj [("name", toJson name), ("initial", stateJson s),
    ("events", toJson (es.map itemJson)), ("result", resultJson out),
    ("wdp_replay", resultJson (replay applyItem4 es s)),
    ("rooted_replay", resultJson (replay presentedStep (.supply "<>" :: es.map PresentedEvent.move) s)),
    ("proposed_item_cost", toJson (eventCost (fun _ => 1) es)),
    ("proposed_arity_cost", toJson (eventCost arityPrice es)),
    ("attempts", toJson (attemptLog s es)),
    ("separated", match out with | none => Json.null | some next => separatedJson next)]

def prefixJson (reading : Reading) : Json := Json.mkObj [
  ("reading", toJson (match reading with | .L => "L" | .F => "F")),
  ("literal_supply", toJson "<>"),
  ("after_supply", resultJson (presentedStep emptyRegime (.supply "<>"))),
  ("data_trace", runJson "datum admissions" emptyRegime (dataPrefix reading)),
  ("supplied_requirement", toJson (match reading with | .L => (0, 1) | .F => (1, 2))),
  ("after_requirement", stateJson (match reading with | .L => R2L4 | .F => R2F4)),
  ("requirement_is_Item4_event", toJson false)]

def fixtures : List Json := [
  runJson "L-left" R2L4 (unaryResponse 0),
  runJson "L-right" R2L4 (unaryResponse 1),
  runJson "F-left" R2F4 (unaryResponse 1),
  runJson "F-right" R2F4 (unaryResponse 2),
  runJson "reversed" R2L4 [.newInst 0 [0], .newForm 1],
  runJson "zero-arity" R2L4 [.newForm 0],
  runJson "wrong-arity" U0_4 [.newInst 0 []],
  runJson "outside-carrier" U0_4 [.newInst 0 [2]],
  runJson "undeclared-form" U0_4 [.newInst 1 [0]],
  runJson "duplicate" R2L4 (unaryResponse 0 ++ [.newInst 0 [0]]),
  runJson "accepted-idle" U0_4 [.newInst 0 [0]],
  runJson "recollapse" R3_round1 [.newInst 0 [2]],
  runJson "fresh-preserves" R3_round1 (freshUnaryDelta4 R3_round1 1)]

def alphabet : List Item4 := [.newDatum, .newForm 0, .newForm 1, .newForm 2,
  .newInst 0 [], .newInst 0 [0], .newInst 0 [2], .newInst 1 [0]]

def boundedCases : List Json :=
  let words := [[]] ++ alphabet.map (fun x => [x]) ++
    alphabet.flatMap (fun x => alphabet.map fun y => [x, y])
  [emptyRegime, R2L4, R2F4, U0_4, R3_round1].flatMap fun s =>
    words.map (runJson "bounded" s)

def main : IO Unit := do
  IO.println (Json.mkObj [("prefixes", toJson [prefixJson .L, prefixJson .F]),
    ("fixtures", toJson fixtures), ("bounded", toJson boundedCases)]).compress
"#;
/// Files bound by hash besides the Lean import closure.
pub const EXTRA_SOURCES: [&str; 4] = [
    "lakefile.toml",
    "code/rust/src/checks/checks_g09/src/admission_replay_checks.rs",
    "code/rust/src/checks/checks_g07/src/check_admission_replay.rs",
    "code/rust/src/checks/checks_g07/tests/test_admission_replay.rs",
];
pub const SCOPE: &str = "Omega Item4 replay adapter and finite fixtures, not Rust driver refinement or endogenous continuation";
pub const ALLOWED_AXIOMS: [&str; 2] = ["propext", "Quot.sound"];
const LIMIT: Duration = Duration::from_secs(60);

/// name, baseline statement, mutant statement. Baseline and mutant differ only in the asserted
/// conclusion; the actual source functions run in Lean's kernel via decide.
pub const CONTROLS: [(&str, &str, &str); 6] = [
    (
        "event-order",
        "applyDelta4 R2L4 [.newForm 1, .newInst 0 [0]] = some U0_4",
        "applyDelta4 R2L4 [.newInst 0 [0], .newForm 1] = some U0_4",
    ),
    ("argument", "applyItem4 U0_4 (.newInst 0 [0]) = some U0_4", "applyItem4 U0_4 (.newInst 0 [2]) = some U0_4"),
    ("refusal", "applyItem4 R2L4 (.newForm 0) = none", "applyItem4 R2L4 (.newForm 0) = some R2L4"),
    (
        "occurrence-price",
        "eventCost (fun _ => 1) (unaryResponse 0 ++ [.newInst 0 [0]]) = 3",
        "eventCost (fun _ => 1) (unaryResponse 0 ++ [.newInst 0 [0]]) = 2",
    ),
    ("retained-distinction", "collapsed4Bool R3_round2_fresh 0 2 = false", "collapsed4Bool R3_round2_fresh 0 2 = true"),
    (
        "supply-is-not-admission",
        "presentedStep emptyRegime (.supply \"<>\") = some emptyRegime",
        "presentedStep emptyRegime (.supply \"<>\") = some \u{27e8}1, [], [], []\u{27e9}",
    ),
];

pub struct Ran {
    pub code: Option<i32>,
    pub stdout: String,
    pub stderr: String,
}

/// Run a command from the repository root with a 60 second limit; output must be UTF-8.
pub fn run(args: &[&str]) -> Result<Ran, String> {
    let mut child = Command::new(args[0])
        .args(&args[1..])
        .current_dir(repo_root())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run {}: {e}", args[0]))?;
    fn drain<R: Read + Send + 'static>(r: Option<R>) -> std::thread::JoinHandle<Vec<u8>> {
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            if let Some(mut r) = r {
                let _ = r.read_to_end(&mut buf);
            }
            buf
        })
    }
    let (out, err) = (drain(child.stdout.take()), drain(child.stderr.take()));
    let started = Instant::now();
    let status = loop {
        if let Some(s) = child.try_wait().map_err(|e| e.to_string())? {
            break s;
        }
        if started.elapsed() >= LIMIT {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("{} did not finish within {} seconds", args.join(" "), LIMIT.as_secs()));
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    let text = |h: std::thread::JoinHandle<Vec<u8>>| String::from_utf8(h.join().unwrap_or_default()).map_err(|e| format!("{}: output is not UTF-8: {e}", args[0]));
    Ok(Ran { code: status.code(), stdout: text(out)?, stderr: text(err)? })
}

fn successful(args: &[&str]) -> Result<String, String> {
    let r = run(args)?;
    require(r.code == Some(0), &format!("{}{}", r.stdout, r.stderr))?;
    Ok(r.stdout)
}

fn require(condition: bool, message: &str) -> Result<(), String> {
    if condition {
        Ok(())
    } else {
        Err(message.to_string())
    }
}

fn read(rel: &str) -> Result<Vec<u8>, String> {
    std::fs::read(repo_root().join(rel)).map_err(|e| format!("{rel}: {e}"))
}

/// SHA-1 as lower-case hex (used only for git blob ids of the custody record).
pub fn sha1_hex(data: &[u8]) -> String {
    let mut h: [u32; 5] = [0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0];
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&((data.len() as u64) * 8).to_be_bytes());
    for block in msg.chunks(64) {
        let mut w = [0u32; 80];
        for (i, word) in block.chunks(4).enumerate() {
            w[i] = u32::from_be_bytes([word[0], word[1], word[2], word[3]]);
        }
        for i in 16..80 {
            w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
        }
        let [mut a, mut b, mut c, mut d, mut e] = h;
        for (i, wi) in w.iter().enumerate() {
            let (f, k) = match i / 20 {
                0 => ((b & c) | (!b & d), 0x5A827999),
                1 => (b ^ c ^ d, 0x6ED9EBA1),
                2 => ((b & c) | (b & d) | (c & d), 0x8F1BBCDC),
                _ => (b ^ c ^ d, 0xCA62C1D6u32),
            };
            let t = a.rotate_left(5).wrapping_add(f).wrapping_add(e).wrapping_add(k).wrapping_add(*wi);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = t;
        }
        for (x, y) in h.iter_mut().zip([a, b, c, d, e]) {
            *x = x.wrapping_add(y);
        }
    }
    h.iter().map(|x| format!("{x:08x}")).collect()
}

/// The git blob id of `raw` after CRLF -> LF.
pub fn git_blob_lf(raw: &[u8]) -> String {
    let mut lf = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'\r' && raw.get(i + 1) == Some(&b'\n') {
            i += 1;
        }
        lf.push(raw[i]);
        i += 1;
    }
    let mut blob = format!("blob {}\0", lf.len()).into_bytes();
    blob.extend_from_slice(&lf);
    sha1_hex(&blob)
}

/// The modules named on lines that begin with `import` followed by white space.
pub fn imports(text: &str) -> Vec<String> {
    text.lines()
        .filter_map(|line| line.strip_prefix("import"))
        .filter(|rest| rest.starts_with(char::is_whitespace))
        .flat_map(|rest| rest.split_whitespace().map(str::to_string).collect::<Vec<_>>())
        .collect()
}

/// (path, SHA-256) of the Lean source of `module` and of every module it imports,
/// transitively, in order of first visit. A module without a source under lean4/ is an error.
pub fn source_closure(module: &str) -> Result<Vec<(String, String)>, String> {
    fn visit(name: &str, found: &mut Vec<(String, String)>) -> Result<(), String> {
        let rel = format!("lean4/{}.lean", name.replace('.', "/"));
        if found.iter().any(|(r, _)| *r == rel) {
            return Ok(());
        }
        let raw = read(&rel)?;
        found.push((rel.clone(), sha256_hex(&raw)));
        let text = String::from_utf8(raw).map_err(|e| format!("{rel}: {e}"))?;
        for dependency in imports(&text) {
            visit(&dependency, found)?;
        }
        Ok(())
    }
    let mut found = Vec::new();
    visit(module, &mut found)?;
    Ok(found)
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn has_word(text: &str, word: &str) -> bool {
    text.match_indices(word).any(|(i, _)| {
        !text[..i].chars().next_back().map_or(false, is_word) && !text[i + word.len()..].chars().next().map_or(false, is_word)
    })
}

/// Whether the source declares an `axiom` or `opaque` at the start of a line (after optional
/// white space) or mentions `sorry` or `native_decide` as a word anywhere, comments included.
pub fn has_unverified_declaration(source: &str) -> bool {
    let declares = source.split('\n').enumerate().any(|(i, line)| {
        let last = i + 1 == source.split('\n').count();
        ["axiom", "opaque"].iter().any(|kw| match line.trim_start().strip_prefix(kw) {
            Some("") => !last,
            Some(rest) => rest.starts_with(char::is_whitespace),
            None => false,
        })
    });
    declares || has_word(source, "sorry") || has_word(source, "native_decide")
}

/// Names of the theorems declared at the start of a line (`theorem <name>`).
pub fn theorem_names(source: &str) -> Vec<String> {
    source
        .lines()
        .filter_map(|line| line.strip_prefix("theorem"))
        .filter(|rest| rest.starts_with(char::is_whitespace))
        .map(|rest| rest.trim_start().chars().take_while(|c| is_word(*c)).collect::<String>())
        .filter(|name| !name.is_empty())
        .collect()
}

/// The axioms `#print axioms` reported for `name` in `output`: `Some(vec![])` for "does not
/// depend on any axioms", the listed names otherwise, `None` when there is no report.
pub fn census_axioms(output: &str, name: &str) -> Option<Vec<String>> {
    let head = format!("'OmegaCodex.AdmissionReplay.{name}' ");
    for (i, _) in output.match_indices(&head) {
        let rest = &output[i + head.len()..];
        if rest.starts_with("does not depend on any axioms") {
            return Some(Vec::new());
        }
        if let Some(list) = rest.strip_prefix("depends on axioms: [") {
            if let Some(end) = list.find(']') {
                return Some(list[..end].split(',').map(|a| a.trim().to_string()).collect());
            }
        }
    }
    None
}

struct Temp(std::path::PathBuf);
impl Temp {
    fn new() -> Result<Temp, String> {
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let dir = std::env::temp_dir().join(format!("omega-admission-replay-{}-{nanos}", std::process::id()));
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        Ok(Temp(dir))
    }
    fn write(&self, name: &str, text: &str) -> Result<String, String> {
        let path = self.0.join(name);
        std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(path.to_string_lossy().into_owned())
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Materialize the source-bound driver for the lifetime of the Lean process.
pub fn run_walk() -> Result<String, String> {
    run_lean_driver(WALK_SOURCE)
}

pub fn run_lean_driver(source: &str) -> Result<String, String> {
    let temp = Temp::new()?;
    let walk = temp.write("AdmissionReplayWalk.lean", source)?;
    successful(&["lake", "env", "lean", "--run", &walk])
}

fn pairs(items: &[(String, String)]) -> J {
    J::Obj(items.iter().map(|(k, v)| (k.clone(), J::str(v))).collect())
}

/// Run the whole check. Returns the report and the raw walk output.
pub fn check() -> Result<(J, String), String> {
    let version = successful(&["lean", "--version"])?.trim().to_string();
    require(version.contains("version 4.33.0,"), "Wrong Lean version")?;
    let toolchain = String::from_utf8(read("lean-toolchain")?).map_err(|e| e.to_string())?;
    require(toolchain.trim() == "leanprover/lean4:v4.33.0", "Toolchain drift")?;
    let mut sources = source_closure("AdmissionReplay")?;
    for rel in EXTRA_SOURCES {
        let digest = sha256_hex(&read(rel)?);
        match sources.iter_mut().find(|(r, _)| r == rel) {
            Some(entry) => entry.1 = digest,
            None => sources.push((rel.to_string(), digest)),
        }
    }
    let custody_text = String::from_utf8(read(CUSTODY)?).map_err(|e| e.to_string())?;
    let custody = parse(&custody_text).map_err(|e| format!("{CUSTODY}: {e}"))?;
    for entry in custody.as_arr().ok_or(format!("{CUSTODY}: not a list"))? {
        let field = |k: &str| entry.get(k).and_then(|v| v.as_str()).ok_or(format!("{CUSTODY}: entry without {k}"));
        let destination = field("destination")?;
        let bound = sources.iter().find(|(r, _)| r == destination).ok_or(format!("{destination} is not among the bound sources"))?;
        require(bound.1 == field("sha256")?, "Vendor source changed")?;
        require(git_blob_lf(&read(destination)?) == field("git_blob_lf")?, "Pinned source blob differs")?;
    }
    successful(&["lake", "build", "AdmissionReplay"])?;
    let source = String::from_utf8(read(ADAPTER)?).map_err(|e| e.to_string())?;
    require(!has_unverified_declaration(&source), "Unverified declaration in adapter")?;
    let names = theorem_names(&source);
    let distinct: std::collections::BTreeSet<&String> = names.iter().collect();
    require(!names.is_empty() && distinct.len() == names.len(), "Theorem inventory")?;

    let temp = Temp::new()?;
    let prints: Vec<String> = names.iter().map(|n| format!("#print axioms OmegaCodex.AdmissionReplay.{n}")).collect();
    let census = temp.write("Census.lean", &format!("import AdmissionReplay\n{}", prints.join("\n")))?;
    let output = successful(&["lake", "env", "lean", &census])?;
    let mut dependencies = Vec::new();
    for name in &names {
        let axioms = census_axioms(&output, name).ok_or(format!("Missing census: {name}"))?;
        require(axioms.iter().all(|a| ALLOWED_AXIOMS.contains(&a.as_str())), &format!("Unexpected axiom: {name}"))?;
        dependencies.push((name.clone(), J::Arr(axioms.iter().map(|a| J::str(a)).collect())));
    }

    let header = "import AdmissionReplay\nopen OmegaCodex.MinimalSeparation OmegaCodex.AdmissionReplay\n";
    let examples: Vec<String> = CONTROLS.iter().map(|(_, b, _)| format!("example : {b} := by decide")).collect();
    let baseline = temp.write("Baseline.lean", &format!("{header}{}", examples.join("\n")))?;
    successful(&["lake", "env", "lean", &baseline])?;
    let mut kernel_controls = Vec::new();
    for (name, _, mutant) in CONTROLS {
        let path = temp.write(&format!("{name}.lean"), &format!("{header}example : {mutant} := by decide\n"))?;
        let result = run(&["lake", "env", "lean", &path])?;
        require(
            result.code != Some(0) && result.stdout.contains("decide") && result.stdout.contains("error:"),
            &format!("Mutation survived or failed inconclusively: {name}\n{}{}", result.stdout, result.stderr),
        )?;
        let code = result.code.map_or(J::Null, |c| J::int(i64::from(c)));
        kernel_controls.push((name.to_string(), J::obj(vec![("rejected", J::Bool(true)), ("exit_code", code), ("diagnostic", J::str(result.stdout.trim()))])));
    }
    drop(temp);

    let walk_raw = run_walk()?;
    let walk = parse(&walk_raw).map_err(|e| format!("walk output is not JSON: {e}"))?;
    let finite = verify_walk(&walk).map_err(|e| e.to_string())?;
    let mutations = mutation_controls(&walk).map_err(|e| e.to_string())?;
    for (rel, expected) in &sources {
        require(&sha256_hex(&read(rel)?) == expected, &format!("Source changed during check: {rel}"))?;
    }
    let report = J::obj(vec![
        ("scope", J::str(SCOPE)),
        ("lean_version", J::str(&version)),
        ("sources_sha256", pairs(&sources)),
        ("theorems_checked", J::int(names.len() as i64)),
        ("axiom_dependencies", J::Obj(dependencies)),
        ("finite", finite),
        ("claim_mutations", mutations),
        ("lean_negative_controls", J::Obj(kernel_controls)),
        ("walk_sha256", J::str(&sha256_hex(walk_raw.as_bytes()))),
    ]);
    Ok((report, walk_raw))
}

fn len(v: Option<&J>) -> i64 {
    match v {
        Some(J::Obj(o)) => o.len() as i64,
        Some(J::Arr(a)) => a.len() as i64,
        _ => 0,
    }
}

/// `check_admission_replay [--report PATH] [--walk PATH]`. Exit codes: 0 every step succeeded
/// (a summary is printed), 1 a step failed (the reason is on stderr), 2 usage error.
pub fn main(args: &[String]) -> i32 {
    let (mut report_path, mut walk_path) = (None, None);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let slot = match a.as_str() {
            "--report" => &mut report_path,
            "--walk" => &mut walk_path,
            _ => {
                eprintln!("usage: check_admission_replay [--report REPORT] [--walk WALK]");
                return 2;
            }
        };
        match it.next() {
            Some(v) => *slot = Some(v.clone()),
            None => {
                eprintln!("usage: check_admission_replay [--report REPORT] [--walk WALK]");
                return 2;
            }
        }
    }
    let (report, walk) = match check() {
        Ok(x) => x,
        Err(e) => {
            eprintln!("check_admission_replay: {e}");
            return 1;
        }
    };
    let write = |path: &Option<String>, text: String| match path {
        Some(p) => std::fs::write(Path::new(p), text).map_err(|e| format!("{p}: {e}")),
        None => Ok(()),
    };
    if let Err(e) = write(&report_path, dumps(&report, Some(2), true) + "\n").and_then(|_| write(&walk_path, walk)) {
        eprintln!("check_admission_replay: {e}");
        return 1;
    }
    let summary = J::obj(vec![
        ("theorems_checked", report.get("theorems_checked").cloned().unwrap_or(J::Null)),
        ("finite", report.get("finite").cloned().unwrap_or(J::Null)),
        ("claim_mutations_rejected", J::int(len(report.get("claim_mutations")))),
        ("lean_negative_controls_rejected", J::int(len(report.get("lean_negative_controls")))),
    ]);
    println!("{}", dumps(&summary, Some(2), true));
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha1_known_vectors_and_blob_id() {
        assert_eq!(sha1_hex(b"abc"), "a9993e364706816aba3e25717850c26c9cd0d89d");
        assert_eq!(sha1_hex(b""), "da39a3ee5e6b4b0d3255bfef95601890afd80709");
        // `git hash-object` of a file holding "hello\n"; CRLF input gives the same id
        assert_eq!(git_blob_lf(b"hello\n"), "ce013625030ba8dba906f756967f9e9ca394464a");
        assert_eq!(git_blob_lf(b"hello\r\n"), "ce013625030ba8dba906f756967f9e9ca394464a");
    }

    #[test]
    fn source_scans() {
        let src = "import A B\nimportant\ntheorem foo_1 (x : Nat) : x = x := rfl\n  theorem indented : True := trivial\ntheorem bar' : True := trivial\n";
        assert_eq!(imports(src), ["A", "B"]);
        assert_eq!(theorem_names(src), ["foo_1", "bar"]);
        assert!(!has_unverified_declaration(src));
        assert!(has_unverified_declaration("  axiom choice : True\n"));
        assert!(has_unverified_declaration("theorem t : True := by sorry\n"));
        assert!(has_unverified_declaration("example : True := by native_decide"));
        assert!(!has_unverified_declaration("-- axiomatic remarks, not_sorry, opaqueness\n"));
    }

    #[test]
    fn census_report_is_read_per_theorem() {
        let out = "'OmegaCodex.AdmissionReplay.a' does not depend on any axioms\n'OmegaCodex.AdmissionReplay.b' depends on axioms: [propext, Quot.sound]\n";
        assert_eq!(census_axioms(out, "a"), Some(vec![]));
        assert_eq!(census_axioms(out, "b"), Some(vec!["propext".to_string(), "Quot.sound".to_string()]));
        assert_eq!(census_axioms(out, "c"), None);
    }

    #[test]
    fn custody_record_matches_the_vendored_sources() {
        let custody = parse(&String::from_utf8(read(CUSTODY).unwrap()).unwrap()).unwrap();
        let entries = custody.as_arr().unwrap();
        assert!(!entries.is_empty());
        for entry in entries {
            let raw = read(entry.get("destination").unwrap().as_str().unwrap()).unwrap();
            assert_eq!(Some(sha256_hex(&raw).as_str()), entry.get("sha256").unwrap().as_str());
            assert_eq!(Some(git_blob_lf(&raw).as_str()), entry.get("git_blob_lf").unwrap().as_str());
        }
    }
}
