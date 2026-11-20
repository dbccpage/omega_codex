//! Statement mutations of ShadowPhaseBlindDescent that must fail to compile.
//!
//! Each mutation changes a fixture value, a theorem statement or a hypothesis so that the
//! statement becomes false. A mutation that still compiles means the theorem did not carry
//! the content it claims. The mutations and refutations are data in
//! data/shadow_phase_blind_descent_mutations.json.
//!
//! The module imports ClassicalCorner; each copy is written to a temporary directory and
//! compiled with `lake env lean` from the repository root, so the module itself need not be
//! a build root and no file of the repository is changed.
//!
//! Every mutation names the declaration where the first compile error must land, and how
//! its falsity is shown:
//! * "decide": the first error is a `decide` failure in that declaration, so the kernel
//!   evaluated the mutated finite statement to false.
//! * "refute": the refutation of the same label is `example (H : <mutated statement,
//!   quantified>) : False` with a counterexample from a fixture; all refutations are
//!   appended to the unmutated module and must compile with no `sorry`. This shows the
//!   mutated statement is false, independently of why the mutated script stops.
//!
//! Gate: the tests that compile Lean run only with OMEGA_TEST_LEAN_MUTATIONS=1 and otherwise
//! print a line starting with SKIPPED and return. The 42-mutant test is also `#[ignore]`
//! (it takes several minutes): run it with `-- --ignored`. The two tests that only read the
//! data and the source are not gated.

use checks_g03::pyjson::J;
use checks_g03::source::Source;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

const DATA: &str = include_str!("../data/shadow_phase_blind_descent_mutations.json");
const GATE: &str = "OMEGA_TEST_LEAN_MUTATIONS";
const TIMEOUT: Duration = Duration::from_secs(900);

struct Mutation {
    label: String,
    old: String,
    new: String,
    declaration: String,
    kind: String,
}

struct Data {
    source: String,
    mutations: Vec<Mutation>,
    refutations: Vec<(String, String)>,
}

fn data() -> Data {
    let j = J::parse(DATA).unwrap();
    let s = |v: &J, k: &str| v.g(k).as_str().unwrap_or_else(|| panic!("no {k}")).to_string();
    Data {
        source: s(&j, "source"),
        mutations: j
            .g("mutations")
            .items()
            .iter()
            .map(|m| Mutation { label: s(m, "label"), old: s(m, "old"), new: s(m, "new"), declaration: s(m, "declaration"), kind: s(m, "kind") })
            .collect(),
        refutations: j.g("refutations").items().iter().map(|r| (s(r, "label"), s(r, "lean"))).collect(),
    }
}

fn original(d: &Data) -> String {
    Source::repo().read_text(&d.source).unwrap()
}

/// False (after printing why) unless the gate variable is "1".
fn gate_open(test: &str) -> bool {
    if std::env::var(GATE).as_deref() == Ok("1") {
        return true;
    }
    println!("SKIPPED: {test}: set {GATE}=1 to compile real Lean mutations");
    false
}

const DECL_KEYWORDS: [&str; 7] = ["theorem", "def", "abbrev", "example", "instance", "structure", "@[reducible] def"];

/// Name of the declaration that contains 1-based line `line_no`: the token after the
/// keyword of the nearest line at or above it that starts with a declaration keyword
/// followed by a blank.
fn declaration_at(text: &str, line_no: usize) -> Option<String> {
    let lines: Vec<&str> = text.lines().collect();
    for i in (0..line_no.min(lines.len())).rev() {
        for kw in DECL_KEYWORDS {
            if let Some(rest) = lines[i].strip_prefix(kw) {
                if rest.starts_with(char::is_whitespace) {
                    return Some(rest.split_whitespace().next().unwrap_or("").to_string());
                }
            }
        }
    }
    None
}

/// The line number of the first `:<line>:<col>: error` in the compiler output, and the line.
fn first_error(output: &str) -> Option<(usize, &str)> {
    // the digits that end `text`, and what precedes them
    fn trailing_digits(text: &str) -> (&str, &str) {
        let cut = text.trim_end_matches(|c: char| c.is_ascii_digit()).len();
        (&text[..cut], &text[cut..])
    }
    for line in output.lines() {
        for (k, _) in line.match_indices(": error") {
            let (before_col, col) = trailing_digits(&line[..k]);
            let Some(before_colon) = before_col.strip_suffix(':') else { continue };
            let (before_row, row) = trailing_digits(before_colon);
            if !col.is_empty() && !row.is_empty() && before_row.ends_with(':') {
                return Some((row.parse().ok()?, line));
            }
        }
    }
    None
}

struct Compiled {
    status: Option<i32>,
    output: String,
}

fn compile(text: &str) -> Compiled {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "checks_g03_shadow_{}_{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("ShadowPhaseBlindDescentMutant.lean");
    std::fs::write(&path, text).unwrap();
    let out_path = dir.join("output.txt");
    let out_file = std::fs::File::create(&out_path).unwrap();
    let spawned = Command::new("lake")
        .args(["env", "lean"])
        .arg(&path)
        .current_dir(Source::repo().root())
        .stdin(Stdio::null())
        .stdout(out_file.try_clone().unwrap())
        .stderr(out_file)
        .spawn();
    let status = match spawned {
        Ok(mut child) => {
            let start = Instant::now();
            loop {
                match child.try_wait().unwrap() {
                    Some(status) => break status.code(),
                    None if start.elapsed() > TIMEOUT => {
                        let _ = child.kill();
                        let _ = child.wait();
                        break None;
                    }
                    None => std::thread::sleep(Duration::from_millis(100)),
                }
            }
        }
        Err(e) => panic!("cannot start `lake env lean`: {e}"),
    };
    let output = String::from_utf8_lossy(&std::fs::read(&out_path).unwrap_or_default()).into_owned();
    let _ = std::fs::remove_dir_all(&dir);
    Compiled { status, output }
}

#[test]
fn every_refute_mutation_has_a_refutation() {
    let d = data();
    assert_eq!((d.mutations.len(), d.refutations.len()), (42, 31));
    for m in &d.mutations {
        assert!(m.kind == "decide" || m.kind == "refute", "{}", m.label);
        let has = d.refutations.iter().any(|(label, _)| *label == m.label);
        assert_eq!(m.kind == "refute", has, "{}", m.label);
    }
    for (label, _) in &d.refutations {
        assert!(d.mutations.iter().any(|m| m.label == *label), "refutation {label} has no mutation");
    }
}

#[test]
fn every_mutation_applies_once_inside_its_declaration() {
    // the text each mutation replaces occurs exactly once in the source, and the place where
    // it is replaced lies in the declaration that the first error is expected in (for
    // M34, M35, M39 and the like the edit is in the statement of that declaration)
    let d = data();
    let source = original(&d);
    assert_eq!(source.matches("end WitnessedDifference.ShadowPhaseBlindDescent").count(), 1);
    for m in &d.mutations {
        assert_eq!(source.matches(m.old.as_str()).count(), 1, "{}", m.label);
        assert_ne!(m.old, m.new, "{}", m.label);
        let at = source.find(m.old.as_str()).unwrap();
        let line_no = source[..at].matches('\n').count() + 1;
        let last_line = line_no + m.old.trim_end_matches('\n').matches('\n').count();
        let (first, last) = (declaration_at(&source, line_no), declaration_at(&source, last_line));
        let expected = Some(m.declaration.clone());
        assert!(first == expected || last == expected, "{}: edit lies in {first:?}..{last:?}, expected {expected:?}", m.label);
    }
}

#[test]
fn original_compiles() {
    if !gate_open("original_compiles") {
        return;
    }
    let result = compile(&original(&data()));
    assert_eq!(result.status, Some(0), "{}", result.output);
}

#[test]
fn refutations_compile() {
    if !gate_open("refutations_compile") {
        return;
    }
    let d = data();
    let source = original(&d);
    let marker = "end WitnessedDifference.ShadowPhaseBlindDescent";
    assert_eq!(source.matches(marker).count(), 1);
    let block: Vec<&str> = d.refutations.iter().map(|(_, lean)| lean.as_str()).collect();
    let result = compile(&source.replacen(marker, &format!("{}\n{marker}", block.join("\n")), 1));
    assert_eq!(result.status, Some(0), "{}", result.output);
    assert!(!result.output.contains("sorry"), "{}", result.output);
    assert!(!result.output.contains("error"), "{}", result.output);
}

#[test]
#[ignore = "compiles 42 Lean mutants (several minutes); needs OMEGA_TEST_LEAN_MUTATIONS=1"]
fn mutations_fail_at_the_mutated_statement() {
    if !gate_open("mutations_fail_at_the_mutated_statement") {
        return;
    }
    let d = data();
    let source = original(&d);
    for m in &d.mutations {
        assert_eq!(source.matches(m.old.as_str()).count(), 1, "{}", m.label);
    }
    let texts: Vec<String> = d.mutations.iter().map(|m| source.replacen(m.old.as_str(), &m.new, 1)).collect();
    let results: Mutex<Vec<Option<Compiled>>> = Mutex::new((0..texts.len()).map(|_| None).collect());
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| loop {
                let k = next.fetch_add(1, Ordering::SeqCst);
                if k >= texts.len() {
                    break;
                }
                let compiled = compile(&texts[k]);
                results.lock().unwrap()[k] = Some(compiled);
            });
        }
    });
    let results = results.into_inner().unwrap();
    let mut failures = Vec::new();
    for ((m, text), result) in d.mutations.iter().zip(&texts).zip(results) {
        let result = result.expect("every mutant was compiled");
        if result.status == Some(0) {
            failures.push(format!("{} still compiles", m.label));
            continue;
        }
        let Some((line_no, line)) = first_error(&result.output) else {
            failures.push(format!("{}: no error line in the output: {}", m.label, result.output));
            continue;
        };
        let landed = declaration_at(text, line_no);
        if landed.as_deref() != Some(m.declaration.as_str()) {
            failures.push(format!("{}: first error in {landed:?}, expected {}: {line}", m.label, m.declaration));
        }
        if m.kind == "decide" && !line.contains("`decide` proved that the proposition") {
            failures.push(format!("{}: the first error is not a decide failure: {line}", m.label));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn error_line_and_declaration_readers() {
    let out = "warning: x\nC:\\tmp\\M.lean:12:4: error: unsolved goals\nM.lean:30:0: error: other";
    assert_eq!(first_error(out).map(|(n, _)| n), Some(12));
    assert_eq!(first_error("no trouble: errors 0"), None);
    let text = "def a : Nat := 1\n\ntheorem b :\n    a = 1 := by\n  decide\n@[reducible] def c := 2\nstructureless\n";
    assert_eq!(declaration_at(text, 1).as_deref(), Some("a"));
    assert_eq!(declaration_at(text, 5).as_deref(), Some("b"));
    assert_eq!(declaration_at(text, 7).as_deref(), Some("c"));
    assert_eq!(declaration_at("-- nothing\n", 1), None);
}
