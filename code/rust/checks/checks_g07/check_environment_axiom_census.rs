//! Operational check: environment-wide axiom census over every Omega module root.
//! Port of the former `scripts/check_environment_axiom_census.py`.
//!
//! OPERATIONAL. This check runs a generated Lean 4.33 metaprogram over the compiled
//! environment and decides the result here. It makes no formal claim of its own.
//!
//! What is checked.
//! - The module list is every root of every `[[lean_lib]]` in lakefile.toml (a library
//!   with no roots contributes its own name), read by a small scanner of that table, not
//!   a TOML parser. An empty list, a list shorter than the lakefile's, or a module the
//!   Lean run does not report, is refused.
//! - A Lean file importing all those modules is written under .lake/ and run with
//!   `lake env lean`. Its run_cmd walks every constant the environment assigns to each
//!   module, records any `axiom` declared there, and calls Lean.collectAxioms on each.
//! - Per module, the allowed set is the axiom gate's set when the module is listed in
//!   `code/rust/src/checks/checks_g07/data/axiom_gate_policies.json` (extracted from MODULES
//!   of the former scripts/check_primitive_difference.py), and otherwise the Omega ceiling
//!   {propext, Quot.sound}. Classical.choice and sorryAx are never allowed.
//! - Refusals: CENSUS_EXIT_NONZERO, MODULE_LIST_EMPTY, MODULE_LIST_SHORT,
//!   MODULE_NOT_REPORTED, MODULE_HAS_NO_CONSTANTS, DECLARED_AXIOM, DISALLOWED_DEPENDENCY,
//!   MALFORMED_OUTPUT, BUILD_MISSING.
//!
//! Source: PFP@8050c66900899771766f33e8f5fdd200b7dd9120:lean4/AxiomCensus.lean (the getEnv
//! walk) and eis/antibodies/ab_empty_axiom_audit_cannot_pass.json (an audit checked
//! against a declared inventory, so an empty or shortened list cannot pass). Rebuilt for
//! Lean 4.33.0 with Omega's allowed sets; PFP's axiom_report.txt does not transfer.
//!
//! Limits: Lean 4.33's collectAxioms reads per-module axiom tables written into the
//! .olean files at build time, so the census trusts that build. A module whose source has
//! no declaration keyword has zero constants and is listed under empty_by_source, not
//! refused; a hollowed theorem module is caught instead by the receipt gate.
//!
//! The full run needs a built .lake (lake build). The tests check parsing and the
//! decision on recorded output; the Lean run is gated by OMEGA_TEST_AXIOM_CENSUS=1.
//!
//! AuthorityEffect: None; operational census.

use crate::pyjson::{obj, Style, J};
use codex_check_common::{read_json, repo_path, repo_root};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

pub const MARKER: &str = "OMEGA_AXIOM_CENSUS\t";
pub const CEILING: [&str; 2] = ["propext", "Quot.sound"];
pub const NEVER_ALLOWED: [&str; 2] = ["Classical.choice", "sorryAx"];
pub const CULPRITS_SHOWN: usize = 5;
pub const POLICY_FILE: &str = "code/rust/checks/checks_g07/data/axiom_gate_policies.json";
/// The name the reports give the gate's per-module policy (kept from the Python reports).
pub const GATE_POLICY: &str = "check_primitive_difference.MODULES";

pub const REFUSAL_CODES: [&str; 9] = [
    "CENSUS_EXIT_NONZERO",
    "MODULE_LIST_EMPTY",
    "MODULE_LIST_SHORT",
    "MODULE_NOT_REPORTED",
    "MODULE_HAS_NO_CONSTANTS",
    "DECLARED_AXIOM",
    "DISALLOWED_DEPENDENCY",
    "MALFORMED_OUTPUT",
    "BUILD_MISSING",
];

pub type Policies = BTreeMap<String, BTreeSet<String>>;

// ---------------------------------------------------------------- module list

/// One `[[lean_lib]]` table: its name, roots, and source directory, when given.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeanLib {
    pub name: Option<String>,
    pub roots: Option<Vec<String>>,
    pub src_dir: Option<String>,
}

fn quoted(s: &str) -> Vec<String> {
    // every "..." with at least one character between the quotes
    let mut out = Vec::new();
    let mut rest = s;
    while let Some(a) = rest.find('"') {
        let after = &rest[a + 1..];
        match after.find('"') {
            Some(0) => rest = after,
            Some(b) => {
                out.push(after[..b].to_string());
                rest = &after[b + 1..];
            }
            None => break,
        }
    }
    out
}

/// `[[lean_lib]]` name/roots/srcDir only, scanned from the lakefile text.
pub fn lean_libs(text: &str) -> Vec<LeanLib> {
    let mut libs = Vec::new();
    let mut block: Option<String> = None;
    let mut closed = false;
    let finish = |block: Option<String>, libs: &mut Vec<LeanLib>| {
        let Some(block) = block else { return };
        // comments removed, then `name = "..."` at a line start and `roots = [ ... ]`
        let clean: String = block.lines().map(|l| l.split('#').next().unwrap_or("")).collect::<Vec<_>>().join("\n");
        let mut name = None;
        let mut roots = None;
        let mut src_dir = None;
        let mut offset = 0;
        for line in clean.split('\n') {
            if src_dir.is_none() {
                if let Some(v) = line.trim_start().strip_prefix("srcDir").map(str::trim_start).and_then(|s| s.strip_prefix('=')) {
                    src_dir = quoted(v).into_iter().next();
                }
            }
            if name.is_none() {
                if let Some(v) = line.strip_prefix("name").map(str::trim_start).and_then(|s| s.strip_prefix('=')) {
                    let v = v.trim_start();
                    if v.starts_with('"') {
                        name = quoted(v).into_iter().next();
                    }
                }
            }
            if roots.is_none() {
                if let Some(v) = line.strip_prefix("roots").map(str::trim_start).and_then(|s| s.strip_prefix('=')) {
                    let from = offset + (line.len() - v.len());
                    let v = clean[from..].trim_start();
                    if let Some(body) = v.strip_prefix('[') {
                        if let Some(end) = body.find(']') {
                            roots = Some(quoted(&body[..end]));
                        }
                    }
                }
            }
            offset += line.len() + 1;
        }
        libs.push(LeanLib { name, roots, src_dir });
    };
    for line in text.lines() {
        if line.trim_end() == "[[lean_lib]]" {
            finish(block.take(), &mut libs);
            block = Some(String::new());
            closed = false;
        } else if let Some(b) = block.as_mut() {
            // the block ends at the next line that opens another table
            if line.starts_with('[') {
                closed = true;
            }
            if !closed {
                b.push_str(line);
                b.push('\n');
            }
        }
    }
    finish(block.take(), &mut libs);
    libs
}

/// The module roots named by a lakefile text, in order, without repeats.
pub fn modules_of_lakefile(text: &str) -> Result<Vec<String>, String> {
    let mut out: Vec<String> = Vec::new();
    for lib in lean_libs(text) {
        let roots = match lib.roots {
            Some(r) if !r.is_empty() => r,
            _ => vec![lib.name.ok_or("a [[lean_lib]] table has neither roots nor a name")?],
        };
        for r in roots {
            if !out.contains(&r) {
                out.push(r);
            }
        }
    }
    Ok(out)
}

pub fn lakefile_modules() -> Result<Vec<String>, String> {
    let path = repo_path("lakefile.toml");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    modules_of_lakefile(&text)
}

/// Resolve an explicitly listed module root through its library's source directory.
pub fn source_of_lakefile(text: &str, module: &str) -> Option<PathBuf> {
    for lib in lean_libs(text) {
        let roots = match lib.roots {
            Some(r) if !r.is_empty() => r,
            _ => lib.name.into_iter().collect(),
        };
        if roots.iter().any(|r| r == module) {
            let mut relative = String::new();
            let mut quoted = false;
            for character in module.chars() {
                match character {
                    '«' => quoted = true,
                    '»' => quoted = false,
                    '.' if !quoted => relative.push('/'),
                    character => relative.push(character),
                }
            }
            return Some(PathBuf::from(lib.src_dir.unwrap_or_else(|| ".".into()))
                .join(format!("{relative}.lean")));
        }
    }
    None
}

pub fn module_source(module: &str, root: &Path) -> Option<PathBuf> {
    let text = std::fs::read_to_string(root.join("lakefile.toml")).ok()?;
    source_of_lakefile(&text, module).map(|p| root.join(p))
}

/// Per-module allowed sets of the axiom gate, read from [`POLICY_FILE`].
pub fn gate_policies() -> Result<Policies, String> {
    let data = read_json(POLICY_FILE)?;
    let table = data["allowed_axioms"].as_object().ok_or(format!("{POLICY_FILE}: no allowed_axioms object"))?;
    let mut out = Policies::new();
    for (name, axioms) in table {
        let list = axioms.as_array().ok_or(format!("{POLICY_FILE}: {name} is not a list"))?;
        let set = list
            .iter()
            .map(|a| a.as_str().map(str::to_string).ok_or(format!("{POLICY_FILE}: {name} has a non-string axiom")))
            .collect::<Result<BTreeSet<_>, _>>()?;
        out.insert(name.clone(), set);
    }
    Ok(out)
}

/// The allowed axioms of a module and the name of the policy they come from.
pub fn allowed_for(module: &str, policies: &Policies) -> (BTreeSet<String>, &'static str) {
    match policies.get(module) {
        Some(set) => (set.iter().filter(|a| !NEVER_ALLOWED.contains(&a.as_str())).cloned().collect(), GATE_POLICY),
        None => (CEILING.iter().map(|s| s.to_string()).collect(), "ceiling"),
    }
}

// ---------------------------------------------------------------- Lean program

const LEAN_TEMPLATE: &str = r#"import Lean
@IMPORTS@

open Lean Elab Command in
run_cmd do
  let modules : List Name := [@NAMES@]
  let env ← getEnv
  for m in modules do
    match env.getModuleIdx? m with
    | none =>
      IO.println ("OMEGA_AXIOM_CENSUS" ++ "\t" ++ (Json.compress <| Json.mkObj [
        ("module", toJson m.toString), ("present", toJson false)]))
    | some idx =>
      let names := env.header.moduleData[idx.toNat]!.constNames
      let mut declared : Array String := #[]
      let mut theorems := 0
      let mut perAxiom : Std.HashMap String (Array String) := {}
      for n in names do
        let some ci := env.find? n | continue
        if ci matches .axiomInfo _ then declared := declared.push n.toString
        if ci matches .thmInfo _ then theorems := theorems + 1
        let axs ← liftCoreM (Lean.collectAxioms n)
        for a in axs do
          let key := a.toString
          let prev := perAxiom.getD key #[]
          perAxiom := perAxiom.insert key (if prev.size < @CULPRITS@ then prev.push n.toString else prev)
      let mut axiomRows : Array Json := #[]
      for (a, culprits) in perAxiom.toList do
        axiomRows := axiomRows.push (Json.mkObj [("axiom", toJson a), ("first_constants", toJson culprits)])
      IO.println ("OMEGA_AXIOM_CENSUS" ++ "\t" ++ (Json.compress <| Json.mkObj [
        ("module", toJson m.toString), ("present", toJson true),
        ("constants", toJson names.size), ("theorems", toJson theorems),
        ("declared_axioms", toJson declared), ("axioms", Json.arr axiomRows)]))
  IO.println ("OMEGA_AXIOM_CENSUS" ++ "\t" ++ (Json.compress <| Json.mkObj [("done", toJson modules.length)]))
"#;

/// The Lean census program for a module list.
pub fn render_lean(modules: &[String]) -> String {
    let imports: Vec<String> = modules.iter().map(|m| format!("import {m}")).collect();
    let names: Vec<String> = modules.iter().map(|m| format!("`{m}")).collect();
    LEAN_TEMPLATE
        .replace("@IMPORTS@", &imports.join("\n"))
        .replace("@NAMES@", &names.join(", "))
        .replace("@CULPRITS@", &CULPRITS_SHOWN.to_string())
}

// ---------------------------------------------------------------- decision

/// The census rows and the `done` marker of a Lean run's stdout.
pub fn parse_output(stdout: &str) -> Result<(Vec<Value>, Option<Value>), String> {
    let mut rows = Vec::new();
    let mut done = None;
    for line in stdout.lines() {
        let Some(body) = line.strip_prefix(MARKER) else { continue };
        let value: Value = serde_json::from_str(body).map_err(|e| e.to_string())?;
        let Some(map) = value.as_object() else {
            return Err("census row is not an object".to_string());
        };
        if let Some(d) = map.get("done") {
            done = Some(d.clone());
        } else {
            rows.push(value);
        }
    }
    Ok((rows, done))
}

const MODIFIERS: [&str; 5] = ["private", "protected", "noncomputable", "unsafe", "partial"];
const KEYWORDS: [&str; 11] =
    ["theorem", "lemma", "def", "abbrev", "structure", "inductive", "instance", "class", "axiom", "opaque", "example"];

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Does a declaration start at `s`: an optional `@[...]`, modifiers, then a declaration
/// keyword ending at a word boundary (leading whitespace already allowed by the caller)?
fn declaration_at(s: &str) -> bool {
    let mut s = s.trim_start();
    if s.starts_with("@[") {
        match s.find(']') {
            Some(end) => s = s[end + 1..].trim_start(),
            None => return false,
        }
    }
    loop {
        let stripped = MODIFIERS.iter().find_map(|m| {
            let rest = s.strip_prefix(m)?;
            let trimmed = rest.trim_start();
            (trimmed.len() < rest.len()).then_some(trimmed)
        });
        match stripped {
            Some(rest) => s = rest,
            None => break,
        }
    }
    KEYWORDS.iter().any(|k| s.strip_prefix(k).is_some_and(|rest| !rest.chars().next().is_some_and(is_word)))
}

/// Does a Lean source text have a declaration keyword at the start of some line?
pub fn text_declares(text: &str) -> bool {
    let mut start = 0;
    loop {
        if declaration_at(&text[start..]) {
            return true;
        }
        match text[start..].find('\n') {
            Some(i) => start += i + 1,
            None => return false,
        }
    }
}

/// True when the module's source has a declaration keyword (false for report-only files);
/// also true when the source file does not exist.
pub fn source_declares(module: &str, root: &Path) -> bool {
    let Some(path) = module_source(module, root) else { return true };
    match std::fs::read_to_string(&path) {
        Ok(text) => text_declares(&text),
        Err(_) => true,
    }
}

/// The summary of one admitted module row.
#[derive(Clone, Debug, PartialEq)]
pub struct ModuleSummary {
    pub module: String,
    pub constants: u64,
    pub theorems: J,
    pub axioms: Vec<String>,
    pub allowed: Vec<String>,
    pub policy: &'static str,
}

/// The decision on one recorded Lean run.
#[derive(Clone, Debug, Default)]
pub struct Decision {
    /// Refusal objects, each with a `code`.
    pub refusals: Vec<J>,
    pub modules: Vec<ModuleSummary>,
    /// Absent when the output could not be parsed or the build was missing.
    pub empty_by_source: Option<Vec<String>>,
}

fn refusal(code: &str, extra: Vec<(&str, J)>) -> J {
    let mut pairs = vec![("code", J::from(code))];
    pairs.extend(extra);
    obj(pairs)
}

fn strings(v: &[String]) -> J {
    J::Arr(v.iter().map(J::from).collect())
}

struct Row {
    constants: u64,
    theorems: J,
    declared: Vec<String>,
    /// (axiom, first_constants)
    axioms: Vec<(String, J)>,
}

fn well_formed(row: &Value) -> Option<Row> {
    let constants = row.get("constants")?.as_u64()?;
    let declared = row
        .get("declared_axioms")?
        .as_array()?
        .iter()
        .map(|a| a.as_str().map(str::to_string))
        .collect::<Option<Vec<_>>>()?;
    let mut axioms = Vec::new();
    for a in row.get("axioms")?.as_array()? {
        let a = a.as_object()?;
        let name = a.get("axiom")?.as_str()?.to_string();
        let first = match a.get("first_constants") {
            None => J::Arr(Vec::new()),
            Some(v) if v.is_array() => J::from(v),
            Some(_) => return None,
        };
        axioms.push((name, first));
    }
    let theorems = row.get("theorems").map(J::from).unwrap_or(J::Null);
    Some(Row { constants, theorems, declared, axioms })
}

/// Decide the census from one recorded Lean run. Pure; no I/O.
///
/// `declares` maps module -> whether its source declares anything; a module with zero
/// constants is refused only when it declares something (or when `declares` is None).
pub fn decide(
    expected: &[String],
    requested: &[String],
    returncode: i32,
    stdout: &str,
    policies: &Policies,
    declares: Option<&BTreeMap<String, bool>>,
) -> Decision {
    let mut refusals: Vec<J> = Vec::new();
    let mut empty_by_source: Vec<String> = Vec::new();
    if returncode != 0 {
        refusals.push(refusal("CENSUS_EXIT_NONZERO", vec![("returncode", J::from(returncode))]));
    }
    if requested.is_empty() {
        refusals.push(refusal("MODULE_LIST_EMPTY", vec![]));
    }
    let missing_req: Vec<String> = expected.iter().filter(|m| !requested.contains(m)).cloned().collect();
    if !requested.is_empty() && (requested.len() < expected.len() || !missing_req.is_empty()) {
        refusals.push(refusal(
            "MODULE_LIST_SHORT",
            vec![
                ("expected", J::from(expected.len())),
                ("requested", J::from(requested.len())),
                ("missing", strings(&missing_req[..missing_req.len().min(10)])),
            ],
        ));
    }
    let (rows, done) = match parse_output(stdout) {
        Ok(x) => x,
        Err(detail) => {
            refusals.push(refusal("MALFORMED_OUTPUT", vec![("detail", J::from(detail))]));
            return Decision { refusals, modules: Vec::new(), empty_by_source: None };
        }
    };
    let done_ok = done.as_ref().and_then(Value::as_u64) == Some(requested.len() as u64);
    if !requested.is_empty() && !done_ok {
        let shown = done.as_ref().map(Value::to_string).unwrap_or_else(|| "None".to_string());
        refusals.push(refusal("MALFORMED_OUTPUT", vec![("detail", J::from(format!("done marker {shown}")))]));
    }
    let mut by_module: BTreeMap<String, &Value> = BTreeMap::new();
    for row in &rows {
        match row.get("module").and_then(Value::as_str) {
            Some(name) if !by_module.contains_key(name) => {
                by_module.insert(name.to_string(), row);
            }
            _ => refusals.push(refusal("MALFORMED_OUTPUT", vec![("detail", J::from("duplicate or unnamed row"))])),
        }
    }
    let mut summary = Vec::new();
    for module in requested {
        let row = match by_module.get(module) {
            Some(row) if row.get("present") == Some(&Value::Bool(true)) => *row,
            _ => {
                refusals.push(refusal("MODULE_NOT_REPORTED", vec![("module", J::from(module))]));
                continue;
            }
        };
        let Some(row) = well_formed(row) else {
            refusals.push(refusal("MALFORMED_OUTPUT", vec![("module", J::from(module))]));
            continue;
        };
        if row.constants == 0 {
            if declares.is_some_and(|d| d.get(module) == Some(&false)) {
                empty_by_source.push(module.clone());
            } else {
                refusals.push(refusal("MODULE_HAS_NO_CONSTANTS", vec![("module", J::from(module))]));
            }
        }
        let (allowed, source) = allowed_for(module, policies);
        let allowed_sorted: Vec<String> = allowed.iter().cloned().collect();
        if !row.declared.is_empty() {
            refusals
                .push(refusal("DECLARED_AXIOM", vec![("module", J::from(module)), ("axioms", strings(&row.declared))]));
        }
        let mut used: Vec<String> = row.axioms.iter().map(|(a, _)| a.clone()).collect();
        used.sort();
        for (axiom, first) in &row.axioms {
            if !allowed.contains(axiom) && !row.declared.contains(axiom) {
                refusals.push(refusal(
                    "DISALLOWED_DEPENDENCY",
                    vec![
                        ("module", J::from(module)),
                        ("axiom", J::from(axiom)),
                        ("first_constants", first.clone()),
                        ("allowed", strings(&allowed_sorted)),
                        ("policy", J::from(source)),
                    ],
                ));
            }
        }
        summary.push(ModuleSummary {
            module: module.clone(),
            constants: row.constants,
            theorems: row.theorems,
            axioms: used,
            allowed: allowed_sorted,
            policy: source,
        });
    }
    Decision { refusals, modules: summary, empty_by_source: Some(empty_by_source) }
}

/// The distinct refusal codes of a list of refusals, sorted.
pub fn codes(refusals: &[J]) -> Vec<String> {
    let set: BTreeSet<String> = refusals
        .iter()
        .filter_map(|r| match r.get("code") {
            Some(J::Str(s)) => Some(s.clone()),
            _ => None,
        })
        .collect();
    set.into_iter().collect()
}

// ---------------------------------------------------------------- run

/// `lake`, or `$OMEGA_LEAN_BIN/lake` when that variable is set.
pub fn lake_bin() -> PathBuf {
    match std::env::var("OMEGA_LEAN_BIN") {
        Ok(tool) if !tool.is_empty() => Path::new(&tool).join("lake"),
        _ => PathBuf::from("lake"),
    }
}

/// One Lean run: (exit code, stdout, stderr, seconds).
pub fn run_census(modules: &[String]) -> Result<(i32, String, String, f64), String> {
    let root = repo_root();
    let lake_dir = root.join(".lake");
    std::fs::create_dir_all(&lake_dir).map_err(|e| format!("{}: {e}", lake_dir.display()))?;
    let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let tmp = lake_dir.join(format!("omega-census-{}-{}", std::process::id(), stamp));
    std::fs::create_dir(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))?;
    let path = tmp.join("EnvironmentAxiomCensus.lean");
    let result = (|| {
        std::fs::write(&path, render_lean(modules)).map_err(|e| format!("{}: {e}", path.display()))?;
        let start = Instant::now();
        let out = Command::new(lake_bin())
            .args(["env", "lean"])
            .arg(&path)
            .current_dir(&root)
            .output()
            .map_err(|e| format!("could not run {}: {e}", lake_bin().display()))?;
        Ok((
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            start.elapsed().as_secs_f64(),
        ))
    })();
    let _ = std::fs::remove_dir_all(&tmp);
    result
}

pub fn default_lib_dir() -> PathBuf {
    repo_path(".lake/build/lib/lean")
}

/// The modules with no `.olean` under the build's library directory.
pub fn build_missing(modules: &[String], lib: &Path) -> Vec<String> {
    modules.iter().filter(|module| {
        let path = codex_check_common::lean_module_components(module)
            .map(|parts| parts.join("/"))
            .unwrap_or_else(|| module.replace('.', "/"));
        !lib.join(format!("{path}.olean")).is_file()
    }).cloned().collect()
}

/// The BUILD_MISSING refusal `main` reports before any Lean run; empty when built.
pub fn build_refusals(modules: &[String], lib: &Path) -> Vec<J> {
    let missing = build_missing(modules, lib);
    if missing.is_empty() {
        return Vec::new();
    }
    vec![refusal(
        "BUILD_MISSING",
        vec![("modules", strings(&missing[..missing.len().min(10)])), ("count", J::from(missing.len()))],
    )]
}

const USAGE: &str = "usage: check_environment_axiom_census [-h] [--modules [MODULES ...]] [--report REPORT]";
const INDENT1: Style = Style { sort_keys: true, indent: Some(1), ensure_ascii: true };

struct Args {
    modules: Option<Vec<String>>,
    report: Option<PathBuf>,
}

fn parse_args(argv: &[String]) -> Result<Option<Args>, String> {
    let mut args = Args { modules: None, report: None };
    let mut i = 0;
    while i < argv.len() {
        let a = &argv[i];
        i += 1;
        if a == "-h" || a == "--help" {
            return Ok(None);
        } else if a == "--modules" {
            let list = args.modules.insert(Vec::new());
            while i < argv.len() && !argv[i].starts_with('-') {
                list.push(argv[i].clone());
                i += 1;
            }
        } else if let Some(v) = a.strip_prefix("--modules=") {
            args.modules = Some(vec![v.to_string()]);
        } else if a == "--report" {
            let v = argv.get(i).ok_or("argument --report: expected one argument")?;
            args.report = Some(PathBuf::from(v));
            i += 1;
        } else if let Some(v) = a.strip_prefix("--report=") {
            args.report = Some(PathBuf::from(v));
        } else {
            return Err(format!("unrecognized arguments: {a}"));
        }
    }
    Ok(Some(args))
}

fn run(args: Args) -> Result<i32, String> {
    let expected = lakefile_modules()?;
    let requested = args.modules.unwrap_or_else(|| expected.clone());
    let policies = gate_policies()?;
    let missing = build_refusals(&requested, &default_lib_dir());
    let mut extra: Vec<(&str, J)> = Vec::new();
    let decision = if !missing.is_empty() {
        Decision { refusals: missing, modules: Vec::new(), empty_by_source: None }
    } else {
        let (rc, out, err, secs) = run_census(&requested)?;
        let root = repo_root();
        let declares: BTreeMap<String, bool> =
            requested.iter().map(|m| (m.clone(), source_declares(m, &root))).collect();
        let d = decide(&expected, &requested, rc, &out, &policies, Some(&declares));
        extra.push(("seconds", J::from(secs.round() as i64)));
        if rc != 0 {
            let all: Vec<char> = format!("{out}{err}").chars().collect();
            let tail: String = all[all.len().saturating_sub(2000)..].iter().collect();
            extra.push(("stderr_tail", J::from(tail)));
        }
        d
    };
    let modules_j: Vec<J> = decision
        .modules
        .iter()
        .map(|m| {
            obj(vec![
                ("module", J::from(&m.module)),
                ("constants", J::from(m.constants)),
                ("theorems", m.theorems.clone()),
                ("axioms", strings(&m.axioms)),
                ("allowed", strings(&m.allowed)),
                ("policy", J::from(m.policy)),
            ])
        })
        .collect();
    let distinct: BTreeSet<String> = decision.modules.iter().flat_map(|m| m.axioms.iter().cloned()).collect();
    let mut summary: Vec<(&str, J)> = vec![("refusals", J::Arr(decision.refusals.clone()))];
    if let Some(e) = &decision.empty_by_source {
        summary.push(("empty_by_source", strings(e)));
    }
    summary.extend(extra);
    summary.extend([
        ("label", J::from("OPERATIONAL")),
        ("refusal_codes", strings(&codes(&decision.refusals))),
        ("modules_requested", J::from(requested.len())),
        ("modules_expected", J::from(expected.len())),
        ("constants_checked", J::from(decision.modules.iter().map(|m| m.constants).sum::<u64>())),
        ("distinct_axioms", strings(&distinct.into_iter().collect::<Vec<_>>())),
    ]);
    if let Some(path) = &args.report {
        let mut full = summary.clone();
        full.push(("modules", J::Arr(modules_j)));
        std::fs::write(path, obj(full).dumps(INDENT1) + "\n").map_err(|e| format!("{}: {e}", path.display()))?;
    }
    println!("{}", obj(summary).dumps(INDENT1));
    let refused = !decision.refusals.is_empty();
    println!("{}", if refused { "REFUSED" } else { "PASS" });
    Ok(i32::from(refused))
}

/// Run the census. Flags: `--modules [M ...]` overrides the module list (refused if
/// short); `--report PATH` writes the full JSON report. Exit 0 on PASS, 1 on REFUSED or
/// on an error before the decision, 2 on a usage error.
pub fn main(argv: &[String]) -> i32 {
    match parse_args(argv) {
        Ok(None) => {
            println!("{USAGE}\n\nOperational check: environment-wide axiom census over every Omega module root.");
            0
        }
        Err(e) => {
            eprintln!("{USAGE}\ncheck_environment_axiom_census: error: {e}");
            2
        }
        Ok(Some(args)) => match run(args) {
            Ok(code) => code,
            Err(e) => {
                eprintln!("check_environment_axiom_census: {e}");
                1
            }
        },
    }
}
