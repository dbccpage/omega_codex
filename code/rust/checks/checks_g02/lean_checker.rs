//! Build one scoped Lean module and census every theorem's axiom dependencies.
//!
//! The module table (namespace prefix, allowed axioms, expected direct imports, receipt
//! path) is data: `docs/lean_receipt_modules.json`.
//!
//! [`check`] checks the current compiled Lean module by importing it into an independent,
//! nonce-tagged census file. It enumerates theorem constants from Lean's environment,
//! compares declared source names with the environment, and checks theorem and auxiliary
//! axiom dependencies. [`verify_receipt`] compares the result with a reviewed receipt.
//! A matching receipt binds source bytes, import closure, theorem names and dependency
//! sets; it does not establish that a changed statement preserves its former strength.

use crate::pyjson::J;
use crate::tempdir::TempDir;
use codex_check_common::{recorded_lean_path, sha256_hex};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

/// Where the module table lives, relative to the repository root.
pub const MODULE_TABLE: &str = "dag/derivations/integration/verification/lean_receipt_modules.json";
const PINNED_TOOLCHAIN: &str = "leanprover/lean4:v4.33.0";
const PINNED_VERSION: &str = "4.33.0";
const SCOPE: &str = "Lean core module and theorem dependency census; no legacy project build, physical execution, or global minimality claim.";

/// One scoped module of the census.
#[derive(Clone, Debug, PartialEq)]
pub struct ModuleConfig {
    pub module: String,
    /// Former command-line names for this active source owner.
    pub aliases: Vec<String>,
    /// Historical module-table field, retained for compatibility; Lean resolves theorem names.
    pub namespace: String,
    pub allowed_axioms: BTreeSet<String>,
    /// Expected direct imports, in source order.
    pub imports: Vec<String>,
    /// Reviewed receipt, relative to the repository root.
    pub receipt: String,
    /// A self-contained proof with only Lean toolchain imports.
    pub standalone: bool,
    /// Optional Lake configuration next to the receipt, for proofs with archived imports.
    pub scoped_lakefile: Option<String>,
    /// Explicit physical imports when a scoped project and an older edition use the same module name.
    pub scoped_import_sources: BTreeMap<String, String>,
}

/// Parse a module table (the JSON text of `docs/lean_receipt_modules.json`).
pub fn parse_modules(table: &Value) -> Result<Vec<ModuleConfig>, String> {
    let entries = table["modules"].as_array().ok_or("module table has no `modules` array")?;
    let strings = |v: &Value, what: &str| -> Result<Vec<String>, String> {
        v.as_array()
            .ok_or_else(|| format!("module table: {what} is not an array"))?
            .iter()
            .map(|x| x.as_str().map(str::to_string).ok_or_else(|| format!("module table: {what} entry is not a string")))
            .collect()
    };
    let mut out = Vec::with_capacity(entries.len());
    let mut seen = BTreeSet::new();
    let mut used_aliases = BTreeSet::new();
    for e in entries {
        let text = |key: &str| -> Result<String, String> {
            e[key].as_str().map(str::to_string).ok_or_else(|| format!("module table: missing string `{key}`"))
        };
        let module = text("module")?;
        if !seen.insert(module.clone()) {
            return Err(format!("module table: duplicate module {module}"));
        }
        let aliases = e.get("aliases").map(|a| strings(a, "aliases")).transpose()?.unwrap_or_default();
        for name in &aliases {
            if codex_check_common::lean_module_components(name).is_none() || !used_aliases.insert(name.clone()) {
                return Err(format!("module table: invalid or ambiguous alias {name}"));
            }
        }
        let axioms = strings(&e["allowed_axioms"], "allowed_axioms")?;
        let allowed_axioms: BTreeSet<String> = axioms.iter().cloned().collect();
        if allowed_axioms.len() != axioms.len() {
            return Err(format!("module table: duplicate axiom for {module}"));
        }
        let standalone = match e.get("standalone") {
            None => false,
            Some(Value::Bool(standalone)) => *standalone,
            Some(_) => return Err(format!("module table: {module} standalone flag must be Boolean")),
        };
        let receipt = text("receipt")?;
        let scoped_lakefile = match e.get("scoped_project") {
            None | Some(Value::Bool(false)) => None,
            Some(Value::Bool(true)) if !standalone => {
                Some(Path::new(&receipt).with_file_name("lakefile.toml").to_string_lossy().replace('\\', "/"))
            }
            _ => return Err(format!("module table: {module} expects a Boolean scoped_project on a Lake module")),
        };
        let scoped_import_sources = match e.get("scoped_import_sources") {
            None => BTreeMap::new(),
            Some(Value::Object(paths)) if scoped_lakefile.is_some() => {
                let mut sources = BTreeMap::new();
                for (name, path) in paths {
                    let source = path.as_str().ok_or("scoped import source path must be a string")?;
                    codex_check_common::validate_scoped_import(name, source)?;
                    sources.insert(name.clone(), source.to_owned());
                }
                sources
            }
            _ => return Err(format!("module table: {module} expects scoped import sources on a scoped project")),
        };
        out.push(ModuleConfig {
            module,
            aliases,
            namespace: text("namespace")?,
            allowed_axioms,
            imports: strings(&e["imports"], "imports")?,
            receipt,
            standalone,
            scoped_lakefile,
            scoped_import_sources,
        });
    }
    Ok(out)
}

/// The module table of this repository, in file order.
pub fn modules() -> Result<Vec<ModuleConfig>, String> {
    parse_modules(&codex_check_common::read_json(MODULE_TABLE)?)
}

/// Resolve exact registered names first so old tables retain their source identity.
pub fn resolve_module<'a>(table: &'a [ModuleConfig], name: &str) -> Option<&'a ModuleConfig> {
    table.iter().find(|m| m.module == name).or_else(|| table.iter().find(|m| m.aliases.iter().any(|a| a == name)))
}

/// The table entry of one module or its previous command-line name.
pub fn module_config(module: &str) -> Result<ModuleConfig, String> {
    resolve_module(&modules()?, module).cloned().ok_or_else(|| format!("unknown module {module}"))
}

/// Source identity used by reviewed receipts. Resolve it with recorded_lean_path before reading.
pub fn module_source_rel(module: &str) -> String {
    if module == "DitaTorus" || module.starts_with("DitaTorus_") || module.starts_with("DitaTorus.") {
        let flat = if module == "DitaTorus" {
            "DitaTorus".to_string()
        } else {
            format!(
                "DitaTorus_{}",
                module.trim_start_matches("DitaTorus_").trim_start_matches("DitaTorus.")
            )
        };
        return format!("fm/lean/Math/MUB/{flat}.lean");
    }
    if module == "Tfqm.SzollosiLaurentPairing" {
        return "fm/lean/Math/MUB/SzollosiLaurentPairing.lean".to_string();
    }
    if matches!(
        module,
        "AgreementMargin"
            | "CenterLocus"
            | "CubeFibers"
            | "SzollosiLaurentPairing"
            | "FramePotential"
            | "QuaternionicMUB6"
            | "TwoCirculant"
            | "MUB.AgreementMargin"
            | "MUB.CenterLocus"
            | "MUB.CubeFibers"
            | "MUB.SzollosiLaurentPairing"
            | "MUB.FramePotential"
            | "MUB.QuaternionicMUB6"
            | "MUB.TwoCirculant"
    ) {
        let flat = module.strip_prefix("MUB.").unwrap_or(module);
        return format!("fm/lean/Math/MUB/{flat}.lean");
    }
    codex_check_common::lean_module_source(module)
}

impl ModuleConfig {
    fn import_source(&self, module: &str) -> String {
        self.scoped_import_sources.get(module).cloned().unwrap_or_else(|| module_source_rel(module))
    }
}

/// Theorem name -> set of axioms, from a receipt's `dependencies`; checks the inventory shape
/// and that `theorems_checked` equals its size.
pub fn dependency_sets(receipt: &Value) -> Result<BTreeMap<String, BTreeSet<String>>, String> {
    let deps = match receipt.get("dependencies").and_then(Value::as_object) {
        Some(d) if !d.is_empty() => d,
        _ => return Err("Missing theorem inventory".into()),
    };
    let mut result = BTreeMap::new();
    for (name, axioms) in deps {
        let malformed = || "Malformed theorem dependency inventory".to_string();
        let list = axioms.as_array().ok_or_else(malformed)?;
        let mut set = BTreeSet::new();
        for a in list {
            if !set.insert(a.as_str().ok_or_else(malformed)?.to_string()) {
                return Err(malformed());
            }
        }
        result.insert(name.clone(), set);
    }
    // an integer, not a float or a bool
    let count = receipt.get("theorems_checked").filter(|v| v.is_u64() || v.is_i64()).and_then(Value::as_i64);
    if count != Some(deps.len() as i64) {
        return Err("Theorem count does not match inventory".into());
    }
    Ok(result)
}

fn lean_version_number(text: &str) -> Option<&str> {
    // ^Lean \(version (\d+\.\d+\.\d+),
    let rest = text.strip_prefix("Lean (version ")?;
    let end = rest.find(',')?;
    let number = &rest[..end];
    let parts: Vec<&str> = number.split('.').collect();
    let numeric = parts.len() == 3 && parts.iter().all(|p| !p.is_empty() && p.chars().all(|c| c.is_ascii_digit()));
    numeric.then_some(number)
}

/// Compare a fresh receipt with the reviewed one, ignoring platform text in `lean --version`
/// and the order of each theorem's axiom list.
///
/// Regenerating a receipt acknowledges drift; it does not establish that a changed
/// statement retains its former strength.
pub fn verify_receipt(actual: &Value, expected: &Value, config: &ModuleConfig) -> Result<(), String> {
    let source = module_source_rel(&config.module);
    for item in [actual, expected] {
        if item.get("verified") != Some(&Value::Bool(true))
            || item.get("source").and_then(Value::as_str) != Some(source.as_str())
        {
            return Err("Receipt module identity or verification status mismatch".into());
        }
        match (config.scoped_lakefile.is_some(), item.get("scoped_lakefile_sha256")) {
            (false, None) => {}
            (true, Some(Value::String(hash))) if hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()) => {}
            _ => return Err("Receipt scoped Lake configuration binding mismatch".into()),
        }
        let version = item.get("lean_version").and_then(Value::as_str).unwrap_or("");
        if lean_version_number(version) != Some(PINNED_VERSION) {
            return Err("Receipt Lean version mismatch".into());
        }
        let policy = || "Receipt axiom policy mismatch".to_string();
        let axioms = item.get("allowed_axioms").and_then(Value::as_array).ok_or_else(policy)?;
        let mut set = BTreeSet::new();
        for a in axioms {
            if !set.insert(a.as_str().ok_or_else(policy)?.to_string()) {
                return Err(policy());
            }
        }
        if set != config.allowed_axioms {
            return Err(policy());
        }
    }
    for field in ["source_sha256", "toolchain", "theorems_checked", "scoped_lakefile_sha256"] {
        if actual.get(field) != expected.get(field) {
            return Err(format!("Stored receipt mismatch: {field}"));
        }
    }
    // The oldest primitive-difference receipt predates the empty imports field.
    let empty = Value::Object(Default::default());
    if actual.get("direct_imports").unwrap_or(&empty) != expected.get("direct_imports").unwrap_or(&empty) {
        return Err("Stored receipt mismatch: direct_imports".into());
    }
    if actual.get("import_closure") != expected.get("import_closure") {
        return Err("Stored receipt mismatch: import_closure".into());
    }
    if dependency_sets(actual)? != dependency_sets(expected)? {
        return Err("Stored receipt mismatch: theorem names or dependency sets".into());
    }
    Ok(())
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

pub use codex_check_common::lean_imported_names as lean_imported_modules;

/// SHA-256 of every repository Lean source in the transitive import closure of `module`
/// (the module itself excluded), keyed by repository-relative path.
///
/// Imports that do not resolve to a file under `lean4/` (Init, Std, Lean) belong to the
/// pinned toolchain and are bound by the receipt's toolchain and lean_version fields.
pub fn import_closure(root: &Path, module: &str) -> BTreeMap<String, String> {
    import_closure_using(root, module, module_source_rel)
}

fn import_closure_using(root: &Path, module: &str, source: impl Fn(&str) -> String) -> BTreeMap<String, String> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut stack = vec![module.to_string()];
    let mut out = BTreeMap::new();
    while let Some(m) = stack.pop() {
        let rel = source(&m);
        let path = recorded_lean_path(root, &rel);
        if !path.is_file() {
            continue;
        }
        let Ok(raw) = std::fs::read(&path) else { continue };
        if m != module {
            out.insert(rel, sha256_hex(&raw));
        }
        for name in lean_imported_modules(&String::from_utf8_lossy(&raw)) {
            if seen.insert(name.clone()) {
                stack.push(name);
            }
        }
    }
    out
}

/// Lines of a text, split at the separators Python's `str.splitlines` uses.
fn split_lines(text: &str) -> Vec<&str> {
    let mut lines = Vec::new();
    let mut start = 0;
    let mut iter = text.char_indices().peekable();
    while let Some((i, c)) = iter.next() {
        let is_break = matches!(
            c,
            '\n' | '\r' | '\u{b}' | '\u{c}' | '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{85}' | '\u{2028}' | '\u{2029}'
        );
        if !is_break {
            continue;
        }
        lines.push(&text[start..i]);
        let mut next = i + c.len_utf8();
        if c == '\r' {
            if let Some(&(j, '\n')) = iter.peek() {
                iter.next();
                next = j + 1;
            }
        }
        start = next;
    }
    if start < text.len() {
        lines.push(&text[start..]);
    }
    lines
}

/// `^<word>\s+([\w.]+)`: the name after a line-initial keyword.
fn name_after<'a>(line: &'a str, word: &str) -> Option<&'a str> {
    let rest = line.strip_prefix(word)?;
    let after = rest.trim_start();
    if after.len() == rest.len() {
        return None;
    }
    let end = after.find(|c: char| !(is_word(c) || c == '.')).unwrap_or(after.len());
    (end > 0).then(|| &after[..end])
}

/// The source with comments (`--` to end of line, nested `/- ... -/`) and string literals
/// blanked to spaces, keeping every newline, so a line scan sees only code.
pub fn blank_comments_and_strings(source: &str) -> String {
    let chars: Vec<char> = source.chars().collect();
    let mut out = String::with_capacity(source.len());
    let mut i = 0;
    let mut depth = 0usize;
    let blank = |c: char| if c == '\n' || c == '\r' { c } else { ' ' };
    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        if depth > 0 {
            if c == '/' && next == Some('-') {
                depth += 1;
                out.push_str("  ");
                i += 2;
            } else if c == '-' && next == Some('/') {
                depth -= 1;
                out.push_str("  ");
                i += 2;
            } else {
                out.push(blank(c));
                i += 1;
            }
        } else if c == '/' && next == Some('-') {
            depth = 1;
            out.push_str("  ");
            i += 2;
        } else if c == '-' && next == Some('-') {
            while i < chars.len() && chars[i] != '\n' && chars[i] != '\r' {
                out.push(' ');
                i += 1;
            }
        } else if c == '"' {
            out.push(' ');
            i += 1;
            while i < chars.len() && chars[i] != '"' {
                if chars[i] == '\\' && i + 1 < chars.len() {
                    out.push(blank(chars[i]));
                    i += 1;
                }
                out.push(blank(chars[i]));
                i += 1;
            }
            if i < chars.len() {
                out.push(' ');
                i += 1;
            }
        } else if c == '\'' && next.is_some() && chars.get(i + 2) == Some(&'\'') && !(i > 0 && (is_word(chars[i - 1]) || chars[i - 1] == '\'')) {
            // a character literal such as 'a'; an apostrophe after a word is part of a name
            out.push_str("   ");
            i += 3;
        } else {
            out.push(c);
            i += 1;
        }
    }
    out
}

fn is_name_char(c: char) -> bool {
    is_word(c) || c == '.' || c == '\'' || c == '!' || c == '?'
}

/// The theorem name declared on a code line, if the line declares one: optional leading
/// blanks, optional attributes `@[...]`, optional modifiers (`private`, `protected`,
/// `noncomputable`, `nonrec`, `partial`), then `theorem` and the name. Names keep their
/// apostrophes and dots.
fn declared_theorem(line: &str) -> Option<&str> {
    let mut rest = line.trim_start();
    loop {
        if let Some(r) = rest.strip_prefix("@[") {
            let mut depth = 1usize;
            let mut end = None;
            for (i, c) in r.char_indices() {
                match c {
                    '[' => depth += 1,
                    ']' => {
                        depth -= 1;
                        if depth == 0 {
                            end = Some(i);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            rest = r[end? + 1..].trim_start();
            continue;
        }
        let mut stripped = false;
        for m in ["private", "protected", "noncomputable", "nonrec", "partial"] {
            if let Some(r) = rest.strip_prefix(m) {
                if r.starts_with(char::is_whitespace) {
                    rest = r.trim_start();
                    stripped = true;
                    break;
                }
            }
        }
        if !stripped {
            break;
        }
    }
    let after = rest.strip_prefix("theorem")?;
    if !after.starts_with(char::is_whitespace) {
        return None;
    }
    let after = after.trim_start();
    let end = after.find(|c: char| !is_name_char(c)).unwrap_or(after.len());
    (end > 0).then(|| &after[..end])
}

/// (declared name, full name) of every theorem declaration in a source, in source order.
/// Comments and strings are ignored. Inside `namespace` blocks (opened at the start of a
/// line) the full name is the namespace path joined to the name; outside any, it is the
/// name itself, as in Lean; a `_root_.` name drops the namespace. `_prefix` (the module
/// table's namespace) is kept in the signature for callers and plays no part.
pub fn theorem_full_names(source: &str, _prefix: &str) -> Vec<(String, String)> {
    let code = blank_comments_and_strings(source);
    let mut ns_stack: Vec<&str> = Vec::new();
    let mut out = Vec::new();
    for line in split_lines(&code) {
        if let Some(ns) = name_after(line, "namespace") {
            ns_stack.push(ns);
            continue;
        }
        if let Some(end) = name_after(line, "end") {
            if ns_stack.last() == Some(&end) {
                ns_stack.pop();
                continue;
            }
        }
        if let Some(name) = declared_theorem(line) {
            let full = if let Some(root) = name.strip_prefix("_root_.") {
                root.to_string()
            } else if ns_stack.is_empty() {
                name.to_string()
            } else {
                format!("{}.{name}", ns_stack.join("."))
            };
            out.push((name.to_string(), full));
        }
    }
    out
}

/// `\bword\b` anywhere in the text.
fn has_bounded_word(text: &str, word: &str) -> bool {
    let mut from = 0;
    while let Some(i) = text[from..].find(word) {
        let start = from + i;
        let end = start + word.len();
        let before = text[..start].chars().next_back().is_some_and(is_word);
        let after = text[end..].chars().next().is_some_and(is_word);
        if !before && !after {
            return true;
        }
        from = start + text[start..].chars().next().map_or(1, char::len_utf8);
    }
    false
}

/// `^\s*(?:axiom|opaque)\s`: the keyword first on its line (after white space), followed by
/// white space; or one of the placeholders `sorry`, `admit`, `native_decide` as a word
/// anywhere, comments included.
pub fn has_unsupported_declaration(source: &str) -> bool {
    for word in ["axiom", "opaque"] {
        let mut from = 0;
        while let Some(i) = source[from..].find(word) {
            let start = from + i;
            let end = start + word.len();
            let line_start = source[..start].rfind('\n').map_or(0, |p| p + 1);
            let first_on_line = source[line_start..start].chars().all(char::is_whitespace);
            let then_space = source[end..].chars().next().is_some_and(char::is_whitespace);
            if first_on_line && then_space {
                return true;
            }
            from = end;
        }
    }
    ["sorry", "admit", "native_decide"].iter().any(|w| has_bounded_word(source, w))
}

/// Names on line-initial `import` commands (`^import\s+([^\r\n]+)`), in order.
pub fn direct_import_names(source: &str) -> Vec<String> {
    let mut names = Vec::new();
    let mut line_start = 0;
    loop {
        let line_and_rest = &source[line_start..];
        if let Some(rest) = line_and_rest.strip_prefix("import") {
            let after = rest.trim_start();
            if after.len() < rest.len() {
                let end = after.find(['\r', '\n']).unwrap_or(after.len());
                names.extend(after[..end].split_whitespace().map(str::to_string));
            }
        }
        match line_and_rest.find('\n') {
            Some(i) => line_start += i + 1,
            None => break,
        }
    }
    names
}

fn run(root: &Path, program: &str, args: &[&str]) -> Result<(bool, String, String), String> {
    let out = Command::new(program)
        .args(args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("cannot run {program}: {e}"))?;
    Ok((
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

/// A per-run marker for census output lines, from the clock, the process id and a counter.
fn census_nonce() -> String {
    use std::sync::atomic::{AtomicU64, Ordering};
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seed = format!("{nanos}:{}:{}", std::process::id(), COUNTER.fetch_add(1, Ordering::Relaxed));
    format!("OMEGA-CENSUS-{}", &sha256_hex(seed.as_bytes())[..24])
}

/// The Lean program that lists every theorem constant of `module` with a declaration range,
/// other than structure projections, with its axioms, one line each, then a count line.
/// A theorem the source writes with `theorem` is a `T` line. A theorem constant the source
/// does not write that way is an `A` line (auxiliary): an instance of a Prop-valued class, a
/// structure field, a `where` lemma under a theorem, or the `ext`/`ext_iff` an `@[ext]`
/// attribute writes. Auxiliary lines are not matched against the source, but their axioms are
/// checked against the same policy. Private theorems are listed under their user-facing name.
pub fn census_program(module: &str, nonce: &str) -> String {
    format!(
        r#"import Lean
import {module}
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{module} | throwError "census: module {module} is not loaded"
  let mut count := 0
  for (n, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some idx then
      if let .thmInfo _ := ci then
        let rn ← findDeclarationRanges? n
        if !env.isProjectionFn n && rn.isSome then
          let user := (privateToUserName? n).getD n
          -- `@[ext]` writes `S.ext` (from a structure `S`) and `S.ext_iff` (from `S.ext`) at the
          -- range of the `ext` attribute, which lies inside the declaration they come from.
          let le := fun (a b : Position) => a.line < b.line || (a.line == b.line && a.column <= b.column)
          let owner : Option Name := match n with
            | .str p "ext_iff" => some (p.str "ext")
            | .str p "ext" => if isStructure env p then some p else none
            | _ => none
          let generated ← match owner, rn with
            | some o, some r => do
                let ro ← findDeclarationRanges? o
                pure (ro.map (fun x => le x.range.pos r.range.pos && le r.range.endPos x.range.endPos) |>.getD false)
            | _, _ => pure false
          let field := match n with
            | .str p s => isStructure env p && (getStructureFieldsFlattened env p (includeSubobjectFields := false)).contains (Name.mkSimple s)
            | _ => false
          let underTheorem := match n with
            | .str p _ => match env.find? p with
              | some (.thmInfo _) => true
              | _ => false
            | _ => false
          -- An instance of a Prop-valued class: a global one is registered; a local or scoped one
          -- is not kept after the module, so an anonymous one is known by its generated `inst` name
          -- and its class-valued type. A named local instance still fails the census (fail closed).
          let classValued ← liftTermElabM <| Meta.forallTelescopeReducing ci.type fun _ b => do
            return (← Meta.isClass? b).isSome
          let anonInst := match n with
            | .str _ s => s.startsWith "inst"
            | _ => false
          let inst := Meta.isInstanceCore env n || (classValued && anonInst)
          let tag := if generated || field || underTheorem || inst then "A" else "T"
          let axs ← liftCoreM (collectAxioms n)
          let names := (axs.qsort Name.lt).toList.map toString
          IO.println s!"{nonce}\t{{tag}}\t{{user}}\t{{",".intercalate names}}"
          count := count + 1
  IO.println s!"{nonce}\tEND\t{{count}}"
"#
    )
}

/// Census output: theorems the source writes with `theorem` (`T` lines) and auxiliary
/// theorem constants (`A` lines), each full name -> axioms.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Census {
    pub theorems: BTreeMap<String, Vec<String>>,
    pub auxiliary: BTreeMap<String, Vec<String>>,
}

/// Parse census output. Lines without the nonce are ignored; a name listed twice (in
/// either kind), a malformed line, a missing or second END line, or an END count that
/// differs from the lines read is refused.
pub fn parse_census(stdout: &str, nonce: &str) -> Result<Census, String> {
    let mut out = Census::default();
    let mut end: Option<usize> = None;
    for line in stdout.lines() {
        let Some(rest) = line.strip_prefix(nonce).and_then(|r| r.strip_prefix('\t')) else { continue };
        if end.is_some() {
            return Err("Census output continues after its END line".into());
        }
        let fields: Vec<&str> = rest.split('\t').collect();
        match fields.as_slice() {
            [kind @ ("T" | "A"), name, axioms] if !name.is_empty() => {
                let list: Vec<String> = axioms.split(',').filter(|a| !a.is_empty()).map(str::to_string).collect();
                if out.theorems.contains_key(*name) || out.auxiliary.contains_key(*name) {
                    return Err(format!("Conflicting census reports for {name}"));
                }
                let map = if *kind == "T" { &mut out.theorems } else { &mut out.auxiliary };
                map.insert(name.to_string(), list);
            }
            ["END", count] => {
                end = Some(count.parse().map_err(|_| format!("Malformed census count {count:?}"))?);
            }
            _ => return Err(format!("Malformed census line {line:?}")),
        }
    }
    let total = out.theorems.len() + out.auxiliary.len();
    match end {
        Some(n) if n == total => Ok(out),
        Some(n) => Err(format!("Census count {n} differs from the {total} theorems reported")),
        None => Err("Census output has no END line".into()),
    }
}

fn run_lake(root: &Path, config: &ModuleConfig, args: &[&str]) -> Result<(bool, String, String), String> {
    if let Some(path) = config.scoped_lakefile.as_deref() {
        return run(root, "lake", &[&["-f", path][..], args].concat());
    }
    if config.module.starts_with("Aleph.") {
        return run(&root.join("fm/lean"), "lake", args);
    }
    run(root, "lake", args)
}

/// Resolve the module and every repository dependency through the selected Lake package.
fn lake_sources(root: &Path, config: &ModuleConfig) -> Result<BTreeMap<String, std::path::PathBuf>, String> {
    let query = |targets: &[String]| -> Result<String, String> {
        let mut args = vec!["query", "--json"];
        args.extend(targets.iter().map(String::as_str));
        let (ok, stdout, stderr) = run_lake(root, config, &args)?;
        if !ok {
            return Err(format!("Cannot resolve Lake sources: {stdout}{stderr}"));
        }
        Ok(stdout)
    };
    let imports = query(&[format!("+{}:transImports", config.module)])?;
    let mut modules: Vec<String> = serde_json::from_str(&imports).map_err(|e| format!("Invalid Lake import list: {e}"))?;
    modules.push(config.module.clone());
    let targets: Vec<_> = modules.iter().map(|m| format!("+{m}:lean")).collect();
    let output = query(&targets)?;
    let paths: Vec<_> = serde_json::Deserializer::from_str(&output)
        .into_iter::<std::path::PathBuf>().collect::<Result<_, _>>().map_err(|e| format!("Invalid Lake source path: {e}"))?;
    if paths.len() != modules.len() {
        return Err(format!("Incomplete Lake source paths for {}", config.module));
    }
    Ok(modules.into_iter().zip(paths).collect())
}

/// Match the scoped project's module graph and source paths to the files being hashed.
fn verify_scoped_sources(root: &Path, config: &ModuleConfig, closure: &BTreeMap<String, String>) -> Result<(), String> {
    let sources = lake_sources(root, config)?;
    let imports: BTreeSet<_> = sources.keys().filter(|&name| name != &config.module).map(|name| name.as_str()).collect();
    if let Some(extra) = config.scoped_import_sources.keys().find(|name| !imports.contains(name.as_str())) {
        return Err(format!("Scoped source override {extra} is outside the Lake import closure of {}", config.module));
    }
    let imported_files: BTreeSet<_> = imports.iter().map(|m| config.import_source(m)).collect();
    if imported_files.len() != closure.len() || !imported_files.iter().all(|p| closure.contains_key(p)) {
        return Err(format!("Scoped Lake import closure differs from the receipt sources for {}", config.module));
    }
    for (module, resolved) in sources {
        let expected = recorded_lean_path(root, &config.import_source(&module));
        let canonical = |p: &Path| p.canonicalize().map_err(|e| format!("{}: {e}", p.display()));
        if canonical(&root.join(&resolved))? != canonical(&expected)? {
            return Err(format!("Scoped Lake source path mismatch for {module}: {} vs {}", resolved.display(), expected.display()));
        }
    }
    Ok(())
}

/// Run the census for one module. A Lake module is imported from the Lake build; a
/// standalone module (toolchain imports only) is first compiled to an .olean in a
/// temporary directory under `.lake/`.
pub fn environment_census(root: &Path, config: &ModuleConfig) -> Result<Census, String> {
    let module = config.module.as_str();
    let scratch = root.join(".lake");
    std::fs::create_dir_all(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
    let tmp = TempDir::new_in(&scratch, "omega-lean-")?;
    let nonce = census_nonce();
    let path = tmp.path().join(format!("{}Census.lean", module.replace('.', "_")));
    std::fs::write(&path, census_program(module, &nonce).as_bytes()).map_err(|e| format!("{}: {e}", path.display()))?;
    let (ok, stdout, stderr) = if config.standalone {
        let (ok, prefix, err) = run(root, "lean", &["--print-prefix"])?;
        if !ok {
            return Err(format!("lean --print-prefix failed: {err}"));
        }
        let olean_dir = tmp.path().join("olean");
        let parts = codex_check_common::lean_module_components(module)
            .ok_or_else(|| format!("Invalid Lean module name: {module}"))?;
        let olean = olean_dir.join(format!("{}.olean", parts.join("/")));
        if let Some(parent) = olean.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        let src = recorded_lean_path(root, &module_source_rel(module));
        let directory = src.ancestors().nth(parts.len())
            .ok_or_else(|| format!("Invalid source path for {module}: {}", src.display()))?;
        let (ok, out, err) = run(
            root,
            "lean",
            &[&format!("--root={}", directory.display()), "-o", &olean.to_string_lossy(), &src.to_string_lossy()],
        )?;
        if !ok {
            return Err(out + &err);
        }
        let sep = if cfg!(windows) { ";" } else { ":" };
        let lean_path = format!("{}{sep}{}", olean_dir.display(), Path::new(prefix.trim()).join("lib").join("lean").display());
        let out = Command::new("lean")
            .arg(&path)
            .env("LEAN_PATH", lean_path)
            .current_dir(root)
            .output()
            .map_err(|e| format!("cannot run lean: {e}"))?;
        (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
    } else {
        run_lake(root, config, &["env", "lean", &path.to_string_lossy()])?
    };
    if !ok {
        return Err(stdout + &stderr);
    }
    parse_census(&stdout, &nonce)
}

/// The receipt of one module as an ordered JSON value, in the key order the reviewed
/// receipts are stored in.
pub struct Receipt {
    pub ordered: J,
}

impl Receipt {
    pub fn value(&self) -> Value {
        self.ordered.to_value()
    }

    /// The stored form: `json.dumps(receipt, indent=2)` and a final newline.
    pub fn text(&self) -> String {
        self.ordered.dumps_indent2() + "\n"
    }
}

/// Build `config.module` under `root` and census its theorems. `root` is a Lake workspace:
/// the repository, or a copy of `lean4/` with the three Lake files.
pub fn check(root: &Path, config: &ModuleConfig) -> Result<Receipt, String> {
    let module = config.module.as_str();
    let source_rel = module_source_rel(module);
    let source_path = recorded_lean_path(root, &source_rel);
    let read_source = || std::fs::read(&source_path).map_err(|e| format!("{}: {e}", source_path.display()));
    // Snapshot the module and its whole import closure before the build, so a source changed
    // during the build or the census cannot be certified with the hashes of other bytes.
    let source_before = sha256_hex(&read_source()?);
    let lakefile_digest = || {
        config.scoped_lakefile.as_ref().map(|rel| {
            std::fs::read(root.join(rel)).map(|bytes| sha256_hex(&bytes)).map_err(|e| format!("{rel}: {e}"))
        }).transpose()
    };
    let lakefile_before = lakefile_digest()?;
    // The Aleph package selects among several local source directories. Ask
    // Lake which files it compiles instead of hashing legacy relocation paths.
    let aleph_sources = || -> Result<BTreeMap<String, String>, String> {
        if !module.starts_with("Aleph.") || config.standalone || config.scoped_lakefile.is_some() {
            return Ok(BTreeMap::new());
        }
        let canonical_root = root.canonicalize().map_err(|e| e.to_string())?;
        let mut sources = BTreeMap::new();
        for (name, path) in lake_sources(root, config)? {
            let path = root.join(path).canonicalize().map_err(|e| e.to_string())?;
            let relative = path.strip_prefix(&canonical_root)
                .map_err(|_| format!("Lake source outside the checkout: {}", path.display()))?;
            let relative = relative.to_string_lossy().replace('\\', "/");
            if name == module && relative != source_rel {
                return Err(format!("Unexpected Lake source for {module}: {relative}"));
            }
            sources.insert(name, relative);
        }
        Ok(sources)
    };
    let resolved = aleph_sources()?;
    let closure = || -> Result<BTreeMap<String, String>, String> {
        if resolved.is_empty() {
            return Ok(import_closure_using(root, module, |name| config.import_source(name)));
        }
        resolved.iter().filter(|(name, _)| name.as_str() != module).map(|(_, path)| {
            let bytes = std::fs::read(root.join(path)).map_err(|e| format!("{path}: {e}"))?;
            Ok((path.clone(), sha256_hex(&bytes)))
        }).collect()
    };
    let closure_before = closure()?;
    if config.scoped_lakefile.is_some() {
        verify_scoped_sources(root, config, &closure_before)?;
    }
    if config.standalone {
        if !closure_before.is_empty() {
            return Err("A standalone proof must use only Lean toolchain imports".into());
        }
    } else {
        let (ok, stdout, stderr) = run_lake(root, config, &["build", module])?;
        if !ok {
            return Err(stdout + &stderr);
        }
    }
    let raw = read_source()?;
    let source = String::from_utf8(raw.clone()).map_err(|e| format!("{source_rel}: {e}"))?;
    let pairs = theorem_full_names(&source, &config.namespace);
    let distinct_full: BTreeSet<&str> = pairs.iter().map(|(_, f)| f.as_str()).collect();
    if pairs.is_empty() || distinct_full.len() != pairs.len() {
        return Err("Missing or duplicate theorem declarations".into());
    }
    if has_unsupported_declaration(&source) {
        return Err("Unsupported declaration or proof placeholder in module".into());
    }
    let imports = direct_import_names(&source);
    if imports != config.imports {
        return Err(format!("Unexpected direct imports: {imports:?}"));
    }
    // The census runs in a separate file that imports the built module, so nothing the
    // module itself prints while elaborating can reach the parsed output, and it lists
    // every theorem the environment holds for the module, not only the ones a line scan saw.
    let census = environment_census(root, config)?;
    let declared: BTreeSet<&str> = pairs.iter().map(|(_, f)| f.as_str()).collect();
    let found: BTreeSet<&str> = census.theorems.keys().map(String::as_str).collect();
    if declared != found {
        let only_env: Vec<&str> = found.difference(&declared).copied().collect();
        let only_src: Vec<&str> = declared.difference(&found).copied().collect();
        return Err(format!(
            "Theorem census mismatch: in the Lean environment but not found in the source {only_env:?}; in the source but not in the environment {only_src:?}"
        ));
    }
    for (name, axioms) in &census.auxiliary {
        if axioms.iter().any(|a| !config.allowed_axioms.contains(a)) {
            return Err(format!("Unexpected dependencies of auxiliary theorem {name}: {axioms:?}"));
        }
    }
    // Receipt keys are the declared names, as before; a declared name used twice (in
    // different namespaces) is keyed by its full name instead.
    let mut uses: BTreeMap<&str, usize> = BTreeMap::new();
    for (name, _) in &pairs {
        *uses.entry(name.as_str()).or_default() += 1;
    }
    let mut dependencies = Vec::with_capacity(pairs.len());
    for (name, full) in &pairs {
        let axioms = &census.theorems[full];
        if axioms.iter().any(|a| !config.allowed_axioms.contains(a)) {
            return Err(format!("Unexpected theorem dependencies: {name} {axioms:?}"));
        }
        let key = if uses[name.as_str()] > 1 { full.clone() } else { name.clone() };
        dependencies.push((key, J::Arr(axioms.iter().map(|a| J::str(a)).collect())));
    }
    if sha256_hex(&read_source()?) != source_before
        || sha256_hex(&raw) != source_before
        || closure()? != closure_before
        || aleph_sources()? != resolved
        || lakefile_digest()? != lakefile_before
    {
        return Err("Lean source or import closure changed during verification".into());
    }
    let (ok, version_out, version_err) = run(root, "lean", &["--version"])?;
    if !ok {
        return Err(format!("lean --version failed: {version_err}"));
    }
    let version = version_out.trim().to_string();
    let toolchain_path = root.join("lean-toolchain");
    let toolchain = std::fs::read_to_string(&toolchain_path)
        .map_err(|e| format!("{}: {e}", toolchain_path.display()))?
        .trim()
        .to_string();
    if toolchain != PINNED_TOOLCHAIN || !version.contains(&format!("version {PINNED_VERSION},")) {
        return Err("Unexpected Lean version".into());
    }
    let mut direct = Vec::new();
    for name in &config.imports {
        let toolchain_import = matches!(name.split('.').next(), Some("Init" | "Std" | "Lean"));
        if !resolved.is_empty() {
            if let Some(rel) = resolved.get(name) {
                direct.push((rel.clone(), J::str(&closure_before[rel])));
            } else if !toolchain_import {
                return Err(format!("No repository source resolved by Lake for {name}"));
            }
            continue;
        }
        let rel = config.import_source(name);
        if toolchain_import && !recorded_lean_path(root, &rel).is_file() {
            continue;
        }
        let bytes = std::fs::read(recorded_lean_path(root, &rel)).map_err(|e| format!("{rel}: {e}"))?;
        direct.push((rel, J::Str(sha256_hex(&bytes))));
    }
    let closure = closure_before.iter().map(|(k, v)| (k.clone(), J::str(v))).collect();
    let mut fields = vec![
        ("verified".into(), J::Bool(true)),
        ("source".into(), J::Str(source_rel)),
        ("source_sha256".into(), J::Str(sha256_hex(&raw))),
        ("direct_imports".into(), J::Obj(direct)),
        ("import_closure".into(), J::Obj(closure)),
        ("toolchain".into(), J::Str(toolchain)),
        ("lean_version".into(), J::Str(version)),
        ("theorems_checked".into(), J::Int(pairs.len() as i64)),
        ("allowed_axioms".into(), J::Arr(config.allowed_axioms.iter().map(|a| J::str(a)).collect())),
        ("dependencies".into(), J::Obj(dependencies)),
        ("scope".into(), J::str(SCOPE)),
    ];
    if let Some(digest) = lakefile_before {
        fields.push(("scoped_lakefile_sha256".into(), J::Str(digest)));
    }
    Ok(Receipt { ordered: J::Obj(fields) })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splitlines_matches_python() {
        assert_eq!(split_lines("a\r\nb\rc\n\nd"), vec!["a", "b", "c", "", "d"]);
        assert_eq!(split_lines("a\n"), vec!["a"]);
        assert!(split_lines("").is_empty());
    }

    #[test]
    fn theorem_names_follow_namespaces() {
        let src = "theorem top : True := trivial\nnamespace A.B\ntheorem x' (n : Nat) : True := trivial\n  theorem indented : True := trivial\nend A.B\ntheorem after : True := trivial\n";
        let got = theorem_full_names(src, "P.");
        // Outside every `namespace` Lean puts the name at the root; the module prefix plays no part.
        let want = vec![("top", "top"), ("x'", "A.B.x'"), ("indented", "A.B.indented"), ("after", "after")];
        let want: Vec<(String, String)> = want.into_iter().map(|(a, b)| (a.to_string(), b.to_string())).collect();
        assert_eq!(got, want);
    }

    #[test]
    fn theorem_names_with_attributes_modifiers_and_comments() {
        let src = "namespace N\n@[simp] theorem s_nil : True := trivial\n@[simp, grind =] private theorem p'' : True := trivial\nprotected theorem Foo.bar : True := trivial\n/- theorem in_block_comment : True := trivial\n   /- nested -/ theorem still_comment : True -/\n-- theorem in_line_comment : True\ndef s := \"\ntheorem in_string\"\ntheorem _root_.top_level : True := trivial\nend N\nnamespace M\ntheorem s_nil : True := trivial\nend M\n";
        let got = theorem_full_names(src, "");
        let want = vec![("s_nil", "N.s_nil"), ("p''", "N.p''"), ("Foo.bar", "N.Foo.bar"), ("_root_.top_level", "top_level"), ("s_nil", "M.s_nil")];
        let want: Vec<(String, String)> = want.into_iter().map(|(a, b)| (a.to_string(), b.to_string())).collect();
        assert_eq!(got, want);
    }

    #[test]
    fn placeholders_and_declarations_are_found() {
        assert!(has_unsupported_declaration("theorem t : True := by sorry\n"));
        assert!(has_unsupported_declaration("-- admit\n"));
        assert!(has_unsupported_declaration("  axiom foo : True\n"));
        assert!(has_unsupported_declaration("\n\n opaque\tfoo : Nat\n"));
        assert!(!has_unsupported_declaration("theorem axiom_free : True := trivial -- no axiom here\n"));
        assert!(!has_unsupported_declaration("theorem sorry_not : admitted = admitted := rfl\n"));
        assert!(has_unsupported_declaration("by native_decide"));
    }

    #[test]
    fn direct_imports_are_line_initial() {
        assert_eq!(direct_import_names("import A B\nimport C.D\r\n  import E\ndef x := 1\n"), vec!["A", "B", "C.D"]);
        assert!(direct_import_names("def importX := 1\n").is_empty());
    }

    #[test]
    fn census_output_is_parsed_strictly() {
        let n = "OMEGA-CENSUS-abc";
        let out = format!("{n}\tT\tA.b\tpropext,Quot.sound\n{n}\tT\tA.c\t\n{n}\tA\tA.inst\tpropext\n{n}\tEND\t3\n");
        let got = parse_census(&out, n).unwrap();
        assert_eq!(got.theorems["A.b"], vec!["propext".to_string(), "Quot.sound".to_string()]);
        assert!(got.theorems["A.c"].is_empty());
        assert_eq!(got.auxiliary["A.inst"], vec!["propext".to_string()]);
        assert_eq!(got.theorems.len(), 2);
        // the same name as a theorem and as an auxiliary is refused
        assert!(parse_census(&format!("{n}\tT\tA.b\t\n{n}\tA\tA.b\t\n{n}\tEND\t2\n"), n).is_err());
        // lines printed by anything else, including the old #print axioms form, are not read
        let spoof = format!("'A.b' does not depend on any axioms\nOMEGA-CENSUS-other\tT\tA.b\t\n{out}");
        assert_eq!(parse_census(&spoof, n).unwrap(), got);
        // conflicting, missing, miscounted or trailing reports are refused
        assert!(parse_census(&format!("{n}\tT\tA.b\t\n{n}\tT\tA.b\tpropext\n{n}\tEND\t2\n"), n).is_err());
        assert!(parse_census(&format!("{n}\tT\tA.b\t\n"), n).is_err());
        assert!(parse_census(&format!("{n}\tT\tA.b\t\n{n}\tEND\t2\n"), n).is_err());
        assert!(parse_census(&format!("{n}\tEND\t0\n{n}\tT\tA.b\t\n"), n).is_err());
        assert!(parse_census(&format!("{n}\tX\n{n}\tEND\t0\n"), n).is_err());
    }
}
