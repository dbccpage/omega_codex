//! Build one scoped Lean module and census every theorem's axiom dependencies.
//!
//! The module table (namespace prefix, allowed axioms, expected direct imports, receipt
//! path) is data: `docs/lean_receipt_modules.json`.
//!
//! [`check`] builds Lake targets first, then elaborates a copy of the source followed by
//! one `#print axioms` per theorem, and returns the receipt. [`verify_receipt`] compares a
//! receipt with a reviewed one. A matching receipt says the source bytes, import closure,
//! theorem names and per-theorem axiom sets are the reviewed ones; it does not say that a
//! changed statement keeps its former strength.

use crate::pyjson::J;
use crate::tempdir::TempDir;
use codex_check_common::sha256_hex;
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
    /// Prefix of a theorem's full name when the source opens no `namespace`.
    pub namespace: String,
    pub allowed_axioms: BTreeSet<String>,
    /// Expected direct imports, in source order.
    pub imports: Vec<String>,
    /// Reviewed receipt, relative to the repository root.
    pub receipt: String,
    /// A self-contained proof with only Lean toolchain imports.
    pub standalone: bool,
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
    for e in entries {
        let text = |key: &str| -> Result<String, String> {
            e[key].as_str().map(str::to_string).ok_or_else(|| format!("module table: missing string `{key}`"))
        };
        let module = text("module")?;
        if !seen.insert(module.clone()) {
            return Err(format!("module table: duplicate module {module}"));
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
        out.push(ModuleConfig {
            module,
            namespace: text("namespace")?,
            allowed_axioms,
            imports: strings(&e["imports"], "imports")?,
            receipt: text("receipt")?,
            standalone,
        });
    }
    Ok(out)
}

/// The module table of this repository, in file order.
pub fn modules() -> Result<Vec<ModuleConfig>, String> {
    parse_modules(&codex_check_common::read_json(MODULE_TABLE)?)
}

/// The table entry of one module.
pub fn module_config(module: &str) -> Result<ModuleConfig, String> {
    modules()?.into_iter().find(|m| m.module == module).ok_or_else(|| format!("unknown module {module}"))
}

/// `lean4/A/B.lean` for module `A.B`.
pub fn module_source_rel(module: &str) -> String {
    format!("lean4/{}.lean", module.replace('.', "/"))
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
    for field in ["source_sha256", "toolchain", "theorems_checked"] {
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

fn skip_blanks(s: &str) -> (&str, usize) {
    let rest = s.trim_start_matches([' ', '\t']);
    (rest, s.len() - rest.len())
}

/// A keyword followed by at least one space or tab; returns what follows the blanks.
fn keyword<'a>(s: &'a str, word: &str) -> Option<&'a str> {
    let rest = s.strip_prefix(word)?;
    let (after, n) = skip_blanks(rest);
    (n > 0).then_some(after)
}

/// Module names named by the import commands of a Lean source, in order. Follows the
/// module-system modifiers: `import X`, `public import X`, `meta import X`,
/// `public meta import X`, `import all X`; several names per line; `--` comments cut.
pub fn lean_imported_modules(text: &str) -> Vec<String> {
    let mut names = Vec::new();
    for line in text.split('\n') {
        let (mut rest, _) = skip_blanks(line);
        if let Some(r) = keyword(rest, "public") {
            rest = r;
        }
        if let Some(r) = keyword(rest, "meta") {
            rest = r;
        }
        let Some(mut rest) = keyword(rest, "import") else { continue };
        if let Some(r) = keyword(rest, "all") {
            rest = r;
        }
        let rest = rest.split('\r').next().unwrap_or("");
        let rest = rest.split("--").next().unwrap_or("");
        for name in rest.split_whitespace() {
            let mut chars = name.chars();
            let head_ok = chars.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
            if head_ok && chars.all(|c| is_word(c) || c == '.' || c == '\'') && name != "all" {
                names.push(name.to_string());
            }
        }
    }
    names
}

/// SHA-256 of every repository Lean source in the transitive import closure of `module`
/// (the module itself excluded), keyed by repository-relative path.
///
/// Imports that do not resolve to a file under `lean4/` (Init, Std, Lean) belong to the
/// pinned toolchain and are bound by the receipt's toolchain and lean_version fields.
pub fn import_closure(root: &Path, module: &str) -> BTreeMap<String, String> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut stack = vec![module.to_string()];
    let mut out = BTreeMap::new();
    while let Some(m) = stack.pop() {
        let rel = module_source_rel(&m);
        let path = root.join(&rel);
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

/// (declared name, full name) of every line-initial `theorem` in a source. Inside
/// `namespace` blocks the full name is the namespace path joined to the name; outside any,
/// it is `prefix` followed by the name.
pub fn theorem_full_names(source: &str, prefix: &str) -> Vec<(String, String)> {
    let mut ns_stack: Vec<&str> = Vec::new();
    let mut out = Vec::new();
    for line in split_lines(source) {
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
        if let Some(name) = name_after(line, "theorem") {
            let full = if ns_stack.is_empty() {
                format!("{prefix}{name}")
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

/// The axiom list `#print axioms` reported for `full_name`, from the elaborator's output.
fn axiom_report(stdout: &str, full_name: &str) -> Option<Vec<String>> {
    let key = format!("'{full_name}' ");
    let mut from = 0;
    while let Some(i) = stdout[from..].find(&key) {
        let rest = &stdout[from + i + key.len()..];
        if rest.starts_with("does not depend on any axioms") {
            return Some(Vec::new());
        }
        if let Some(list) = rest.strip_prefix("depends on axioms: [") {
            if let Some(end) = list.find(']') {
                return Some(
                    list[..end].split(',').map(str::trim).filter(|x| !x.is_empty()).map(str::to_string).collect(),
                );
            }
        }
        from += i + 1;
    }
    None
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
    let source_path = root.join(&source_rel);
    let read_source = || std::fs::read(&source_path).map_err(|e| format!("{}: {e}", source_path.display()));
    // Snapshot the module and its whole import closure before the build, so a source changed
    // during the build or the census cannot be certified with the hashes of other bytes.
    let source_before = sha256_hex(&read_source()?);
    let closure_before = import_closure(root, module);
    if config.standalone {
        if !closure_before.is_empty() {
            return Err("A standalone proof must use only Lean toolchain imports".into());
        }
    } else {
        let (ok, stdout, stderr) = run(root, "lake", &["build", module])?;
        if !ok {
            return Err(stdout + &stderr);
        }
    }
    let raw = read_source()?;
    let source = String::from_utf8(raw.clone()).map_err(|e| format!("{source_rel}: {e}"))?;
    let pairs = theorem_full_names(&source, &config.namespace);
    let distinct: BTreeSet<&str> = pairs.iter().map(|(n, _)| n.as_str()).collect();
    if pairs.is_empty() || distinct.len() != pairs.len() {
        return Err("Missing or duplicate theorem declarations".into());
    }
    if has_unsupported_declaration(&source) {
        return Err("Unsupported declaration or proof placeholder in module".into());
    }
    let imports = direct_import_names(&source);
    if imports != config.imports {
        return Err(format!("Unexpected direct imports: {imports:?}"));
    }
    let mut census = source.clone();
    census.push('\n');
    let prints: Vec<String> = pairs.iter().map(|(_, full)| format!("#print axioms {full}")).collect();
    census.push_str(&prints.join("\n"));
    let (ok, stdout, stderr) = {
        let scratch = root.join(".lake");
        std::fs::create_dir_all(&scratch).map_err(|e| format!("{}: {e}", scratch.display()))?;
        let tmp = TempDir::new_in(&scratch, "omega-lean-")?;
        let path = tmp.path().join(format!("{}Census.lean", module.replace('.', "_")));
        std::fs::write(&path, census.as_bytes()).map_err(|e| format!("{}: {e}", path.display()))?;
        run(root, "lake", &["env", "lean", &path.to_string_lossy()])?
    };
    if !ok {
        return Err(stdout + &stderr);
    }
    let mut dependencies = Vec::with_capacity(pairs.len());
    for (name, full) in &pairs {
        let axioms = axiom_report(&stdout, full).ok_or_else(|| format!("Missing axiom report for {name}"))?;
        if axioms.iter().any(|a| !config.allowed_axioms.contains(a)) {
            return Err(format!("Unexpected theorem dependencies: {name} {axioms:?}"));
        }
        dependencies.push((name.clone(), J::Arr(axioms.iter().map(|a| J::str(a)).collect())));
    }
    if sha256_hex(&read_source()?) != source_before
        || sha256_hex(&raw) != source_before
        || import_closure(root, module) != closure_before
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
        if name.starts_with("Init") {
            continue;
        }
        let rel = module_source_rel(name);
        let bytes = std::fs::read(root.join(&rel)).map_err(|e| format!("{rel}: {e}"))?;
        direct.push((rel, J::Str(sha256_hex(&bytes))));
    }
    let closure = closure_before.iter().map(|(k, v)| (k.clone(), J::str(v))).collect();
    let ordered = J::Obj(vec![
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
    ]);
    Ok(Receipt { ordered })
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
        let want = vec![("top", "P.top"), ("x", "A.B.x"), ("after", "P.after")];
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
    fn axiom_report_reads_both_forms() {
        let out = "'A.b' depends on axioms: [propext, Quot.sound]\n'A.c' does not depend on any axioms\n";
        assert_eq!(axiom_report(out, "A.b"), Some(vec!["propext".to_string(), "Quot.sound".to_string()]));
        assert_eq!(axiom_report(out, "A.c"), Some(vec![]));
        assert_eq!(axiom_report(out, "A.d"), None);
    }
}
