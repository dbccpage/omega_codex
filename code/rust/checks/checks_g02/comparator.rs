//! Native Lean 4 Challenge-vs-Solution Comparator and Rust Testing Toolkit.
//!
//! Closes the statement-equivalence and anti-bypass gap alongside [`crate::lean_checker`]:
//! - Parses Palomar / `leanprover/comparator` configuration files (`comparator.json`),
//!   including strict policy extensions (`forbid_classical_choice`, `require_non_vacuity`).
//! - Scans Lean 4 sources (comment/string-stripped) for kernel/compiler bypass hazards
//!   (`axiom`, `private axiom`, `opaque`, `sorry`, `admit`, `native_decide`,
//!   `Lean.ofReduceBool`, `Lean.trustCompiler`, `@[implemented_by]`, `@[csimp]`,
//!   `@[extern]`, `@[init]`, `unsafe`, `#eval`/`#exec`), plus axiom/noncomputable counters.
//! - Generates a nonce-tagged Lean 4 kernel Comparator driver (`OMEGA-CMP-<nonce>`) that
//!   refuses non-identifier names, loads `challenge_module` and `solution_module` into two
//!   separate Lean `Environment`s, rejects solutions importing `challenge_module`, verifies
//!   Challenge ownership, strict declaration kinds (`.thmInfo` vs `.defnInfo`), structural
//!   universe/binder-alpha equality of types and definition values, non-trivial bound
//!   non-vacuity witnesses (rejecting `False` hypotheses and `True`/`PUnit`/`Unit`), and
//!   `Lean.collectAxioms` across all theorems, definitions, and non-vacuity witnesses.
//!   Enforces pre-build hazard scans and pre/post root+closure SHA-256 immutability for both
//!   challenge and solution sources; missing source files fail explicitly.
//! - Provides a Rust Testing & Mutation-Sensitivity Toolkit (`MutationSensitivitySuite`,
//!   `verify_double_run_deterministic_json`, and `scan_rust_test_quality`).

use crate::lean_checker::{blank_comments_and_strings, has_unsupported_declaration, lean_imported_modules, module_source_rel};
use crate::pyjson::J;
use crate::tempdir::TempDir;
use codex_check_common::sha256_hex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

/// Parsed configuration for Challenge-vs-Solution Lean 4 comparison.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComparatorConfig {
    pub challenge_module: String,
    pub solution_module: String,
    pub theorem_names: Vec<String>,
    pub definition_names: Vec<String>,
    pub permitted_axioms: BTreeSet<String>,
    pub enable_nanoda: bool,
    pub forbid_classical_choice: bool,
    pub require_non_vacuity: Vec<String>,
}

/// Static scan summary of bypass vectors and axiom markers in a Lean 4 source string.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LeanBypassScan {
    pub custom_axioms_or_opaque: usize,
    pub sorries_or_admits: usize,
    pub native_decide_count: usize,
    pub kernel_reduce_trust_count: usize,
    pub code_replacement_attrs: usize,
    pub unsafe_count: usize,
    pub io_eval_count: usize,
    pub classical_markers: usize,
    pub noncomputable_markers: usize,
    pub auto_implicit_true: usize,
    pub hazards: Vec<String>,
}

impl LeanBypassScan {
    /// Returns true if any hard kernel/soundness bypass or placeholder indicator was detected.
    pub fn has_hard_hazard(&self) -> bool {
        self.custom_axioms_or_opaque > 0
            || self.sorries_or_admits > 0
            || self.native_decide_count > 0
            || self.kernel_reduce_trust_count > 0
            || self.code_replacement_attrs > 0
            || self.unsafe_count > 0
            || self.io_eval_count > 0
            || !self.hazards.is_empty()
    }

    /// Returns true if the source is clean for core zero-Mathlib Lean (`S0_lean_core_host`).
    pub fn is_core_clean(&self) -> bool {
        !self.has_hard_hazard()
            && self.hazards.is_empty()
            && self.classical_markers == 0
            && self.noncomputable_markers == 0
            && self.auto_implicit_true == 0
    }
}

/// Parsed runtime verdict from a `comparator_lean_driver` run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComparatorReport {
    pub passed: bool,
    pub matched_theorems: BTreeMap<String, Vec<String>>,
    pub matched_definitions: BTreeMap<String, Vec<String>>,
    pub checked_non_vacuity: BTreeMap<String, Vec<String>>,
    pub challenge_root_sha256: String,
    pub solution_root_sha256: String,
    pub nanoda_verified: bool,
}

/// Parse a `comparator.json` document fail-closed.
pub fn parse_comparator_config(raw_json: &str) -> Result<ComparatorConfig, String> {
    let val: Value = serde_json::from_str(raw_json).map_err(|e| format!("invalid comparator JSON: {e}"))?;
    let obj = val.as_object().ok_or("comparator config must be a JSON object")?;

    let req_str = |key: &str| -> Result<String, String> {
        let s = obj
            .get(key)
            .and_then(Value::as_str)
            .ok_or_else(|| format!("comparator config missing string `{key}`"))?
            .trim();
        if s.is_empty() {
            return Err(format!("comparator config field `{key}` must be non-empty"));
        }
        Ok(s.to_string())
    };
    let req_str_list = |key: &str| -> Result<Vec<String>, String> {
        let arr = obj
            .get(key)
            .and_then(Value::as_array)
            .ok_or_else(|| format!("comparator config missing array `{key}`"))?;
        let mut out = Vec::with_capacity(arr.len());
        let mut seen = BTreeSet::new();
        for item in arr {
            let s = item
                .as_str()
                .ok_or_else(|| format!("comparator config `{key}` must contain only strings"))?
                .trim();
            if s.is_empty() {
                return Err(format!("comparator config `{key}` contains empty string"));
            }
            if !seen.insert(s.to_string()) {
                return Err(format!("comparator config `{key}` contains duplicate `{s}`"));
            }
            out.push(s.to_string());
        }
        Ok(out)
    };

    let challenge_module = req_str("challenge_module")?;
    let solution_module = req_str("solution_module")?;
    if challenge_module == solution_module {
        return Err("challenge_module and solution_module must be distinct".into());
    }
    let theorem_names = req_str_list("theorem_names")?;
    let definition_names = match obj.get("definition_names") {
        None => Vec::new(),
        Some(_) => req_str_list("definition_names")?,
    };
    if theorem_names.is_empty() && definition_names.is_empty() {
        return Err("comparator config must list at least one theorem or definition".into());
    }
    let axioms_vec = req_str_list("permitted_axioms")?;
    let permitted_axioms: BTreeSet<String> = axioms_vec.into_iter().collect();
    let enable_nanoda = obj
        .get("enable_nanoda")
        .and_then(Value::as_bool)
        .ok_or("comparator config missing boolean `enable_nanoda`")?;

    let forbid_classical_choice = match obj.get("forbid_classical_choice") {
        None => false,
        Some(Value::Bool(b)) => *b,
        Some(_) => return Err("comparator config `forbid_classical_choice` must be boolean".into()),
    };
    if forbid_classical_choice && permitted_axioms.contains("Classical.choice") {
        return Err("contradictory config: forbid_classical_choice=true yet Classical.choice is permitted".into());
    }

    let require_non_vacuity = match obj.get("require_non_vacuity") {
        None => Vec::new(),
        Some(_) => req_str_list("require_non_vacuity")?,
    };

    Ok(ComparatorConfig {
        challenge_module,
        solution_module,
        theorem_names,
        definition_names,
        permitted_axioms,
        enable_nanoda,
        forbid_classical_choice,
        require_non_vacuity,
    })
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '\''
}

fn count_bounded_word(text: &str, word: &str) -> usize {
    let mut count = 0usize;
    let mut from = 0usize;
    while let Some(idx) = text[from..].find(word) {
        let start = from + idx;
        let end = start + word.len();
        let before = text[..start].chars().next_back().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        let after = text[end..].chars().next().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        if !before && !after {
            count += 1;
        }
        from = end;
    }
    count
}

fn strip_leading_attrs_and_mods(mut s: &str) -> &str {
    loop {
        s = s.trim_start();
        if let Some(rest) = s.strip_prefix("@[") {
            let mut depth = 1usize;
            let mut end = None;
            for (i, c) in rest.char_indices() {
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
            if let Some(idx) = end {
                s = &rest[idx + 1..];
                continue;
            }
            break;
        }
        let mut matched_mod = false;
        for m in ["private", "protected", "local", "scoped", "noncomputable", "partial", "unsafe", "nonrec"] {
            if let Some(after) = s.strip_prefix(m) {
                if after.chars().next().is_some_and(char::is_whitespace) {
                    s = after;
                    matched_mod = true;
                    break;
                }
            }
        }
        if !matched_mod {
            break;
        }
    }
    s.trim_start()
}

fn count_line_keyword(code: &str, kw: &str) -> usize {
    code.lines()
        .filter(|line| {
            let trimmed = strip_leading_attrs_and_mods(line);
            trimmed
                .strip_prefix(kw)
                .is_some_and(|rest| rest.chars().next().is_some_and(char::is_whitespace))
        })
        .count()
}

/// Scan Lean 4 source code for kernel-bypass attributes, placeholders, and non-constructive axioms.
pub fn scan_lean_bypass_hazards(source: &str, is_solution: bool) -> LeanBypassScan {
    let code = blank_comments_and_strings(source);
    let mut scan = LeanBypassScan::default();

    scan.custom_axioms_or_opaque = count_line_keyword(&code, "axiom") + count_line_keyword(&code, "opaque");
    scan.sorries_or_admits = count_bounded_word(&code, "sorry") + count_bounded_word(&code, "admit");
    scan.native_decide_count = count_bounded_word(&code, "native_decide");
    scan.kernel_reduce_trust_count =
        count_bounded_word(&code, "Lean.ofReduceBool") + count_bounded_word(&code, "Lean.trustCompiler");
    scan.unsafe_count = count_line_keyword(&code, "unsafe")
        + count_bounded_word(&code, "unsafe")
        + count_bounded_word(&code, "unsafeCast");
    scan.io_eval_count = count_line_keyword(&code, "#eval")
        + count_line_keyword(&code, "#exec")
        + count_bounded_word(&code, "run_meta");

    for attr in ["implemented_by", "csimp", "extern", "init"] {
        let mut from = 0usize;
        while let Some(pos) = code[from..].find("@[") {
            let block_start = from + pos;
            if let Some(close) = code[block_start..].find(']') {
                let slice = &code[block_start..block_start + close + 1];
                if count_bounded_word(slice, attr) > 0 {
                    scan.code_replacement_attrs += 1;
                }
                from = block_start + close + 1;
            } else {
                break;
            }
        }
    }

    scan.classical_markers =
        count_bounded_word(&code, "Classical") + count_bounded_word(&code, "classical");
    scan.noncomputable_markers = count_bounded_word(&code, "noncomputable");
    for line in code.lines() {
        let compact: String = line.split_whitespace().collect::<Vec<_>>().join(" ");
        if compact.contains("set_option autoImplicit true") {
            scan.auto_implicit_true += 1;
        }
    }

    // Cross-check with lean_checker's raw-source placeholder scanner for parity.
    if is_solution && has_unsupported_declaration(source) && scan.custom_axioms_or_opaque == 0 && scan.sorries_or_admits == 0 && scan.native_decide_count == 0 {
        scan.hazards.push("lean_checker::has_unsupported_declaration flagged raw token (possibly comment)".into());
    }
    if scan.custom_axioms_or_opaque > 0 {
        scan.hazards.push(format!("custom axiom/opaque declarations: {}", scan.custom_axioms_or_opaque));
    }
    if is_solution && scan.sorries_or_admits > 0 {
        scan.hazards.push(format!("unfinished sorry/admit placeholders in solution: {}", scan.sorries_or_admits));
    }
    if scan.native_decide_count > 0 {
        scan.hazards.push(format!("native_decide uses compiler evaluation: {}", scan.native_decide_count));
    }
    if scan.kernel_reduce_trust_count > 0 {
        scan.hazards.push(format!("trustCompiler/ofReduceBool usage: {}", scan.kernel_reduce_trust_count));
    }
    if scan.code_replacement_attrs > 0 {
        scan.hazards.push(format!("runtime override attributes (@[implemented_by/csimp/extern/init]): {}", scan.code_replacement_attrs));
    }
    if scan.unsafe_count > 0 {
        scan.hazards.push(format!("unsafe declarations/casts: {}", scan.unsafe_count));
    }
    if scan.io_eval_count > 0 {
        scan.hazards.push(format!(
            "io eval markers (#eval/#exec/run_meta): {}",
            scan.io_eval_count
        ));
    }

    scan
}

fn require_lean_ident(kind: &str, name: &str) -> Result<(), String> {
    let ok = !name.is_empty()
        && name.chars().all(is_ident_char)
        && !name.starts_with('.')
        && !name.ends_with('.')
        && !name.contains("..");
    if ok {
        Ok(())
    } else {
        Err(format!("comparator {kind} `{name}` is not a Lean identifier"))
    }
}

/// Resolve the `.lean` source path for `module` inside Lake workspace `root`.
pub fn resolve_module_source(root: &Path, module: &str) -> Option<PathBuf> {
    let rel_lean4 = module_source_rel(module);
    let rel_plain = module.replace('.', "/") + ".lean";
    let candidates = [
        root.join(&rel_lean4),
        root.join(&rel_plain),
        root.join("src").join(&rel_plain),
    ];
    candidates.into_iter().find(|p| p.is_file())
}

/// Collect SHA-256 digests of every workspace `.lean` file in `module`'s transitive import
/// closure (root module excluded), using workspace-aware source resolution.
pub fn module_import_closure(root: &Path, module: &str) -> BTreeMap<String, String> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut stack = vec![module.to_string()];
    let mut out = BTreeMap::new();
    while let Some(m) = stack.pop() {
        let Some(path) = resolve_module_source(root, &m) else {
            continue;
        };
        let Ok(raw) = std::fs::read(&path) else {
            continue;
        };
        if m != module {
            let key = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            out.insert(key, sha256_hex(&raw));
        }
        for imp in lean_imported_modules(&String::from_utf8_lossy(&raw)) {
            if seen.insert(imp.clone()) {
                stack.push(imp);
            }
        }
    }
    out
}

/// Generate a nonce-tagged Lean 4 driver checking Challenge vs Solution declarations in two
/// separate Lean `Environment`s. Rejects non-identifier names, enforces non-circularity,
/// Challenge ownership, strict declaration kinds, structural universe/binder-alpha equality
/// of types and definition values, non-trivial bound non-vacuity witnesses (no `False`
/// hypotheses and no `True`/`PUnit`/`Unit` types), and `Lean.collectAxioms` on every entry
/// in `solution_module`.
pub fn comparator_lean_driver(config: &ComparatorConfig, nonce: &str) -> Result<String, String> {
    require_lean_ident("challenge_module", &config.challenge_module)?;
    require_lean_ident("solution_module", &config.solution_module)?;
    for name in &config.theorem_names {
        require_lean_ident("theorem", name)?;
    }
    for name in &config.definition_names {
        require_lean_ident("definition", name)?;
    }
    for name in &config.require_non_vacuity {
        require_lean_ident("non_vacuity", name)?;
    }

    let mut body = String::new();
    body.push_str("import Lean\n");
    body.push_str("open Lean\n\n");
    body.push_str(
        r#"private def canonExprLevelParams (lparams : List Name) (e : Expr) : Expr :=
  let dummyLevels := (List.range lparams.length).map fun i => Level.param (Name.mkSimple s!"_u{i}")
  e.instantiateLevelParams lparams dummyLevels

private partial def exprAlphaEq : Expr → Expr → Bool
  | .mdata _ a, b => exprAlphaEq a b
  | a, .mdata _ b => exprAlphaEq a b
  | .bvar i, .bvar j => i == j
  | .fvar a, .fvar b => a == b
  | .sort u, .sort v => u.normalize == v.normalize
  | .const n1 ls1, .const n2 ls2 =>
    n1 == n2 && ls1.length == ls2.length &&
      (ls1.zip ls2).all fun (a, b) => a.normalize == b.normalize
  | .app f1 a1, .app f2 a2 => exprAlphaEq f1 f2 && exprAlphaEq a1 a2
  | .lam _ t1 b1 bi1, .lam _ t2 b2 bi2 => bi1 == bi2 && exprAlphaEq t1 t2 && exprAlphaEq b1 b2
  | .forallE _ t1 b1 bi1, .forallE _ t2 b2 bi2 => bi1 == bi2 && exprAlphaEq t1 t2 && exprAlphaEq b1 b2
  | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ => exprAlphaEq t1 t2 && exprAlphaEq v1 v2 && exprAlphaEq b1 b2
  | .lit a, .lit b => a == b
  | .proj s1 i1 e1, .proj s2 i2 e2 => s1 == s2 && i1 == i2 && exprAlphaEq e1 e2
  | _, _ => false

private partial def hasFalseHyp : Expr → Bool
  | .mdata _ b => hasFalseHyp b
  | .forallE _ dom body _ =>
    match dom.consumeMData with
    | .const ``False _ => true
    | _ => hasFalseHyp body
  | _ => false

private partial def isTrivialWitnessType : Expr → Bool
  | .mdata _ b => isTrivialWitnessType b
  | .forallE _ _ b _ => isTrivialWitnessType b
  | .const nm _ => nm == ``True || nm == ``PUnit || nm == ``Unit
  | _ => false

private def collectSortedAxioms (env : Environment) (nm : Name) : IO (List String) := do
  let ctx : Core.Context := { fileName := "<omega_comparator>", fileMap := default }
  let st : Core.State := { env := env }
  match ← ((Core.CoreM.run (Lean.collectAxioms nm) ctx st).toBaseIO) with
  | .ok (axs, _) => return (axs.qsort Name.lt).toList.map toString
  | .error e => throw (IO.userError (← e.toMessageData.toString))

private def resolveTargetNames (envCh envSol : Environment) (chIdx : ModuleIdx) (chMod solMod nm : Name) : IO (Name × ConstantInfo × Name × ConstantInfo) := do
  let qCh := if chMod.isPrefixOf nm then nm else chMod ++ nm
  let qSol := if solMod.isPrefixOf nm then nm else solMod ++ nm
  let (chName, cCh) ←
    match envCh.find? nm with
    | some ci =>
      if envCh.getModuleIdxFor? nm == some chIdx then pure (nm, ci)
      else throw (IO.userError s!"declaration `{nm}` is not owned by challenge module")
    | none =>
      match envCh.find? qCh with
      | some ci =>
        if envCh.getModuleIdxFor? qCh == some chIdx then pure (qCh, ci)
        else throw (IO.userError s!"declaration `{qCh}` is not owned by challenge module")
      | none => throw (IO.userError s!"missing declaration in challenge: {nm}")
  let solCand := if chName == nm then nm else qSol
  let (solName, cSol) ←
    match envSol.find? solCand with
    | some ci => pure (solCand, ci)
    | none =>
      match envSol.find? nm with
      | some ci => pure (nm, ci)
      | none => throw (IO.userError s!"missing declaration in solution: {solCand}")
  return (chName, cCh, solName, cSol)

private def checkTheoremPair (envCh envSol : Environment) (chIdx : ModuleIdx) (chMod solMod nm : Name) : IO (List String) := do
  let (_chName, cCh, solName, cSol) ← resolveTargetNames envCh envSol chIdx chMod solMod nm
  let .thmInfo thCh := cCh
    | throw (IO.userError s!"challenge `{nm}` is not a theorem declaration")
  let .thmInfo thSol := cSol
    | throw (IO.userError s!"solution `{nm}` is not a theorem declaration")
  if thCh.levelParams.length != thSol.levelParams.length then
    throw (IO.userError s!"theorem `{nm}` universe arity mismatch")
  let tCh := canonExprLevelParams thCh.levelParams thCh.type
  let tSol := canonExprLevelParams thSol.levelParams thSol.type
  if !exprAlphaEq tCh tSol then
    throw (IO.userError s!"theorem `{nm}` type does not match challenge")
  collectSortedAxioms envSol solName

private def checkDefPair (envCh envSol : Environment) (chIdx : ModuleIdx) (chMod solMod nm : Name) : IO (List String) := do
  let (_chName, cCh, solName, cSol) ← resolveTargetNames envCh envSol chIdx chMod solMod nm
  let .defnInfo dCh := cCh
    | throw (IO.userError s!"challenge `{nm}` is not a definition")
  let .defnInfo dSol := cSol
    | throw (IO.userError s!"solution `{nm}` is not a definition")
  if dCh.levelParams.length != dSol.levelParams.length then
    throw (IO.userError s!"definition `{nm}` universe arity mismatch")
  if dCh.safety != dSol.safety then
    throw (IO.userError s!"definition `{nm}` safety mismatch")
  let tCh := canonExprLevelParams dCh.levelParams dCh.type
  let tSol := canonExprLevelParams dSol.levelParams dSol.type
  if !exprAlphaEq tCh tSol then
    throw (IO.userError s!"definition `{nm}` type does not match challenge")
  let vCh := canonExprLevelParams dCh.levelParams dCh.value
  let vSol := canonExprLevelParams dSol.levelParams dSol.value
  if !exprAlphaEq vCh vSol then
    throw (IO.userError s!"definition `{nm}` value does not match challenge")
  collectSortedAxioms envSol solName

private def checkNonVacuityPair (envCh envSol : Environment) (chIdx : ModuleIdx) (chMod solMod nm : Name) : IO (List String) := do
  let (_chName, cCh, solName, cSol) ← resolveTargetNames envCh envSol chIdx chMod solMod nm
  if isTrivialWitnessType cCh.type then
    throw (IO.userError s!"non-vacuity witness `{nm}` has trivial True/Unit type")
  if hasFalseHyp cCh.type then
    throw (IO.userError s!"non-vacuity witness `{nm}` has vacuous False hypothesis")
  match cSol with
  | .thmInfo _ | .defnInfo _ => pure ()
  | _ => throw (IO.userError s!"non-vacuity witness `{nm}` in solution must be theorem or def")
  if cCh.levelParams.length != cSol.levelParams.length then
    throw (IO.userError s!"non-vacuity witness `{nm}` universe arity mismatch")
  let tCh := canonExprLevelParams cCh.levelParams cCh.type
  let tSol := canonExprLevelParams cSol.levelParams cSol.type
  if !exprAlphaEq tCh tSol then
    throw (IO.userError s!"non-vacuity witness `{nm}` type does not match challenge")
  if hasFalseHyp tSol then
    throw (IO.userError s!"non-vacuity witness `{nm}` in solution has vacuous False hypothesis")
  collectSortedAxioms envSol solName

"#,
    );
    body.push_str("def main : IO Unit := do\n");
    body.push_str("  initSearchPath (← findSysroot)\n");
    body.push_str(&format!(
        "  let envCh ← importModules #[{{ module := `{0} }}] {{}} 0\n",
        config.challenge_module
    ));
    body.push_str(&format!(
        "  let envSol ← importModules #[{{ module := `{0} }}] {{}} 0\n",
        config.solution_module
    ));
    body.push_str(&format!(
        "  let some chIdx := envCh.getModuleIdx? `{}\n    | throw (IO.userError \"challenge module missing\")\n",
        config.challenge_module
    ));
    body.push_str(&format!(
        "  let some _solIdx := envSol.getModuleIdx? `{}\n    | throw (IO.userError \"solution module missing\")\n",
        config.solution_module
    ));
    body.push_str(&format!(
        "  if (envSol.getModuleIdx? `{}).isSome then\n    throw (IO.userError \"solution module must not import challenge module\")\n",
        config.challenge_module
    ));
    for (idx, thm) in config.theorem_names.iter().enumerate() {
        body.push_str(&format!(
            "  let axs_thm_{idx} ← checkTheoremPair envCh envSol chIdx `{0} `{1} `{thm}\n  IO.println s!\"{nonce}\\tTHM\\t{thm}\\t{{\",\".intercalate axs_thm_{idx}}}\"\n",
            config.challenge_module, config.solution_module
        ));
    }
    for (idx, defn) in config.definition_names.iter().enumerate() {
        body.push_str(&format!(
            "  let axs_def_{idx} ← checkDefPair envCh envSol chIdx `{0} `{1} `{defn}\n  IO.println s!\"{nonce}\\tDEF\\t{defn}\\t{{\",\".intercalate axs_def_{idx}}}\"\n",
            config.challenge_module, config.solution_module
        ));
    }
    for (idx, witness) in config.require_non_vacuity.iter().enumerate() {
        body.push_str(&format!(
            "  let axs_nv_{idx} ← checkNonVacuityPair envCh envSol chIdx `{0} `{1} `{witness}\n  IO.println s!\"{nonce}\\tNV\\t{witness}\\t{{\",\".intercalate axs_nv_{idx}}}\"\n",
            config.challenge_module, config.solution_module
        ));
    }
    body.push_str(&format!("  IO.println s!\"{nonce}\\tEND\\tOK\"\n"));
    body.push_str("\n#eval main\n");
    Ok(body)
}

fn validate_axioms_field(category: &str, name: &str, axs: &str, config: &ComparatorConfig) -> Result<Vec<String>, String> {
    let ax_list: Vec<String> = axs
        .split(',')
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .collect();
    for a in &ax_list {
        if a == "sorryAx" || !config.permitted_axioms.contains(a) {
            return Err(format!("{category} `{name}` uses disallowed axiom `{a}`"));
        }
        if config.forbid_classical_choice && a == "Classical.choice" {
            return Err(format!("{category} `{name}` violates forbid_classical_choice policy"));
        }
    }
    Ok(ax_list)
}

/// Strictly parse nonce-tagged comparator driver stdout, rejecting spoofing, missing entries,
/// duplicate reports, and disallowed axioms across ALL declaration categories.
pub fn parse_comparator_report(
    stdout: &str,
    nonce: &str,
    config: &ComparatorConfig,
    challenge_root_sha256: &str,
    solution_root_sha256: &str,
    nanoda_verified: bool,
) -> Result<ComparatorReport, String> {
    let mut matched_theorems = BTreeMap::new();
    let mut matched_definitions = BTreeMap::new();
    let mut checked_non_vacuity = BTreeMap::new();
    let mut saw_end = false;

    for line in stdout.lines() {
        let Some(rest) = line.strip_prefix(nonce).and_then(|s| s.strip_prefix('\t')) else {
            continue;
        };
        if saw_end {
            return Err("Comparator output continued after END marker".into());
        }
        let cols: Vec<&str> = rest.split('\t').collect();
        match cols.as_slice() {
            ["THM", name, axs] => {
                let ax_list = validate_axioms_field("theorem", name, axs, config)?;
                if matched_theorems.insert((*name).to_string(), ax_list).is_some() {
                    return Err(format!("duplicate theorem report for {name}"));
                }
            }
            ["DEF", name, axs] => {
                let ax_list = validate_axioms_field("definition", name, axs, config)?;
                if matched_definitions.insert((*name).to_string(), ax_list).is_some() {
                    return Err(format!("duplicate definition report for {name}"));
                }
            }
            ["NV", name, axs] => {
                let ax_list = validate_axioms_field("non-vacuity witness", name, axs, config)?;
                if checked_non_vacuity.insert((*name).to_string(), ax_list).is_some() {
                    return Err(format!("duplicate non-vacuity report for {name}"));
                }
            }
            ["END", "OK"] => {
                saw_end = true;
            }
            _ => return Err(format!("malformed comparator report line `{line}`")),
        }
    }

    if !saw_end {
        return Err("comparator driver did not emit END marker".into());
    }
    for t in &config.theorem_names {
        if !matched_theorems.contains_key(t) {
            return Err(format!("missing theorem `{t}` in comparator report"));
        }
    }
    for d in &config.definition_names {
        if !matched_definitions.contains_key(d) {
            return Err(format!("missing definition `{d}` in comparator report"));
        }
    }
    for w in &config.require_non_vacuity {
        if !checked_non_vacuity.contains_key(w) {
            return Err(format!("missing non-vacuity witness `{w}` in comparator report"));
        }
    }
    if config.enable_nanoda && !nanoda_verified {
        return Err("enable_nanoda=true but NanoDa replay did not verify".into());
    }

    Ok(ComparatorReport {
        passed: true,
        matched_theorems,
        matched_definitions,
        checked_non_vacuity,
        challenge_root_sha256: challenge_root_sha256.to_string(),
        solution_root_sha256: solution_root_sha256.to_string(),
        nanoda_verified,
    })
}

/// Run the native comparator inside a Lean Lake workspace `root`, enforcing:
/// - Explicit presence and pre/post SHA-256 immutability of both root `.lean` files and their closures,
/// - Pre-execution bypass-hazard scans on solution root + closure and challenge root,
/// - Separate-environment Challenge vs Solution declaration comparison via `lake env lean`,
/// - Optional `lean4export` + `nanoda_bin` external verification when `enable_nanoda = true`.
pub fn run_lean_comparator(root: &Path, config: &ComparatorConfig) -> Result<ComparatorReport, String> {
    let ch_path = resolve_module_source(root, &config.challenge_module).ok_or_else(|| {
        format!(
            "missing required source file for challenge_module `{}` under `{}`",
            config.challenge_module,
            root.display()
        )
    })?;
    let sol_path = resolve_module_source(root, &config.solution_module).ok_or_else(|| {
        format!(
            "missing required source file for solution_module `{}` under `{}`",
            config.solution_module,
            root.display()
        )
    })?;

    let ch_raw = std::fs::read(&ch_path).map_err(|e| format!("{}: {e}", ch_path.display()))?;
    let sol_raw = std::fs::read(&sol_path).map_err(|e| format!("{}: {e}", sol_path.display()))?;
    let ch_before = sha256_hex(&ch_raw);
    let sol_before = sha256_hex(&sol_raw);
    let ch_closure_before = module_import_closure(root, &config.challenge_module);
    let sol_closure_before = module_import_closure(root, &config.solution_module);

    // Pre-execution source bypass hazard scans
    let ch_scan = scan_lean_bypass_hazards(&String::from_utf8_lossy(&ch_raw), false);
    if ch_scan.custom_axioms_or_opaque > 0
        || ch_scan.native_decide_count > 0
        || ch_scan.kernel_reduce_trust_count > 0
        || ch_scan.code_replacement_attrs > 0
        || ch_scan.unsafe_count > 0
        || ch_scan.io_eval_count > 0
    {
        return Err(format!(
            "challenge_module source bypass hazards detected: {}",
            ch_scan.hazards.join("; ")
        ));
    }

    let check_sol_src = |label: &str, src: &str| -> Result<(), String> {
        let scan = scan_lean_bypass_hazards(src, true);
        if scan.has_hard_hazard() {
            return Err(format!(
                "solution source `{label}` bypass hazards detected: {}",
                scan.hazards.join("; ")
            ));
        }
        if config.forbid_classical_choice && scan.classical_markers > 0 {
            return Err(format!(
                "solution source `{label}` violates forbid_classical_choice ({} Classical markers)",
                scan.classical_markers
            ));
        }
        Ok(())
    };
    check_sol_src(&config.solution_module, &String::from_utf8_lossy(&sol_raw))?;
    for rel in sol_closure_before.keys() {
        let imp_src = std::fs::read_to_string(root.join(rel))
            .map_err(|e| format!("read imported solution source {rel}: {e}"))?;
        check_sol_src(rel, &imp_src)?;
    }

    let out_build = Command::new("lake")
        .args(["build", &config.challenge_module, &config.solution_module])
        .current_dir(root)
        .output()
        .map_err(|e| format!("failed to spawn `lake build`: {e}"))?;
    if !out_build.status.success() {
        return Err(format!(
            "lake build failed:\n{}{}",
            String::from_utf8_lossy(&out_build.stdout),
            String::from_utf8_lossy(&out_build.stderr)
        ));
    }

    let tmp = TempDir::new_in(&root.join(".lake"), "omega-cmp-")?;
    let nonce = format!(
        "OMEGA-CMP-{}",
        &sha256_hex(format!("{}:{}", std::process::id(), config.solution_module).as_bytes())[..16]
    );
    let driver_path = tmp.path().join("ComparatorDriver.lean");
    let driver = comparator_lean_driver(config, &nonce)?;
    std::fs::write(&driver_path, driver.as_bytes())
        .map_err(|e| format!("write driver failed: {e}"))?;

    let out_cmp = Command::new("lake")
        .args(["env", "lean", &driver_path.to_string_lossy()])
        .current_dir(root)
        .output()
        .map_err(|e| format!("failed to run `lake env lean`: {e}"))?;
    if !out_cmp.status.success() {
        return Err(format!(
            "comparator driver failed:\n{}{}",
            String::from_utf8_lossy(&out_cmp.stdout),
            String::from_utf8_lossy(&out_cmp.stderr)
        ));
    }

    let mut nanoda_verified = false;
    if config.enable_nanoda {
        let exporter = std::env::var("COMPARATOR_LEAN4EXPORT").map_err(|_| {
            "enable_nanoda=true requires COMPARATOR_LEAN4EXPORT path to be set".to_string()
        })?;
        let nanoda = std::env::var("COMPARATOR_NANODA").map_err(|_| {
            "enable_nanoda=true requires COMPARATOR_NANODA path to be set".to_string()
        })?;
        let mut exp_args = vec![config.solution_module.clone()];
        exp_args.extend(config.theorem_names.iter().cloned());
        exp_args.extend(config.definition_names.iter().cloned());
        exp_args.extend(config.require_non_vacuity.iter().cloned());
        let exp_out = Command::new(&exporter)
            .args(&exp_args)
            .current_dir(root)
            .output()
            .map_err(|e| format!("failed to run lean4export: {e}"))?;
        if !exp_out.status.success() {
            return Err(format!("lean4export failed: {}", String::from_utf8_lossy(&exp_out.stderr)));
        }
        let exp_file = tmp.path().join("export.ndjson");
        std::fs::write(&exp_file, &exp_out.stdout).map_err(|e| format!("write export failed: {e}"))?;
        let nan_out = Command::new(&nanoda)
            .arg(&exp_file)
            .current_dir(root)
            .output()
            .map_err(|e| format!("failed to run nanoda_bin: {e}"))?;
        if !nan_out.status.success() {
            return Err(format!("nanoda_bin failed: {}", String::from_utf8_lossy(&nan_out.stderr)));
        }
        nanoda_verified = true;
    }

    let ch_after = sha256_hex(&std::fs::read(&ch_path).map_err(|e| format!("{}: {e}", ch_path.display()))?);
    if ch_after != ch_before {
        return Err("challenge root module mutated during comparator verification".into());
    }
    let sol_after = sha256_hex(&std::fs::read(&sol_path).map_err(|e| format!("{}: {e}", sol_path.display()))?);
    if sol_after != sol_before {
        return Err("solution root module mutated during comparator verification".into());
    }
    if module_import_closure(root, &config.challenge_module) != ch_closure_before {
        return Err("challenge import closure mutated during comparator verification".into());
    }
    if module_import_closure(root, &config.solution_module) != sol_closure_before {
        return Err("solution import closure mutated during comparator verification".into());
    }

    let stdout = String::from_utf8_lossy(&out_cmp.stdout);
    parse_comparator_report(&stdout, &nonce, config, &ch_before, &sol_before, nanoda_verified)
}

// ---------------------------------------------------------------------------------------
// Rust Testing & Mutation-Sensitivity Toolkit
// ---------------------------------------------------------------------------------------

/// Summary returned by [`run_mutation_sensitivity_suite`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MutationSuiteSummary {
    pub baseline_passed: bool,
    pub total_mutations: usize,
    pub killed_mutations: usize,
    pub surviving_mutations: Vec<String>,
}

/// Fail-closed mutation-sensitivity harness for Rust checks: verifies that `baseline` returns
/// `Ok(())` on `baseline_input`, and that EVERY boundary-mutated input returns `Err(msg)` whose
/// message contains `expected_err_substring`. Any surviving mutation fails the suite.
pub fn run_mutation_sensitivity_suite<T, F>(
    check_fn: F,
    baseline_input: &T,
    mutations: &[(&str, T, &str)],
) -> Result<MutationSuiteSummary, String>
where
    F: Fn(&T) -> Result<(), String>,
{
    if let Err(err) = check_fn(baseline_input) {
        return Err(format!("baseline input failed unexpectedly: {err}"));
    }
    let mut killed = 0usize;
    let mut survivors = Vec::new();
    for (name, mutated, expected_sub) in mutations {
        match check_fn(mutated) {
            Ok(()) => survivors.push(format!("{name}: unexpectedly PASSED (unfalsifiable check)")),
            Err(err) if !expected_sub.is_empty() && !err.contains(expected_sub) => {
                survivors.push(format!("{name}: failed with `{err}`, expected substring `{expected_sub}`"));
            }
            Err(_) => killed += 1,
        }
    }
    if !survivors.is_empty() {
        return Err(format!("mutation sensitivity failed: {}", survivors.join("; ")));
    }
    Ok(MutationSuiteSummary {
        baseline_passed: true,
        total_mutations: mutations.len(),
        killed_mutations: killed,
        surviving_mutations: Vec::new(),
    })
}

/// Double-run determinism & zero-float verification for machine receipts emitted from Rust.
pub fn verify_double_run_deterministic_json<F>(emit_fn: F) -> Result<(String, usize), String>
where
    F: Fn() -> Result<String, String>,
{
    let run1 = emit_fn()?;
    let run2 = emit_fn()?;
    if run1 != run2 {
        return Err("double-run determinism mismatch: two executions emitted different bytes".into());
    }
    if run1.contains('\r') {
        return Err("CRLF detected in deterministic receipt output (LF-only required)".into());
    }
    let parsed: Value = serde_json::from_str(&run1).map_err(|e| format!("invalid JSON output: {e}"))?;
    fn find_float(v: &Value, path: &str) -> Result<(), String> {
        match v {
            Value::Number(n) if n.as_i64().is_none() && n.as_u64().is_none() => {
                Err(format!("floating-point JSON number {n} forbidden at {path}"))
            }
            Value::Array(arr) => {
                for (i, item) in arr.iter().enumerate() {
                    find_float(item, &format!("{path}[{i}]"))?;
                }
                Ok(())
            }
            Value::Object(map) => {
                for (k, item) in map {
                    find_float(item, &format!("{path}.{k}"))?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
    find_float(&parsed, "$")?;
    Ok((sha256_hex(run1.as_bytes()), run1.len()))
}

/// Defect found by static quality scanning of Rust test files.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RustTestQualityDefect {
    pub kind: String,
    pub detail: String,
}

/// Scan a Rust `#[test]` file for silent-skip / tautology / swallowed-error anti-patterns.
pub fn scan_rust_test_quality(source: &str) -> Vec<RustTestQualityDefect> {
    let mut defects = Vec::new();
    let lines: Vec<&str> = source.lines().collect();

    for (idx, line) in lines.iter().enumerate() {
        let t = line.trim();
        if t.starts_with("//") {
            continue;
        }
        if t == "#[ignore]" || t.starts_with("#[ignore]") {
            defects.push(RustTestQualityDefect {
                kind: "unjustified_ignore".into(),
                detail: format!("line {}: bare #[ignore] without reason string", idx + 1),
            });
        }
        if t.contains("assert!(true)") || t.contains("assert_eq!(true, true)") || t.contains("assert_eq!(1, 1)") {
            defects.push(RustTestQualityDefect {
                kind: "tautological_assert".into(),
                detail: format!("line {}: `{t}`", idx + 1),
            });
        }
        if t.contains("#[test]") {
            // Inspect immediate function signature and body for empty test `{}` or bare `return;`.
            let snippet: String = lines[idx..lines.len().min(idx + 10)]
                .iter()
                .map(|s| s.trim())
                .collect::<Vec<_>>()
                .join(" ");
            if let Some(open_brace) = snippet.find('{') {
                if let Some(close_rel) = snippet[open_brace + 1..].find('}') {
                    let inside = snippet[open_brace + 1..open_brace + 1 + close_rel].trim();
                    if inside.is_empty() || inside == "return;" {
                        defects.push(RustTestQualityDefect {
                            kind: "empty_test_body".into(),
                            detail: format!("line {}: empty or bare-return test body", idx + 1),
                        });
                    }
                }
            }
        }
    }
    defects
}

/// Produce a deterministic JSON summary of built-in self-tests for CLI reporting.
pub fn run_builtin_selftest_json() -> Result<String, String> {
    let baseline_cfg = r#"{
  "challenge_module": "Challenge.EndStatement",
  "solution_module": "Solution.EndStatement",
  "theorem_names": ["ThreeSumApsp.endStatement_theorem_22_3SUM"],
  "definition_names": [],
  "permitted_axioms": ["propext", "Quot.sound"],
  "enable_nanoda": false,
  "forbid_classical_choice": true,
  "require_non_vacuity": ["ThreeSumApsp.dictator_check"]
}"#;
    let mutations: [(&str, &str, &str); 4] = [
        (
            "same_module_bypass",
            r#"{"challenge_module":"SameMod","solution_module":"SameMod","theorem_names":["T"],"permitted_axioms":[],"enable_nanoda":false}"#,
            "distinct",
        ),
        (
            "empty_theorems",
            r#"{"challenge_module":"Ch","solution_module":"Sol","theorem_names":[],"definition_names":[],"permitted_axioms":[],"enable_nanoda":false}"#,
            "at least one theorem or definition",
        ),
        (
            "contradictory_choice_policy",
            r#"{"challenge_module":"Ch","solution_module":"Sol","theorem_names":["T"],"permitted_axioms":["Classical.choice"],"enable_nanoda":false,"forbid_classical_choice":true}"#,
            "contradictory",
        ),
        (
            "nanoda_flag_nonbool",
            r#"{"challenge_module":"Ch","solution_module":"Sol","theorem_names":["T"],"permitted_axioms":[],"enable_nanoda":"yes"}"#,
            "enable_nanoda",
        ),
    ];
    let config_mutations = run_mutation_sensitivity_suite(
        |raw: &&str| parse_comparator_config(raw).map(|_| ()),
        &baseline_cfg,
        &mutations,
    )?;

    let clean_rust_test = "#[test]\nfn good_test() {\n    assert_eq!(2 + 2, 4);\n}\n";
    let bad_empty = "#[test]\nfn empty_test() {}\n";
    let bad_taut = "#[test]\nfn taut() { assert!(true); }\n";
    let bad_ign = "#[ignore]\n#[test]\nfn skipped() { assert_eq!(1, 2); }\n";
    let rust_quality_mutations = run_mutation_sensitivity_suite(
        |src: &&str| {
            let defs = scan_rust_test_quality(src);
            if defs.is_empty() {
                Ok(())
            } else {
                Err(defs.into_iter().map(|d| d.kind).collect::<Vec<_>>().join(","))
            }
        },
        &clean_rust_test,
        &[
            ("empty_test", bad_empty, "empty_test_body"),
            ("tautology_test", bad_taut, "tautological_assert"),
            ("bare_ignore", bad_ign, "unjustified_ignore"),
        ],
    )?;

    let out = J::Obj(vec![
        ("schema".into(), J::str("omega_comparator_selftest_v1")),
        ("config_baseline_passed".into(), J::Bool(config_mutations.baseline_passed)),
        ("config_mutations_killed".into(), J::Int(config_mutations.killed_mutations as i64)),
        ("rust_quality_baseline_passed".into(), J::Bool(rust_quality_mutations.baseline_passed)),
        ("rust_quality_mutations_killed".into(), J::Int(rust_quality_mutations.killed_mutations as i64)),
        ("status".into(), J::str("PASS")),
    ]);
    Ok(out.dumps_indent2() + "\n")
}
