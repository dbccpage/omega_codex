//! Operational check: each DERIVED node's claimed scope is contained in its receipt.
//!
//! OPERATIONAL. This is a consistency check between DAG text and stored receipts. It
//! makes no formal claim and does not rerun Lean. Port of the former
//! `scripts/check_claim_scope_receipts.py`.
//!
//! What is checked.
//! - Claim labels are read from the title and statement of every DERIVED node of
//!   dag/derivation_dag.json by fixed phrase patterns:
//!   * "zero Classical.choice", "Classical.choice-free", "without Classical.choice",
//!     or a title starting "Choice-Free" give the label excludes:Classical.choice;
//!   * "zero sorry" or "zero placeholders" give excludes:sorryAx;
//!   * a parenthesised "(N theorems" or "(N Lean theorems" (optionally after
//!     "Slice ..., ") gives theorem_count:N.
//! - Inventory binding. Before any evidence label is derived, the receipt's dependency
//!   map must be non-empty, hold exactly theorems_checked rows (an integer), and hold a
//!   row for every one of the node's lean_theorems (a non-empty list). Otherwise the node
//!   is refused as INVENTORY_INCOMPLETE: an audit over zero or missing rows is not
//!   evidence that an axiom is absent.
//! - Evidence labels are recomputed from the node's receipt_json: excludes:A when A is
//!   outside the receipt's allowed_axioms and outside every theorem's dependency list;
//!   theorem_count:N when N is the receipt's theorems_checked, or N is the number of the
//!   node's lean_theorems and every one of them has a dependency row in the receipt.
//! - A claim label outside the evidence label set is CLAIM_SCOPE_EXCEEDS_EVIDENCE. A
//!   scoped claim on a node with no receipt, or with a receipt not marked verified, is
//!   refused (RECEIPT_MISSING, RECEIPT_UNVERIFIED): an absent gate is not evidence.
//! - Auditor policy. The axiom auditor (`code/rust/src/wdp_standalone_calculi/
//!   axiom_auditor.rs`, the port of the Python auditor) declares its own ALLOWED_AXIOMS,
//!   read here from its source text, not linked. A Lean module is bound to that auditor
//!   when some DAG node with that lean_module has a `python_module` or an
//!   `artifacts.rust_modules` entry in the auditor's directory (or, for the Rust auditor,
//!   in the Python package it was ported from, which DAG nodes may still name). A node
//!   that claims excludes:A for such a module while the auditor allows A is reported as
//!   AUDITOR_WIDER_THAN_CLAIM; it is refused only with `--strict-auditor`.
//! - A top-level DAG key with a verdict name (verified, status, passed, ...) is refused
//!   as PRODUCER_VERDICT_FIELD: the verdict is computed here, never read.
//! - The top-level claim_hygiene_scope text is read for "N derived", "N theorems" and
//!   "N Lean modules" and compared with the DAG's DERIVED node count, the lean_inventory
//!   theorem total and the lean_inventory module count (GLOBAL_SCOPE_COUNT_MISMATCH).
//!   `--global-advisory` reports these rows as advisories instead.
//! - A receipt_json path that resolves outside the repository root is RECEIPT_MISSING.
//!   Malformed dependency rows are RECEIPT_UNVERIFIED; a malformed lean_inventory is
//!   MALFORMED_DAG.
//!
//! Source: PFP@8050c66900899771766f33e8f5fdd200b7dd9120, adversary_scope_falsifier.json
//! (NOT_SUBSET_FIELDS over claim_scope and evidence_scope) and its four fixture cases.
//!
//! Limits: claim labels come from fixed phrase patterns, matched by hand-written
//! scanners (ASCII digits only). A phrase scoped to named theorems, any other
//! "N ... theorems" count phrase, and any Classical.choice mention not read by the
//! patterns above are listed under unparsed_scope_phrases and not decided. Exit 0 when
//! nothing is refused, 1 when a refusal code fires, 2 on malformed input.
//!
//! AuthorityEffect: None; operational consistency check.

use crate::jsonw::{self, Opts, J};
use crate::jsonx::{self, boundary, chars, digits_at, find_all, find_first, lit_at, py_repr, py_str, skip_ws, text_of, word_at};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

pub const DEFAULT_DAG: &str = "dag/derivation_dag.json";
pub const AUDITOR: &str = "code/rust/src/wdp_standalone_calculi/axiom_auditor.rs";
/// The Python package the Rust auditor was ported from; DAG `python_module` strings name it.
pub const AUDITOR_LEGACY_PACKAGE: &str = "code/python/src/wdp/standalone_calculi/";

pub const REFUSAL_CODES: [&str; 9] = [
    "CLAIM_SCOPE_EXCEEDS_EVIDENCE",
    "RECEIPT_MISSING",
    "RECEIPT_UNVERIFIED",
    "INVENTORY_INCOMPLETE",
    "AUDITOR_WIDER_THAN_CLAIM",
    "GLOBAL_SCOPE_COUNT_MISMATCH",
    "NO_CLAIMS_EXTRACTED",
    "PRODUCER_VERDICT_FIELD",
    "MALFORMED_DAG",
];

/// Expected codes for the anti-hollow probe battery of the mutation census.
pub const PROBE_CODES: [(&str, &str); 3] =
    [("empty", "MALFORMED_DAG"), ("verdict", "PRODUCER_VERDICT_FIELD"), ("flags_for_data", "MALFORMED_DAG")];

const AXIOM_CLAIMS: [(&str, &str); 5] = [
    ("zero Classical.choice", "Classical.choice"),
    ("Classical.choice-free", "Classical.choice"),
    ("without Classical.choice", "Classical.choice"),
    ("zero sorry", "sorryAx"),
    ("zero placeholders", "sorryAx"),
];

/// Whole-key, case-insensitive match of a verdict-bearing key name
/// (from PFP@8050c66 `tower_research/reach/targets.py`, VERDICT_KEY_RE).
pub fn is_verdict_key(key: &str) -> bool {
    let k = key.strip_suffix('\n').unwrap_or(key).to_lowercase();
    if k.contains('\n') {
        return false;
    }
    const WHOLE: [&str; 13] = [
        "verified", "passes", "passed", "valid", "ok", "accepted", "verdict", "outcome", "grade", "status",
        "differential_squared", "certified", "proved",
    ];
    k.starts_with("is_")
        || k.starts_with("has_")
        || k.ends_with("_verified")
        || k.ends_with("_residual")
        || k.ends_with("_anticommute")
        || WHOLE.contains(&k.as_str())
}

/// `^Choice-Free\b`.
fn title_choice_free(t: &[char]) -> Option<usize> {
    let end = lit_at(t, 0, "Choice-Free", false)?;
    boundary(t, end).then_some(end)
}

/// `\((?:Slices? [^,()]*,\s*)?(\d+) (?:Lean )?theorems\b` at `i`: (end, the digits).
fn count_claim_at(t: &[char], i: usize) -> Option<(usize, String)> {
    let open = lit_at(t, i, "(", false)?;
    let tail = |j: usize| -> Option<(usize, String)> {
        let d = digits_at(t, j)?;
        let sp = lit_at(t, d, " ", false)?;
        let rest = match lit_at(t, sp, "Lean ", false).and_then(|k| lit_at(t, k, "theorems", false)) {
            Some(e) => e,
            None => lit_at(t, sp, "theorems", false)?,
        };
        boundary(t, rest).then(|| (rest, text_of(&t[j..d])))
    };
    let with_slice = || -> Option<(usize, String)> {
        let mut j = lit_at(t, open, "Slice", false)?;
        if let Some(k) = lit_at(t, j, "s ", false) {
            j = k;
        } else {
            j = lit_at(t, j, " ", false)?;
        }
        while j < t.len() && !matches!(t[j], ',' | '(' | ')') {
            j += 1;
        }
        let j = lit_at(t, j, ",", false)?;
        tail(skip_ws(t, j))
    };
    with_slice().or_else(|| tail(open))
}

/// `\baxiom-free\b|\bno axioms\b|\bchoice-free\b`, ignoring case.
fn unparsed_at(t: &[char], i: usize) -> Option<usize> {
    ["axiom-free", "no axioms", "choice-free"].iter().find_map(|w| word_at(t, i, w, true))
}

/// `\b\d+ (?:[\w.]+ ){0,3}theorems\b|\bClassical\.choice\b`.
fn unparsed_extra_at(t: &[char], i: usize) -> Option<usize> {
    fn words(t: &[char], j: usize, left: usize) -> Option<usize> {
        if left > 0 {
            let mut k = j;
            while k < t.len() && (jsonx::is_word(t[k]) || t[k] == '.') {
                k += 1;
            }
            if k > j {
                if let Some(e) = lit_at(t, k, " ", false).and_then(|n| words(t, n, left - 1)) {
                    return Some(e);
                }
            }
        }
        let e = lit_at(t, j, "theorems", false)?;
        boundary(t, e).then_some(e)
    }
    let first = || {
        if !boundary(t, i) {
            return None;
        }
        let d = digits_at(t, i)?;
        words(t, lit_at(t, d, " ", false)?, 3)
    };
    first().or_else(|| word_at(t, i, "Classical.choice", false))
}

fn field_text(node: &J, key: &str) -> String {
    node.get(key).map(py_str).unwrap_or_default()
}

/// The PFP NOT_SUBSET_FIELDS predicate: claim labels outside the evidence labels, sorted.
pub fn scope_exceeds<S: AsRef<str>, T: AsRef<str>>(claim_scope: &[S], evidence_scope: &[T]) -> Vec<String> {
    let ev: BTreeSet<&str> = evidence_scope.iter().map(|s| s.as_ref()).collect();
    let out: BTreeSet<String> =
        claim_scope.iter().map(|s| s.as_ref()).filter(|s| !ev.contains(s)).map(String::from).collect();
    out.into_iter().collect()
}

pub fn claim_labels(node: &J) -> BTreeSet<String> {
    let title = field_text(node, "title");
    let statement = field_text(node, "statement");
    let text = chars(&format!("{title}\n{statement}"));
    let mut labels = BTreeSet::new();
    for (phrase, axiom) in AXIOM_CLAIMS {
        if find_first(&text, |t, i| word_at(t, i, phrase, false)).is_some() {
            labels.insert(format!("excludes:{axiom}"));
        }
    }
    if title_choice_free(&chars(&title)).is_some() {
        labels.insert("excludes:Classical.choice".to_string());
    }
    let st = chars(&statement);
    let mut i = 0;
    while i < st.len() {
        match count_claim_at(&st, i) {
            Some((end, n)) => {
                labels.insert(format!("theorem_count:{n}"));
                i = end;
            }
            None => i += 1,
        }
    }
    labels
}

pub fn unparsed_phrases(node: &J) -> Vec<String> {
    let text = chars(&format!("{}\n{}", field_text(node, "title"), field_text(node, "statement")));
    let mut covered: Vec<(usize, usize)> = Vec::new();
    for (phrase, _) in AXIOM_CLAIMS {
        covered.extend(find_all(&text, |t, i| word_at(t, i, phrase, false)));
    }
    covered.extend(find_all(&text, |t, i| count_claim_at(t, i).map(|(e, _)| e)));
    if let Some(end) = title_choice_free(&text) {
        covered.push((0, end));
    }
    let inside = |m: (usize, usize)| covered.iter().any(|&(a, b)| a <= m.0 && m.1 <= b);
    let excerpt = |m: (usize, usize)| -> String {
        let lo = m.0.saturating_sub(60);
        let hi = (m.1 + 20).min(text.len());
        text[lo..hi].iter().map(|&c| if c == '\n' { ' ' } else { c }).collect()
    };
    let mut out = Vec::new();
    let prefix = chars("Classical.");
    for m in find_all(&text, unparsed_at) {
        if text[..m.0].ends_with(&prefix) {
            continue; // parsed by AXIOM_CLAIMS
        }
        if !inside(m) {
            out.push(excerpt(m));
        }
    }
    for m in find_all(&text, unparsed_extra_at) {
        if !inside(m) {
            out.push(excerpt(m));
        }
    }
    out
}

/// None when the receipt's dependency rows bind the node's theorems; else the gap.
pub fn inventory_gap(receipt: &J, node_theorems: &J) -> Option<String> {
    let deps = match receipt.g("dependencies").as_obj() {
        Some(d) if !d.is_empty() => d,
        _ => return Some("receipt has no dependency rows".into()),
    };
    let checked = receipt.g("theorems_checked");
    if checked.as_int() != Some(&BigInt::from(deps.len())) {
        return Some(format!("dependency rows {} != theorems_checked {}", deps.len(), py_repr(checked)));
    }
    let thms = match node_theorems.as_arr() {
        Some(t) if !t.is_empty() => t,
        _ => return Some("node lists no lean_theorems".into()),
    };
    let missing: Vec<String> = thms
        .iter()
        .filter(|t| !matches!(t.as_str(), Some(s) if deps.iter().any(|(k, _)| k == s)))
        .map(py_str)
        .collect();
    if !missing.is_empty() {
        let head: Vec<&str> = missing.iter().take(5).map(|s| s.as_str()).collect();
        return Some(format!("node theorems without a dependency row: {}", head.join(", ")));
    }
    None
}

/// Evidence labels of a receipt for a node's theorems. Err: the receipt is malformed.
pub fn evidence_labels(receipt: &J, node_theorems: &[J]) -> Result<BTreeSet<String>, String> {
    let (deps, allowed) = match (receipt.g("dependencies").as_obj(), receipt.g("allowed_axioms").as_arr()) {
        (Some(d), Some(a)) => (d, a),
        _ => return Err("receipt lacks dependencies or allowed_axioms".into()),
    };
    let mut used: BTreeSet<&str> = BTreeSet::new();
    for a in allowed {
        used.insert(a.as_str().ok_or("receipt allowed_axioms holds a non-string")?);
    }
    for (_, axioms) in deps {
        let row = axioms.as_arr().ok_or("receipt dependency row is not a list of strings")?;
        for a in row {
            used.insert(a.as_str().ok_or("receipt dependency row is not a list of strings")?);
        }
    }
    let mut labels: BTreeSet<String> = ["Classical.choice", "sorryAx", "propext", "Quot.sound"]
        .iter()
        .filter(|a| !used.contains(*a))
        .map(|a| format!("excludes:{a}"))
        .collect();
    if let Some(n) = receipt.g("theorems_checked").as_int() {
        labels.insert(format!("theorem_count:{n}"));
    }
    if !node_theorems.is_empty()
        && node_theorems.iter().all(|t| matches!(t.as_str(), Some(s) if deps.iter().any(|(k, _)| k == s)))
    {
        labels.insert(format!("theorem_count:{}", node_theorems.len()));
    }
    Ok(labels)
}

/// ALLOWED_AXIOMS of the auditor, read from its source text; None if the file or the
/// declaration is absent. The declaration is an unindented line that starts with
/// `ALLOWED_AXIOMS` (after optional `pub`, `const`, `static`) and assigns a bracketed
/// list or set of string literals; this reads the Rust auditor and the Python one alike.
pub fn auditor_allowed(path: &Path) -> Option<BTreeSet<String>> {
    let text = std::fs::read_to_string(path).ok()?;
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        let start = offset;
        offset += line.len();
        let mut head = line;
        for kw in ["pub ", "const ", "static "] {
            head = head.strip_prefix(kw).unwrap_or(head);
        }
        let rest = match head.strip_prefix("ALLOWED_AXIOMS") {
            Some(r) if !r.starts_with(|c: char| jsonx::is_word(c)) => r,
            _ => continue,
        };
        if !rest.contains('=') {
            continue;
        }
        let eq = start + line.find('=')?;
        let body = &text[eq + 1..];
        let open = body.find(|c| matches!(c, '[' | '{' | '('))?;
        let close = match body[open..].chars().next()? {
            '[' => ']',
            '{' => '}',
            _ => ')',
        };
        let mut out = BTreeSet::new();
        let mut it = body[open + 1..].chars();
        while let Some(c) = it.next() {
            if c == close {
                return Some(out);
            }
            if c == '"' || c == '\'' {
                let mut s = String::new();
                for d in it.by_ref() {
                    if d == c {
                        break;
                    }
                    s.push(d);
                }
                out.insert(s);
            }
        }
        return None;
    }
    None
}

/// Lean modules bound to the auditor: a node with that lean_module has a `python_module`
/// or an `artifacts.rust_modules` entry under one of `prefixes`.
pub fn auditor_modules(nodes: &[J], prefixes: &[&str]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for node in nodes {
        let artifacts = node.g("artifacts");
        let under = |s: &str| prefixes.iter().any(|p| s.starts_with(p));
        let by_python = matches!(node.g("python_module").as_str(), Some(s) if under(s));
        let by_rust = artifacts.g("rust_modules").str_items().into_iter().any(under);
        if by_python || by_rust {
            if let Some(m) = artifacts.g("lean_module").as_str() {
                if !m.is_empty() {
                    out.insert(m.to_string());
                }
            }
        }
    }
    out
}

fn first_int(text: &[char], at: impl Fn(&[char], usize) -> Option<(usize, usize)>) -> Option<BigInt> {
    (0..text.len()).find_map(|i| at(text, i)).and_then(|(a, b)| text_of(&text[a..b]).parse().ok())
}

/// `\b(\d+) derived\b|\bDERIVED \((\d+)\)`: the span of the digits.
fn global_derived_at(t: &[char], i: usize) -> Option<(usize, usize)> {
    if !boundary(t, i) {
        return None;
    }
    if let Some(d) = digits_at(t, i) {
        if matches!(lit_at(t, d, " derived", false), Some(e) if boundary(t, e)) {
            return Some((i, d));
        }
    }
    let j = lit_at(t, i, "DERIVED (", false)?;
    let d = digits_at(t, j)?;
    lit_at(t, d, ")", false).map(|_| (j, d))
}

/// `\b(\d+) (?:constructive Lean [\d.]+ )?theorems\b`.
fn global_theorems_at(t: &[char], i: usize) -> Option<(usize, usize)> {
    if !boundary(t, i) {
        return None;
    }
    let d = digits_at(t, i)?;
    let sp = lit_at(t, d, " ", false)?;
    let tail = |j: usize| matches!(lit_at(t, j, "theorems", false), Some(e) if boundary(t, e));
    let long = || {
        let mut j = lit_at(t, sp, "constructive Lean ", false)?;
        let s = j;
        while j < t.len() && (t[j].is_ascii_digit() || t[j] == '.') {
            j += 1;
        }
        if j == s {
            return None;
        }
        lit_at(t, j, " ", false).filter(|&k| tail(k))
    };
    (long().is_some() || tail(sp)).then_some((i, d))
}

/// `\b(\d+) (?:Lean )?modules\b`.
fn global_modules_at(t: &[char], i: usize) -> Option<(usize, usize)> {
    if !boundary(t, i) {
        return None;
    }
    let d = digits_at(t, i)?;
    let sp = lit_at(t, d, " ", false)?;
    let tail = |j: usize| matches!(lit_at(t, j, "modules", false), Some(e) if boundary(t, e));
    (lit_at(t, sp, "Lean ", false).is_some_and(tail) || tail(sp)).then_some((i, d))
}

pub fn global_scope_findings(data: &J) -> Vec<J> {
    let text = match data.get("claim_hygiene_scope").and_then(|s| s.as_obj()) {
        Some(m) => m.iter().map(|(_, v)| py_str(v)).collect::<Vec<_>>().join(" "),
        None => String::new(),
    };
    let text = chars(&text);
    let inventory = data.g("lean_inventory").items();
    let derived = data.g("nodes").items().iter().filter(|n| n.g("bucket").as_str() == Some("DERIVED")).count();
    let theorems: BigInt = inventory.iter().filter_map(|e| e.g("theorems_checked").as_int()).sum();
    let rows = [
        ("derived", first_int(&text, global_derived_at), BigInt::from(derived)),
        ("theorems", first_int(&text, global_theorems_at), theorems),
        ("modules", first_int(&text, global_modules_at), BigInt::from(inventory.len())),
    ];
    let mut out = Vec::new();
    for (key, claimed, actual) in rows {
        if let Some(c) = claimed {
            if c != actual {
                out.push(J::obj([
                    ("code", J::s("GLOBAL_SCOPE_COUNT_MISMATCH")),
                    ("node", J::s("claim_hygiene_scope")),
                    ("label", J::s(key)),
                    ("claimed", J::Int(c)),
                    ("evidence", J::Int(actual)),
                ]));
            }
        }
    }
    out
}

fn str_list<'a>(items: impl IntoIterator<Item = &'a String>) -> J {
    J::arr(items.into_iter().map(|s| J::s(s.clone())))
}

fn posix(p: &Path) -> String {
    p.to_string_lossy().replace('\\', "/")
}

/// Options of `check_dag`.
#[derive(Clone, Debug)]
pub struct Options {
    pub root: PathBuf,
    pub auditor_path: PathBuf,
    pub strict_auditor: bool,
    pub global_advisory: bool,
}

impl Default for Options {
    fn default() -> Self {
        let root = codex_check_common::repo_root();
        Options { auditor_path: root.join(AUDITOR), root, strict_auditor: false, global_advisory: false }
    }
}

fn malformed(mut refusals: Vec<J>, node: J, detail: &str) -> J {
    refusals.push(J::obj([("code", J::s("MALFORMED_DAG")), ("node", node), ("detail", J::s(detail))]));
    J::obj([
        ("refusals", J::Arr(refusals)),
        ("advisories", J::Arr(vec![])),
        ("nodes_with_claims", J::i(0)),
        ("claims", J::i(0)),
    ])
}

/// Return the report object {"refusals": [...], "advisories": [...], ...}. Content
/// problems become refusal rows; nothing here fails on content.
pub fn check_dag(data: &J, opts: &Options) -> J {
    let root = &opts.root;
    let mut refusals: Vec<J> = Vec::new();
    let mut advisories: Vec<J> = Vec::new();
    if let Some(m) = data.as_obj() {
        let keys: BTreeSet<&str> = m.iter().map(|(k, _)| k.as_str()).filter(|k| is_verdict_key(k)).collect();
        for key in keys {
            refusals.push(J::obj([("code", J::s("PRODUCER_VERDICT_FIELD")), ("node", J::Null), ("key", J::s(key))]));
        }
    }
    let nodes = match data.get("nodes").and_then(|n| n.as_arr()) {
        Some(n) if data.as_obj().is_some() && !n.is_empty() && n.iter().all(|x| x.as_obj().is_some()) => n,
        _ => return malformed(refusals, J::Null, "no non-empty node list"),
    };
    let inventory_ok = match data.get("lean_inventory") {
        None => true,
        Some(J::Arr(inv)) => inv.iter().all(|e| {
            e.as_obj().is_some() && e.get("theorems_checked").map_or(true, |t| t.as_int().is_some())
        }),
        Some(_) => false,
    };
    if !inventory_ok {
        return malformed(refusals, J::Null, "no non-empty node list");
    }
    for n in nodes {
        let artifacts_ok = n.get("artifacts").map_or(true, |a| a.as_obj().is_some());
        if !artifacts_ok || n.g("id").as_str().is_none() {
            return malformed(refusals, n.g("id").clone(), "node without id or artifacts object");
        }
    }
    let allowed_by_auditor = auditor_allowed(&opts.auditor_path);
    let mut package = String::new();
    let mut bound: BTreeSet<String> = BTreeSet::new();
    if allowed_by_auditor.is_some() {
        let parent = opts.auditor_path.parent().unwrap_or(Path::new(""));
        package = match (parent.canonicalize(), root.canonicalize()) {
            (Ok(p), Ok(r)) => match p.strip_prefix(&r) {
                Ok(rel) => posix(rel) + "/",
                Err(_) => posix(parent) + "/",
            },
            _ => posix(parent) + "/",
        };
        let mut prefixes = vec![package.as_str()];
        if format!("{package}axiom_auditor.rs") == AUDITOR {
            prefixes.push(AUDITOR_LEGACY_PACKAGE);
        }
        bound = auditor_modules(nodes, &prefixes);
    }
    let auditor_name =
        opts.auditor_path.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let mut claims_total = 0usize;
    let mut nodes_with_claims = 0usize;
    let mut unparsed: Vec<J> = Vec::new();
    let mut receipt_cache: BTreeMap<String, J> = BTreeMap::new();
    for node in nodes {
        if node.g("bucket").as_str() != Some("DERIVED") {
            continue;
        }
        let id = node.g("id").clone();
        let labels = claim_labels(node);
        for t in unparsed_phrases(node) {
            unparsed.push(J::obj([("node", id.clone()), ("text", J::s(t))]));
        }
        if labels.is_empty() {
            continue;
        }
        nodes_with_claims += 1;
        claims_total += labels.len();
        let artifacts = node.g("artifacts");
        let rec_j = artifacts.g("receipt_json").clone();
        let rec_file: Option<(String, PathBuf)> = rec_j.as_str().and_then(|rel| {
            let p = root.join(rel);
            let inside = p.is_file()
                && matches!((p.canonicalize(), root.canonicalize()), (Ok(a), Ok(b)) if a.starts_with(&b));
            inside.then(|| (rel.to_string(), p))
        });
        let (rec_rel, rec_path) = match rec_file {
            Some(x) => x,
            None => {
                refusals.push(J::obj([
                    ("code", J::s("RECEIPT_MISSING")),
                    ("node", id),
                    ("claims", str_list(&labels)),
                    ("receipt", rec_j),
                ]));
                continue;
            }
        };
        if !receipt_cache.contains_key(&rec_rel) {
            match jsonx::parse_file(&rec_path) {
                Ok(r) => {
                    receipt_cache.insert(rec_rel.clone(), r);
                }
                Err(e) => {
                    refusals.push(J::obj([
                        ("code", J::s("RECEIPT_MISSING")),
                        ("node", id),
                        ("receipt", rec_j),
                        ("detail", J::s(e)),
                    ]));
                    continue;
                }
            }
        }
        let receipt = &receipt_cache[&rec_rel];
        if receipt.as_obj().is_none() || receipt.g("verified") != &J::Bool(true) {
            refusals.push(J::obj([("code", J::s("RECEIPT_UNVERIFIED")), ("node", id), ("receipt", rec_j)]));
            continue;
        }
        let empty = J::Arr(vec![]);
        let node_theorems = artifacts.get("lean_theorems").unwrap_or(&empty);
        if let Some(gap) = inventory_gap(receipt, node_theorems) {
            refusals.push(J::obj([
                ("code", J::s("INVENTORY_INCOMPLETE")),
                ("node", id),
                ("receipt", rec_j),
                ("claims", str_list(&labels)),
                ("detail", J::s(gap)),
            ]));
            continue;
        }
        let evidence = match evidence_labels(receipt, node_theorems.items()) {
            Ok(e) => e,
            Err(e) => {
                refusals.push(J::obj([
                    ("code", J::s("RECEIPT_UNVERIFIED")),
                    ("node", id),
                    ("receipt", rec_j),
                    ("detail", J::s(e)),
                ]));
                continue;
            }
        };
        let excess: Vec<&String> = labels.difference(&evidence).collect();
        if !excess.is_empty() {
            refusals.push(J::obj([
                ("code", J::s("CLAIM_SCOPE_EXCEEDS_EVIDENCE")),
                ("node", id.clone()),
                ("receipt", rec_j),
                ("claim_scope", str_list(&labels)),
                ("evidence_scope", str_list(&evidence)),
                ("excess", str_list(excess)),
            ]));
        }
        if let (Some(allowed), Some(module)) = (&allowed_by_auditor, artifacts.g("lean_module").as_str()) {
            if bound.contains(module) {
                let wider: Vec<&String> = labels
                    .iter()
                    .filter(|l| matches!(l.strip_prefix("excludes:"), Some(a) if allowed.contains(a)))
                    .collect();
                if !wider.is_empty() {
                    let row = J::obj([
                        ("code", J::s("AUDITOR_WIDER_THAN_CLAIM")),
                        ("node", id),
                        ("lean_module", J::s(module)),
                        ("auditor", J::s(format!("{package}{auditor_name}"))),
                        ("auditor_allowed_axioms", str_list(allowed)),
                        ("claims", str_list(wider)),
                    ]);
                    if opts.strict_auditor {
                        refusals.push(row);
                    } else {
                        advisories.push(row);
                    }
                }
            }
        }
    }
    if claims_total == 0 {
        refusals.push(J::obj([
            ("code", J::s("NO_CLAIMS_EXTRACTED")),
            ("node", J::Null),
            ("detail", J::s("no DERIVED node carries a parsed scope claim")),
        ]));
    }
    let global = global_scope_findings(data);
    if opts.global_advisory {
        advisories.extend(global);
    } else {
        refusals.extend(global);
    }
    J::obj([
        ("refusals", J::Arr(refusals)),
        ("advisories", J::Arr(advisories)),
        ("nodes_with_claims", J::i(nodes_with_claims)),
        ("claims", J::i(claims_total)),
        ("auditor_bound_modules", str_list(&bound)),
        ("unparsed_scope_phrases", J::Arr(unparsed)),
    ])
}

/// The sorted, de-duplicated codes of a list of rows.
pub fn row_codes(rows: &J) -> Vec<String> {
    let set: BTreeSet<String> = rows.items().iter().filter_map(|r| r.g("code").as_str()).map(String::from).collect();
    set.into_iter().collect()
}

/// The sorted, de-duplicated refusal codes of a report.
pub fn codes(report: &J) -> Vec<String> {
    row_codes(report.g("refusals"))
}

/// Probe entry for the mutation census (anti-hollow battery): the codes on a payload.
pub fn probe_codes(payload: &J) -> Vec<String> {
    codes(&check_dag(payload, &Options::default()))
}

/// Probe entry for the mutation census: the current DAG.
pub fn probe_positive() -> Result<J, String> {
    jsonx::parse_file(&codex_check_common::repo_path(DEFAULT_DAG))
}

// ---------------------------------------------------------------- injections
/// A temporary directory removed on drop.
pub struct TempDir(pub PathBuf);

impl TempDir {
    pub fn new(tag: &str) -> std::io::Result<TempDir> {
        use std::sync::atomic::{AtomicU64, Ordering};
        static N: AtomicU64 = AtomicU64::new(0);
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let name = format!("checks_g05_{tag}_{}_{}_{}", std::process::id(), nanos, N.fetch_add(1, Ordering::SeqCst));
        let p = std::env::temp_dir().join(name);
        std::fs::create_dir_all(&p)?;
        Ok(TempDir(p))
    }
    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The toy fixture the injections corrupt: one DERIVED node, one receipt, optionally an
/// auditor source file. Kept in the library (not only in the tests) so that the mutation
/// census can run each injection against this module's own `check_dag`.
pub mod fixture {
    use super::*;

    pub const AUDITOR_SRC: &str = "ALLOWED_AXIOMS = {\"propext\", \"Quot.sound\", \"Classical.choice\"}\n";

    pub fn receipt() -> J {
        jsonx::parse(
            r#"{"verified": true, "source": "lean4/Toy.lean", "theorems_checked": 2,
                "allowed_axioms": ["Quot.sound", "propext"], "dependencies": {"a": ["propext"], "b": []}}"#,
        )
        .expect("fixture receipt")
    }

    pub fn dag() -> J {
        jsonx::parse(
            r#"{"claim_hygiene_scope": {"supports": "1 derived result checked by 2 theorems across 1 Lean modules."},
                "lean_inventory": [{"module": "Toy", "theorems_checked": 2}],
                "nodes": [{"id": "DER-1", "bucket": "DERIVED", "title": "Toy",
                           "statement": "Toy (2 theorems, zero sorry, zero Classical.choice): a toy.",
                           "python_module": null,
                           "artifacts": {"lean_module": "Toy", "receipt_json": "docs/toy_verification.json",
                                         "lean_theorems": ["a", "b"], "python_checks": []}}]}"#,
        )
        .expect("fixture dag")
    }

    /// The only node of a fixture DAG.
    pub fn node_mut(dag: &mut J) -> &mut J {
        &mut dag.get_mut("nodes").and_then(|n| n.as_arr_mut()).expect("fixture nodes")[0]
    }

    /// The fixture DAG with top-level fields of its node replaced.
    pub fn with_node(changes: &[(&str, J)]) -> J {
        let mut d = dag();
        for (k, v) in changes {
            node_mut(&mut d).set(k, v.clone());
        }
        d
    }

    /// The fixture DAG with fields of its node (first list) and of the node's artifacts replaced.
    pub fn with_node_artifacts(changes: &[(&str, J)], artifacts: &[(&str, J)]) -> J {
        let mut d = with_node(changes);
        for (k, v) in artifacts {
            if let Some(a) = node_mut(&mut d).get_mut("artifacts") {
                a.set(k, v.clone());
            }
        }
        d
    }

    pub fn auditor_dag() -> J {
        with_node(&[("python_module", J::s("pkg/toy.py"))])
    }

    #[derive(Clone)]
    pub struct Run {
        pub dag: J,
        pub receipt: J,
        pub auditor: bool,
        pub strict: bool,
        pub write_receipt: bool,
        pub global_advisory: bool,
    }

    impl Default for Run {
        fn default() -> Self {
            Run { dag: dag(), receipt: receipt(), auditor: false, strict: false, write_receipt: true, global_advisory: false }
        }
    }

    /// Write the fixture into a fresh temporary root and run `check_dag` there.
    pub fn run(r: &Run) -> J {
        let tmp = TempDir::new("claim_scope").expect("temp dir");
        let root = tmp.path();
        std::fs::create_dir_all(root.join("docs")).expect("docs dir");
        if r.write_receipt {
            std::fs::write(root.join("docs/toy_verification.json"), jsonw::dumps(&r.receipt, Opts::default()))
                .expect("write receipt");
        }
        let auditor_path = root.join("pkg/axiom_auditor.py");
        if r.auditor {
            std::fs::create_dir_all(root.join("pkg")).expect("pkg dir");
            std::fs::write(&auditor_path, AUDITOR_SRC).expect("write auditor");
        }
        check_dag(
            &r.dag,
            &Options { root: root.to_path_buf(), auditor_path, strict_auditor: r.strict, global_advisory: r.global_advisory },
        )
    }

    pub fn codes_of(r: &Run) -> Vec<String> {
        codes(&run(r))
    }
}

/// One declared refusal code and one corrupted input; `census_entry` must then emit
/// exactly that code.
pub struct Injection {
    pub code: &'static str,
    pub name: &'static str,
    pub payload: J,
}

fn fixture_payload(r: &fixture::Run) -> J {
    J::obj([(
        "fixture",
        J::obj([
            ("dag", r.dag.clone()),
            ("receipt", r.receipt.clone()),
            ("auditor", J::Bool(r.auditor)),
            ("strict", J::Bool(r.strict)),
            ("write_receipt", J::Bool(r.write_receipt)),
            ("global_advisory", J::Bool(r.global_advisory)),
        ]),
    )])
}

/// Entry point for the mutation census: payload in, refusal codes out. A payload
/// `{"fixture": {dag, receipt, auditor, strict, write_receipt, global_advisory}}` is
/// written into a fresh temporary root and checked there; any other payload is taken as
/// a DAG and checked against this repository (`probe_codes`).
pub fn census_entry(payload: &J) -> Vec<String> {
    let spec = match payload.as_obj() {
        Some(m) if m.len() == 1 && m[0].0 == "fixture" && m[0].1.as_obj().is_some() => &m[0].1,
        _ => return probe_codes(payload),
    };
    let flag = |k: &str, default: bool| match spec.get(k) {
        Some(J::Bool(b)) => *b,
        _ => default,
    };
    fixture::codes_of(&fixture::Run {
        dag: spec.get("dag").cloned().unwrap_or_else(fixture::dag),
        receipt: spec.get("receipt").cloned().unwrap_or_else(fixture::receipt),
        auditor: flag("auditor", false),
        strict: flag("strict", false),
        write_receipt: flag("write_receipt", true),
        global_advisory: flag("global_advisory", false),
    })
}

/// The injections of the former tests/test_check_claim_scope_receipts.py (its INJECTIONS
/// list), as data: one or more corrupted fixtures per declared refusal code.
pub fn injections() -> Vec<Injection> {
    use fixture::*;
    fn set(mut j: J, k: &str, v: J) -> J {
        j.set(k, v);
        j
    }
    fn strs(items: &[&str]) -> J {
        J::arr(items.iter().map(|s| J::s(*s)))
    }
    let inj = |code, name, run: Run| Injection { code, name, payload: fixture_payload(&run) };
    vec![
        inj(
            "CLAIM_SCOPE_EXCEEDS_EVIDENCE",
            "receipt_allows_choice",
            Run { receipt: set(receipt(), "allowed_axioms", strs(&["Classical.choice", "propext"])), ..Run::default() },
        ),
        inj(
            "CLAIM_SCOPE_EXCEEDS_EVIDENCE",
            "theorem_count_overclaim",
            Run { dag: with_node(&[("statement", J::s("Toy (3 theorems): a toy."))]), ..Run::default() },
        ),
        inj("RECEIPT_MISSING", "receipt_file_absent", Run { write_receipt: false, ..Run::default() }),
        inj(
            "RECEIPT_UNVERIFIED",
            "receipt_verified_false",
            Run { receipt: set(receipt(), "verified", J::Bool(false)), ..Run::default() },
        ),
        inj(
            "INVENTORY_INCOMPLETE",
            "receipt_with_no_dependency_rows",
            Run { receipt: set(receipt(), "dependencies", J::Obj(vec![])), ..Run::default() },
        ),
        inj(
            "INVENTORY_INCOMPLETE",
            "node_theorems_absent_from_receipt",
            Run {
                dag: with_node_artifacts(
                    &[("statement", J::s("Toy (zero Classical.choice): x"))],
                    &[("lean_theorems", strs(&["zzz", "yyy"]))],
                ),
                ..Run::default()
            },
        ),
        inj(
            "AUDITOR_WIDER_THAN_CLAIM",
            "auditor_allows_choice_strict",
            Run { dag: auditor_dag(), auditor: true, strict: true, ..Run::default() },
        ),
        inj(
            "GLOBAL_SCOPE_COUNT_MISMATCH",
            "stale_global_count",
            Run {
                dag: set(dag(), "claim_hygiene_scope", J::obj([("supports", J::s("75 derived results."))])),
                ..Run::default()
            },
        ),
        inj(
            "NO_CLAIMS_EXTRACTED",
            "claims_removed",
            Run { dag: with_node(&[("statement", J::s("Toy: a toy."))]), ..Run::default() },
        ),
        inj(
            "PRODUCER_VERDICT_FIELD",
            "verified_flag_added",
            Run { dag: set(dag(), "verified", J::Bool(true)), ..Run::default() },
        ),
        Injection { code: "MALFORMED_DAG", name: "empty_object", payload: J::Obj(vec![]) },
    ]
}

// ---------------------------------------------------------------- command line
const USAGE: &str = "usage: check_claim_scope_receipts [-h] [--dag DAG] [--strict-auditor] [--global-advisory]";

pub fn main(args: &[String]) -> i32 {
    let mut dag_path = codex_check_common::repo_path(DEFAULT_DAG);
    let mut opts = Options::default();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--strict-auditor" => opts.strict_auditor = true,
            "--global-advisory" => opts.global_advisory = true,
            "--dag" => match it.next() {
                Some(p) => dag_path = PathBuf::from(p),
                None => {
                    eprintln!("{USAGE}\ncheck_claim_scope_receipts: error: argument --dag: expected one argument");
                    return 2;
                }
            },
            "-h" | "--help" => {
                println!("{USAGE}\n\nOperational check: each DERIVED node's claimed scope is contained in its receipt.");
                return 0;
            }
            other => match other.strip_prefix("--dag=") {
                Some(p) => dag_path = PathBuf::from(p),
                None => {
                    eprintln!("{USAGE}\ncheck_claim_scope_receipts: error: unrecognized arguments: {other}");
                    return 2;
                }
            },
        }
    }
    let data = match jsonx::parse_file(&dag_path) {
        Ok(d) => d,
        Err(e) => {
            let rep = J::obj([("refusals", J::arr([J::obj([("code", J::s("MALFORMED_DAG")), ("detail", J::s(e))])]))]);
            println!("{}", jsonw::dumps(&rep, Opts::default()));
            return 2;
        }
    };
    let mut report = check_dag(&data, &opts);
    report.set("label", J::s("OPERATIONAL"));
    let cs = codes(&report);
    report.set("refusal_codes", str_list(&cs));
    println!("{}", jsonw::dumps(&report, Opts { indent: Some(1), ensure_ascii: true, sort_keys: true }));
    if cs.iter().any(|c| c == "MALFORMED_DAG") {
        return 2;
    }
    let refused = !report.g("refusals").items().is_empty();
    println!("{}", if refused { "REFUSED" } else { "PASS" });
    if refused {
        1
    } else {
        0
    }
}
