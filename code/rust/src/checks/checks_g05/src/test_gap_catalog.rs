//! Test gap catalog generator. Port of the former `scripts/generate_test_gap_catalog.py`.
//!
//! Merges the two adversary reviews of the derivation DAG nodes into
//! `dag/test_gap_catalog.json` and `dag/test_gap_catalog.md`. It is a bookkeeping
//! generator: it counts and lists prescriptions written by the reviewers and reads the
//! execution state of gated checks from the tripartite audit. It runs no test and checks
//! no mathematics.
//!
//! Inputs: `dag/derivation_dag.json`, `dag/tripartite_correspondence_audit.json`, the
//! previous `dag/test_gap_catalog.json` (the per-node review text is carried forward from
//! it), and `dag/wdp_adversarial_critiques.json` (keys `ADV1_WDP_CRITIQUES` and
//! `ADV2_WDP_NODES`, the data of the former `scripts/wdp_adversarial_critiques.py`), which
//! overrides the carried text node by node.
//!
//! Differences from the Python script, stated plainly:
//! - The Python script could also import `.agents/teamwork/challenger_adv_1/
//!   generate_adversarial_handoff.py` when that untracked directory existed. That branch
//!   is not ported; when the directory is present this generator stops with an error
//!   rather than silently using the carried text.
//! - Rust code counts. A node whose `artifacts.rust_modules` lists a path that exists on
//!   disk is treated as having standalone executable mechanization, so it is not "meta
//!   validation only" and does not get the "missing executable property tests" line, even
//!   when its registered checks validate Lean artifacts only. The JSON keys are
//!   `standalone_rust_mechanization` and `rust_checks`. The adversary table can supply
//!   either Rust check paths or the historical `standalone_python_mechanization` flag.
//! - The meta-validation checks are recognised by the file stems in `META_STEMS`,
//!   regardless of directory or extension.
//! - Percentages are rounded half-to-even from the exact ratio, not from a binary float.
//! - `--out-dir DIR` (not in the Python script) writes the two files elsewhere.
//!
//! Nodes without either adversary's inputs are marked pending review.
//! The fixed prose of the claim-hygiene
//! summary and of the systemic vulnerabilities (read from
//! `dag/test_gap_catalog_static.json`) is historical text with numbers that this
//! generator does not recompute.

use crate::jsonw::{self, Opts, J};
use crate::jsonx::{self, chars, find_all, find_first, lit_at, py_repr, py_str, skip_ws, text_of, word_at};
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};

pub const STATIC_PATH: &str = "dag/test_gap_catalog_static.json";
pub const CRITIQUES_PATH: &str = "dag/wdp_adversarial_critiques.json";
pub const VERIFIED_EXECUTION: &str = "MUTATION_EXECUTION_VERIFIED";
const ADV1_TAG: &str = "[Adversary 1 - Formal Soundness]";
const ADV2_TAG: &str = "[Adversary 2 - Mechanization]";
const META_STEMS: [&str; 6] = [
    "check_primitive_difference",
    "check_admission_replay",
    "priced_observation_digests",
    "test_priced_observation_mutations",
    "test_ready_intake_receipts",
    "test_ready_followup_evidence",
];

/// Forbidden phrases of the project claim hygiene rules, in match order. A space stands
/// for one or more whitespace characters.
const FORBIDDEN: [&str; 27] = [
    "metaphysics",
    "ontology",
    "philosophy",
    "philosophical",
    "proves",
    "prove",
    "proved",
    "proving",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
    "gpt",
    "gemini",
    "claude",
    "chatgpt",
    "openai",
    "anthropic",
];

const EXECUTION_WORDS: [&str; 6] = ["execution", "executed", "executing", "run", "runs", "running"];

/// Words that ask for coverage, not only for a run.
const COVERAGE_WORDS: &[&str] = &[
    "add", "adds", "adding", "added", "new", "write", "writes", "writing", "create", "creates", "creating", "extend",
    "extends", "extending", "introduce", "introducing", "implement", "implementing", "test", "tests", "fixture",
    "fixtures", "pipeline", "case", "cases", "boundary", "property", "properties", "harness", "mutant", "mutants",
    "scenario", "scenarios",
];

/// `\b<phrase>\b` ignoring case, where a space in `phrase` matches `\s+`.
fn phrase_at(t: &[char], i: usize, phrase: &str) -> Option<usize> {
    if !phrase.contains(' ') {
        return word_at(t, i, phrase, true);
    }
    if !jsonx::boundary(t, i) {
        return None;
    }
    let mut j = i;
    for (k, part) in phrase.split(' ').enumerate() {
        if k > 0 {
            let w = skip_ws(t, j);
            if w == j {
                return None;
            }
            j = w;
        }
        j = lit_at(t, j, part, true)?;
    }
    jsonx::boundary(t, j).then_some(j)
}

/// The forbidden terms found in `text`, as written there, de-duplicated and sorted.
pub fn hygiene_violations(text: &str) -> BTreeSet<String> {
    let t = chars(text);
    find_all(&t, |t, i| FORBIDDEN.iter().find_map(|p| phrase_at(t, i, p)))
        .into_iter()
        .map(|(a, b)| text_of(&t[a..b]))
        .collect()
}

pub fn assert_claim_hygiene(text: &str, context: &str) -> Result<(), String> {
    let found = hygiene_violations(text);
    if found.is_empty() {
        return Ok(());
    }
    let listed: Vec<String> = found.iter().map(|s| jsonx::py_repr_str(s)).collect();
    Err(format!("Claim hygiene violation in {context}: forbidden term(s) {{{}}}", listed.join(", ")))
}

fn has_any_word(t: &[char], words: &[&str]) -> bool {
    find_first(t, |t, i| words.iter().find_map(|w| word_at(t, i, w, true))).is_some()
}

/// True when an item asks only that registered checks be executed.
///
/// The named check paths are removed first (they contain the word "test"); what remains
/// must contain an execution word and no coverage word.
pub fn is_execution_only(item: &str, named: &[String]) -> bool {
    let mut by_len: Vec<&String> = named.iter().collect();
    by_len.sort_by_key(|c| std::cmp::Reverse(c.chars().count()));
    let mut rest = item.to_string();
    for check in by_len {
        if !check.is_empty() {
            rest = rest.replace(check.as_str(), " ");
        }
    }
    let t = chars(&rest);
    has_any_word(&t, &EXECUTION_WORDS) && !has_any_word(&t, COVERAGE_WORDS)
}

/// An existing test named by an adversary item that asks only for its execution.
#[derive(Clone, Debug, PartialEq)]
pub struct Existing {
    pub item: String,
    pub checks: Vec<String>,
}

/// Separate missing tests from existing tests whose execution evidence is in question.
///
/// An item that names one of the node's own registered checks and asks only for its
/// execution does not describe a missing test. Every other item stays missing, including
/// a mixed prescription that asks for a new or extended test as well as a run.
pub fn split_existing_execution_items(items: &[String], node_checks: &[String]) -> (Vec<String>, Vec<Existing>) {
    let mut missing = Vec::new();
    let mut existing = Vec::new();
    for item in items {
        // Historical adversary notes cite the test's path before the Rust layout move.
        // Keep the original quotation and return the path actually registered on the node.
        let current_item = item.replace("code/rust/checks/", "code/rust/src/checks/");
        let mut named = Vec::new();
        let mut matched_paths = Vec::new();
        for check in node_checks {
            let path = check.replace("code/rust/checks/", "code/rust/src/checks/");
            if current_item.contains(&path) {
                named.push(check.clone());
                matched_paths.push(path);
            }
        }
        if !named.is_empty() && is_execution_only(&current_item, &matched_paths) {
            existing.push(Existing { item: item.clone(), checks: named });
        } else {
            missing.push(item.clone());
        }
    }
    (missing, existing)
}

fn evidence_row(check: &str, item: &str, status: &J, sufficient: bool) -> J {
    J::obj([
        ("check", J::s(check)),
        ("item", J::s(item)),
        ("execution_status", status.clone()),
        ("sufficient", J::Bool(sufficient)),
    ])
}

/// Execution state per existing check, read from the audit's gated_checks.
///
/// A gated check is verified only by a current, clean receipt (status
/// MUTATION_EXECUTION_VERIFIED). An ungated check is registered, not executed by the
/// audit, and no receipt is kept for it.
pub fn execution_evidence(existing: &[Existing], audit_node: &J, node_checks: &[String]) -> Vec<J> {
    // Later rows for the same check replace earlier ones and keep the first position.
    let mut gated: Vec<(String, &J)> = Vec::new();
    for r in audit_node.g("facets").g("mechanization").g("gated_checks").items() {
        let name = py_str(r.g("check"));
        match gated.iter_mut().find(|(k, _)| *k == name) {
            Some(slot) => slot.1 = r,
            None => gated.push((name, r)),
        }
    }
    let verified = J::s(VERIFIED_EXECUTION);
    let mut rows = Vec::new();
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for entry in existing {
        for check in &entry.checks {
            match gated.iter().find(|(k, _)| k == check) {
                Some((_, rec)) => {
                    rows.push(evidence_row(check, &entry.item, rec.g("status"), rec.g("status") == &verified))
                }
                None => rows.push(evidence_row(check, &entry.item, &J::s("UNGATED_NOT_EXECUTED_BY_AUDIT"), false)),
            }
            seen.insert(check);
        }
    }
    // a gated check is listed even when no adversary item names it: a skipped run is the gap
    for (check, rec) in &gated {
        if node_checks.contains(check) && !seen.contains(check.as_str()) {
            rows.push(evidence_row(check, "Gated suite execution evidence.", rec.g("status"), rec.g("status") == &verified));
        }
    }
    rows
}

/// Split an Adversary 1 text "Unit: (1) a; (2) b" into its items.
pub fn parse_adv1_items(text: &str, prefix: &str) -> Vec<String> {
    let t = chars(text);
    let start = match lit_at(&t, 0, prefix, true).and_then(|j| lit_at(&t, j, ":", false)) {
        Some(j) => skip_ws(&t, j),
        None => 0,
    };
    let cleaned: String = text_of(&t[start..]).trim().to_string();
    if !(cleaned.contains("(1)") && cleaned.contains("(2)")) {
        return vec![cleaned];
    }
    // split on `;?\s*\(\d+\)\s*`
    let c = chars(&cleaned);
    let seps = find_all(&c, |t, i| {
        let try_from = |j: usize| -> Option<usize> {
            let j = lit_at(t, skip_ws(t, j), "(", false)?;
            let d = jsonx::digits_at(t, j)?;
            Some(skip_ws(t, lit_at(t, d, ")", false)?))
        };
        match lit_at(t, i, ";", false) {
            Some(j) => try_from(j).or_else(|| try_from(i)),
            None => try_from(i),
        }
    });
    let mut parts = Vec::new();
    let mut pos = 0;
    for (a, b) in seps {
        parts.push(text_of(&c[pos..a]));
        pos = b;
    }
    parts.push(text_of(&c[pos..]));
    parts.iter().filter(|p| !p.trim().is_empty()).map(|p| p.trim().trim_end_matches(';').to_string()).collect()
}

/// The inputs of the synthesis.
pub struct Inputs {
    pub dag: J,
    pub audit: J,
    pub adv1: HashMap<String, J>,
    pub adv2: HashMap<String, J>,
}

fn tagged(entry: &J, key: &str, tag: &str) -> Vec<String> {
    let strip = format!("{tag} ");
    entry.g(key).str_items().into_iter().filter(|x| x.contains(tag)).map(|x| x.replace(&strip, "")).collect()
}

fn rejoin(label: &str, items: &[String]) -> String {
    match items.len() {
        0 => String::new(),
        1 => format!("{label}: {}", items[0]),
        _ => {
            let numbered: Vec<String> = items.iter().enumerate().map(|(i, it)| format!("({}) {it}", i + 1)).collect();
            format!("{label}: {}", numbered.join("; "))
        }
    }
}

pub fn load_inputs(root: &Path) -> Result<Inputs, String> {
    let dag = jsonx::parse_file(&root.join("dag/derivation_dag.json"))?;
    let audit = jsonx::parse_file(&root.join("dag/tripartite_correspondence_audit.json"))?;
    let adv1_dir = root.join(".agents/teamwork/challenger_adv_1");
    let adv2_cat = root.join(".agents/teamwork/challenger_adv_2/test_gap_catalog_adv2.json");
    if adv1_dir.join("generate_adversarial_handoff.py").is_file() && adv2_cat.is_file() {
        return Err(
            "the .agents/teamwork adversary handoff files are present; importing the Python handoff generator is not ported"
                .into(),
        );
    }
    let existing = jsonx::parse_file(&root.join("dag/test_gap_catalog.json"))?;
    let mut adv1: HashMap<String, J> = HashMap::new();
    let mut adv2: HashMap<String, J> = HashMap::new();
    if let Some(nodes) = existing.g("nodes").as_obj() {
        for (nid, entry) in nodes {
            let a1 = entry.g("adversary_1_findings");
            let text = |k: &str| a1.get(k).cloned().unwrap_or_else(|| J::s(""));
            adv1.insert(
                nid.clone(),
                J::obj([
                    ("soundness", text("soundness_critique")),
                    ("prose_vs_code", text("prose_vs_code")),
                    ("boundaries_assumptions", text("boundaries_and_assumptions")),
                    ("missing_unit", J::s(rejoin("Unit", &tagged(entry, "missing_unit_tests", ADV1_TAG)))),
                    ("missing_integration", J::s(rejoin("Integration", &tagged(entry, "missing_integration_tests", ADV1_TAG)))),
                    ("missing_e2e", J::s(rejoin("End-to-End", &tagged(entry, "missing_end_to_end_tests", ADV1_TAG)))),
                    ("missing_mutation", J::s(rejoin("Mutation", &tagged(entry, "missing_mutation_tests", ADV1_TAG)))),
                ]),
            );
            let list = |k: &str| J::arr(tagged(entry, k, ADV2_TAG).into_iter().map(J::s));
            adv2.insert(
                nid.clone(),
                J::obj([
                    ("id", J::s(nid.clone())),
                    ("integration_seams", entry.g("adversary_2_findings").g("integration_seams").clone()),
                    ("current_coverage", entry.get("current_coverage").cloned().unwrap_or_else(|| J::Obj(vec![]))),
                    ("missing_unit_tests", list("missing_unit_tests")),
                    ("missing_integration_tests", list("missing_integration_tests")),
                    ("missing_end_to_end_tests", list("missing_end_to_end_tests")),
                    ("missing_mutation_tests", list("missing_mutation_tests")),
                ]),
            );
        }
    }
    // Ingest the dual-adversary critiques for the WDP and One Way of Seeing nodes
    let crit = jsonx::parse_file(&root.join(CRITIQUES_PATH))?;
    for (key, target) in [("ADV1_WDP_CRITIQUES", &mut adv1), ("ADV2_WDP_NODES", &mut adv2)] {
        let m = crit.g(key).as_obj().ok_or_else(|| format!("{CRITIQUES_PATH}: missing object {key}"))?;
        for (nid, v) in m {
            target.insert(nid.clone(), v.clone());
        }
    }
    Ok(Inputs { dag, audit, adv1, adv2 })
}

fn is_meta_check(check: &str) -> bool {
    let name = check.rsplit('/').next().unwrap_or(check);
    let stem = name.split('.').next().unwrap_or(name);
    META_STEMS.contains(&stem)
}

/// Does the node record Rust code that exists on disk (`artifacts.rust_modules`)?
pub fn has_rust_modules(node: &J, root: &Path) -> bool {
    node.g("artifacts").g("rust_modules").str_items().into_iter().any(|p| !p.is_empty() && root.join(p).exists())
}

fn first_chars(s: &str, n: usize) -> String {
    s.chars().take(n).collect()
}

fn or_empty(v: Option<&J>) -> J {
    v.cloned().unwrap_or_else(|| J::s(""))
}

fn count_where(nodes: &[(String, J)], f: impl Fn(&J) -> bool) -> J {
    J::i(nodes.iter().filter(|(_, n)| f(n)).count())
}

/// Build the catalog object. `generated_at` is the timestamp text to record.
pub fn synthesize_catalog(root: &Path, generated_at: &str) -> Result<J, String> {
    let inp = load_inputs(root)?;
    let fixed = jsonx::parse_file(&root.join(STATIC_PATH))?;
    let audit_by_id: HashMap<&str, &J> =
        inp.audit.g("nodes").items().iter().filter_map(|n| n.g("id").as_str().map(|id| (id, n))).collect();
    let empty = J::Obj(vec![]);

    let mut nodes_out: Vec<(String, J)> = Vec::new();
    let mut index: HashMap<String, usize> = HashMap::new();
    let (mut tot_unit, mut tot_integ, mut tot_e2e, mut tot_mut) = (0usize, 0usize, 0usize, 0usize);
    let (mut tot_sufficient, mut tot_insufficient) = (0usize, 0usize);

    for node in inp.dag.g("nodes").items() {
        let nid = node.g("id").as_str().ok_or("a DAG node has no string id")?.to_string();
        let audit_node = audit_by_id.get(nid.as_str()).copied().unwrap_or(&empty);
        let adv1_c = inp.adv1.get(&nid).unwrap_or(&empty);
        let adv2_c = inp.adv2.get(&nid).unwrap_or(&empty);
        let categories = [
            ("missing_unit", "Unit", "missing_unit_tests"),
            ("missing_integration", "Integration", "missing_integration_tests"),
            ("missing_e2e", "End-to-End", "missing_end_to_end_tests"),
            ("missing_mutation", "Mutation", "missing_mutation_tests"),
        ];
        let review_pending = ["soundness", "prose_vs_code", "boundaries_assumptions"]
            .iter().all(|key| !adv1_c.g(key).truthy())
            && categories.iter().all(|(a1, prefix, a2)| adv2_c.g(a2).items().is_empty()
                && parse_adv1_items(adv1_c.g(a1).text(), prefix).iter().all(|item| item.is_empty()));
        let artifacts = node.g("artifacts");
        let node_checks: Vec<String> = artifacts.g("rust_checks").str_items().into_iter().map(String::from).collect();
        let rust = has_rust_modules(node, root);

        let mut lists: Vec<Vec<String>> = Vec::new();
        let mut existing: Vec<Existing> = Vec::new();
        for (a1_key, prefix, a2_key) in categories {
            let mut items = Vec::new();
            if !review_pending {
                items.extend(parse_adv1_items(adv1_c.g(a1_key).text(), prefix)
                    .into_iter().map(|it| format!("{ADV1_TAG} {it}")));
            }
            items.extend(adv2_c.g(a2_key).items().iter().map(|it| format!("{ADV2_TAG} {}", py_str(it))));
            let (missing, ex) = split_existing_execution_items(&items, &node_checks);
            lists.push(missing);
            existing.extend(ex);
        }
        let evidence = execution_evidence(&existing, audit_node, &node_checks);
        let sufficient = evidence.iter().filter(|r| r.g("sufficient") == &J::Bool(true)).count();
        tot_sufficient += sufficient;
        tot_insufficient += evidence.len() - sufficient;
        tot_unit += lists[0].len();
        tot_integ += lists[1].len();
        tot_e2e += lists[2].len();
        tot_mut += lists[3].len();

        let cov2 = adv2_c.g("current_coverage");
        let adv2_meta_only = cov2.g("meta_validation_only").truthy() && !rust;
        let status_detail = node.g("status_detail").text();
        let supplied_admission = status_detail == "SUPPLIED_HOST_TERMS";
        let discharged_obligation = status_detail == "DISCHARGED_PROOF_OBLIGATION";
        let priced_obligation = status_detail == "PRICED_PROOF_OBLIGATION";
        let adv2_standalone = cov2.g("standalone_python_mechanization").truthy()
            || cov2.g("rust_checks").str_items().iter().any(|check| !is_meta_check(check))
            || rust;

        let mut vulns: Vec<J> = Vec::new();
        if adv1_c.g("soundness").truthy() {
            vulns.push(J::s(format!("Formal limitation: {}...", first_chars(adv1_c.g("soundness").text(), 160))));
        }
        if adv1_c.g("prose_vs_code").truthy() {
            vulns.push(J::s(format!("Prose vs code gap: {}...", first_chars(adv1_c.g("prose_vs_code").text(), 160))));
        }
        if adv2_meta_only {
            vulns.push(J::s(
                "Mechanization vulnerability: Node binds only to Lean meta-validation scripts; \
                 no standalone Rust numerical check or executable calculation.",
            ));
        } else if !adv2_standalone && !supplied_admission && !discharged_obligation && !priced_obligation {
            vulns.push(J::s("Mechanization vulnerability: Missing dedicated executable Rust property tests."));
        }
        let no_admissions = J::Arr(vec![]);
        let admissions = node.get("holds_on").unwrap_or(&no_admissions);
        if priced_obligation {
            vulns.push(J::s(format!("The term is priced by {}. Its use requires the stated conditions.",
                node.g("price_evidence").g("derivation").text())));
        } else if admissions.truthy() && !discharged_obligation {
            vulns.push(J::s(format!("Admissions dependency: Relies on unpriced inputs {}.", py_repr(admissions))));
        }
        // A discharged obligation drops the open-mechanization and admission lines.
        // The catalog still names the closure so the node is not an empty vulnerability list.
        if discharged_obligation && vulns.is_empty() {
            vulns.push(J::s(
                "Checked discharge: the obligation is closed by the node named in its statement, and this catalog records no further executable gap for that closure.",
            ));
        }

        let non_meta = node_checks.iter().any(|c| !is_meta_check(c));
        let standalone = non_meta || rust;
        let meta_only = !node_checks.is_empty() && !standalone;
        // Coverage describes the current DAG. Keep the authored edge census
        // in the review summary for entries with a completed review.
        let edge_count = |endpoint: &str| {
            J::i(inp.dag.g("edges").items().iter()
                .filter(|edge| edge.g(endpoint).as_str() == Some(nid.as_str())).count())
        };
        let incoming = edge_count("to");
        let outgoing = edge_count("from");
        let integration_seams = if review_pending {
            format!("Incoming edges: {}, Outgoing edges: {}.", py_str(&incoming), py_str(&outgoing))
        } else if let Some(authored) = adv2_c.g("integration_seams").as_str() {
            authored.to_owned()
        } else {
            let count = |key: &str| cov2.get(key).map(py_str).unwrap_or_else(|| "0".into());
            format!("Incoming edges: {}, Outgoing edges: {}.", count("incoming_edge_count"), count("outgoing_edge_count"))
        };
        let strs = |v: &Vec<String>| J::arr(v.iter().map(|s| J::s(s.clone())));

        let mut entry = J::obj([
            ("id", J::s(nid.clone())),
            ("code", or_empty(node.get("code"))),
            ("layer", or_empty(node.get("layer"))),
            ("bucket", or_empty(node.get("bucket"))),
            ("tripartite_status", audit_node.get("classification").cloned().unwrap_or_else(|| J::s("UNKNOWN"))),
            ("status_detail", or_empty(node.get("status_detail"))),
            ("title", or_empty(node.get("title"))),
            (
                "current_coverage",
                J::obj([
                    ("lean_theorems_count", J::i(artifacts.g("lean_theorems").items().len())),
                    ("rust_checks", artifacts.get("rust_checks").cloned().unwrap_or_else(|| J::Arr(vec![]))),
                    ("standalone_rust_mechanization", J::Bool(standalone)),
                    ("meta_validation_only", J::Bool(meta_only)),
                    ("incoming_edge_count", incoming.clone()),
                    ("outgoing_edge_count", outgoing.clone()),
                ]),
            ),
            (
                "adversary_1_findings",
                J::obj([
                    ("role", J::s("Formal Soundness and Mathematical Prose")),
                    ("soundness_critique", or_empty(adv1_c.get("soundness"))),
                    ("prose_vs_code", or_empty(adv1_c.get("prose_vs_code"))),
                    ("boundaries_and_assumptions", or_empty(adv1_c.get("boundaries_assumptions"))),
                ]),
            ),
            (
                "adversary_2_findings",
                J::obj([
                    ("role", J::s("Mechanization and Integration Architecture")),
                    (
                        "mechanization_assessment",
                        J::s(if review_pending {
                            "Independent adversarial assessment is pending; execution status is reported separately."
                        } else if adv2_meta_only {
                            if artifacts.g("rust_correspondence").as_str().is_some_and(|note| !note.is_empty()) {
                                "The checks registered in Codex validate Lean artifacts. The DAG records the separate correspondence evidence and its scope."
                            } else {
                                "The checks validate Lean artifacts. Independent executable verification of the result remains open."
                            }
                        } else if priced_obligation {
                            "The price is bound to individual Lean theorems in its derivation."
                        } else if discharged_obligation {
                            "The checked discharge carries the relevant mechanization."
                        } else if supplied_admission && node_checks.is_empty() && !rust {
                            "The node records a supplied admission. Executable checks apply to the results that consume it."
                        } else if status_detail == "LEAN4_VERIFIED" && !standalone {
                            "The node records Lean verification. No independent Rust mechanization is registered."
                        } else {
                            "Has dedicated Rust checks, but requires assertion hardening and boundary testing."
                        }),
                    ),
                    ("integration_seams", J::s(integration_seams)),
                    ("admission_traceability", if priced_obligation {
                        J::s("The supplier records the checked price and its receipt-backed theorems.")
                    } else if discharged_obligation {
                        J::s("Historical admission identifiers are retained for traceability.")
                    } else {
                        J::s(format!("Declared unpriced admissions: {}.", py_repr(admissions)))
                    }),
                ]),
            ),
            ("key_adversarial_vulnerabilities", J::Arr(vulns)),
            ("missing_unit_tests", strs(&lists[0])),
            ("missing_integration_tests", strs(&lists[1])),
            ("missing_end_to_end_tests", strs(&lists[2])),
            ("missing_mutation_tests", strs(&lists[3])),
            ("existing_tests_execution_evidence", J::Arr(evidence)),
        ]);
        if let J::Obj(fields) = &mut entry {
            if review_pending {
                fields.push(("adversarial_review".into(), J::s("PENDING")));
            }
        }
        // a repeated node id keeps its first position and its last value
        match index.get(&nid) {
            Some(&pos) => nodes_out[pos].1 = entry,
            None => {
                index.insert(nid.clone(), nodes_out.len());
                nodes_out.push((nid, entry));
            }
        }
    }

    let n = nodes_out.len();
    let status_is = |s: &'static str| move |x: &J| x.g("tripartite_status").as_str() == Some(s);
    let fixed_text = |section: &str, key: &str| -> Result<J, String> {
        fixed.g(section).get(key).cloned().ok_or_else(|| format!("{STATIC_PATH}: missing {section}.{key}"))
    };
    let supports = format!(
        "A structured catalog of missing unit, integration, end-to-end, and mutation tests across all {n} {}",
        fixed_text("claim_hygiene_summary", "supports_tail")?.text()
    );
    let census = J::obj([
        ("total_nodes_audited", J::i(n)),
        ("perfected_nodes", count_where(&nodes_out, status_is("PERFECTED"))),
        ("conditionally_perfected_nodes", count_where(&nodes_out, status_is("CONDITIONALLY_PERFECTED"))),
        ("non_perfected_nodes", count_where(&nodes_out, status_is("NON_PERFECTED"))),
        (
            "nodes_missing_standalone_rust_mechanization",
            count_where(&nodes_out, |x| x.g("current_coverage").g("meta_validation_only") == &J::Bool(true)),
        ),
        ("zero_assertion_check_scripts_count", J::i(3)),
        ("total_missing_unit_tests", J::i(tot_unit)),
        ("total_missing_integration_tests", J::i(tot_integ)),
        ("total_missing_end_to_end_tests", J::i(tot_e2e)),
        ("total_missing_mutation_tests", J::i(tot_mut)),
        ("total_missing_test_items", J::i(tot_unit + tot_integ + tot_e2e + tot_mut)),
        ("existing_tests_with_sufficient_execution_evidence", J::i(tot_sufficient)),
        ("existing_tests_with_insufficient_execution_evidence", J::i(tot_insufficient)),
    ]);
    Ok(J::obj([
        ("schema_version", J::s("1.0.0")),
        ("title", J::s(format!("Two-Person Adversarial Test Gap Catalog across {n} Derivation DAG Nodes"))),
        ("generated_at", J::s(generated_at)),
        (
            "auditors",
            J::arr([
                J::obj([
                    ("role", J::s("Adversary 1 (Formal Soundness and Mathematical Prose)")),
                    ("agent", J::s("challenger_adv_1")),
                ]),
                J::obj([
                    ("role", J::s("Adversary 2 (Mechanization and Integration Architecture)")),
                    ("agent", J::s("challenger_adv_2")),
                ]),
            ]),
        ),
        (
            "claim_hygiene_summary",
            J::obj([
                ("supports", J::s(supports)),
                ("does_not_support", fixed_text("claim_hygiene_summary", "does_not_support")?),
                ("narrowest_defensible_claim", fixed_text("claim_hygiene_summary", "narrowest_defensible_claim")?),
                ("next_test_needed", fixed_text("claim_hygiene_summary", "next_test_needed")?),
            ]),
        ),
        (
            "systemic_vulnerabilities",
            fixed.get("systemic_vulnerabilities").cloned().ok_or_else(|| format!("{STATIC_PATH}: missing systemic_vulnerabilities"))?,
        ),
        ("census_summary", census),
        ("nodes", J::Obj(nodes_out)),
    ]))
}

/// `count / total * 100` with one decimal, rounded half to even from the exact ratio.
pub fn percent(count: &J, total: &J) -> Result<String, String> {
    use num_bigint::BigInt;
    use num_integer::Integer;
    use num_traits::Zero;
    let (c, t) = match (count.as_int(), total.as_int()) {
        (Some(c), Some(t)) if !t.is_zero() => (c.clone(), t.clone()),
        _ => return Err("percentage of a zero or non-integer total".into()),
    };
    let (mut tenths, rem) = (c * BigInt::from(1000)).div_rem(&t);
    let twice = rem * BigInt::from(2);
    if twice > t || (twice == t && tenths.is_odd()) {
        tenths += 1;
    }
    let (whole, frac) = tenths.div_rem(&BigInt::from(10));
    Ok(format!("{whole}.{frac}"))
}

fn py_bool(v: &J) -> String {
    py_repr(v)
}

pub fn generate_markdown(catalog: &J) -> Result<String, String> {
    let census = catalog.g("census_summary");
    let summary = catalog.g("claim_hygiene_summary");
    let c = |k: &str| py_str(census.g(k));
    let total = census.g("total_nodes_audited");
    let pct = |k: &str| percent(census.g(k), total);
    let mut md: Vec<String> = Vec::new();
    md.push(format!("# Two-Person Adversarial Test Gap Catalog across {} Derivation DAG Nodes\n", c("total_nodes_audited")));

    md.push("## Claim Hygiene Summary\n".into());
    md.push(format!("1. **What it supports**: {}", py_str(summary.g("supports"))));
    md.push(format!("2. **What it does not support**: {}", py_str(summary.g("does_not_support"))));
    md.push(format!("3. **Narrowest defensible claim**: {}", py_str(summary.g("narrowest_defensible_claim"))));
    md.push(format!("4. **Next test needed**: {}\n", py_str(summary.g("next_test_needed"))));

    md.push("## 1. Executive Summary & Audit Census\n".into());
    md.push(format!(
        "This catalog synthesizes the independent adversarial investigations conducted by **Adversary 1** \
         (`challenger_adv_1`: Formal Soundness and Mathematical Prose) and **Adversary 2** \
         (`challenger_adv_2`: Mechanization and Integration Architecture) across all {} nodes of \
         the derivation DAG (`dag/derivation_dag.json`) and the tri-partite correspondence audit \
         (`dag/tripartite_correspondence_audit.json`).\n",
        c("total_nodes_audited")
    ));

    md.push("| Metric | Count | Proportion |".into());
    md.push("|---|---:|---:|".into());
    md.push(format!("| Total Derivation DAG Nodes Audited | {} | 100.0% |", c("total_nodes_audited")));
    md.push(format!("| Unconditionally Perfected Nodes | {} | {}% |", c("perfected_nodes"), pct("perfected_nodes")?));
    md.push(format!(
        "| Conditionally Perfected Nodes (Bridge-Dependent) | {} | {}% |",
        c("conditionally_perfected_nodes"),
        pct("conditionally_perfected_nodes")?
    ));
    md.push(format!(
        "| Non-Perfected Nodes (Admissions / Bridges / Imagined) | {} | {}% |",
        c("non_perfected_nodes"),
        pct("non_perfected_nodes")?
    ));
    md.push(format!(
        "| Nodes Missing Standalone Rust Mechanization (Meta-Only) | {} | {}% |",
        c("nodes_missing_standalone_rust_mechanization"),
        pct("nodes_missing_standalone_rust_mechanization")?
    ));
    md.push(format!("| Zero-Assertion Audit Check Scripts | {} | N/A |", c("zero_assertion_check_scripts_count")));
    md.push(format!("| Total Missing Unit Test Prescriptions | {} | N/A |", c("total_missing_unit_tests")));
    md.push(format!("| Total Missing Integration Test Prescriptions | {} | N/A |", c("total_missing_integration_tests")));
    md.push(format!("| Total Missing End-to-End Test Prescriptions | {} | N/A |", c("total_missing_end_to_end_tests")));
    md.push(format!("| Total Missing Mutation Test Prescriptions | {} | N/A |", c("total_missing_mutation_tests")));
    md.push(format!("| **Grand Total Cataloged Test Prescriptions** | **{}** | **100.0%** |", c("total_missing_test_items")));
    md.push(format!(
        "| Existing Tests, Execution Evidence Sufficient (verified receipt) | {} | not missing |",
        c("existing_tests_with_sufficient_execution_evidence")
    ));
    md.push(format!(
        "| Existing Tests, Execution Evidence Insufficient | {} | not missing |\n",
        c("existing_tests_with_insufficient_execution_evidence")
    ));
    md.push(
        "Missing tests and existing tests are counted apart. An adversary item that names one of the \
         node's own registered checks and asks for its execution is not a missing test; it is listed \
         under the node's existing tests with the execution state the audit reads for that check \
         (`MUTATION_EXECUTION_VERIFIED` for a gated suite with a current, clean receipt in \
         `dag/derivations/integration/verification/evidence/gated_execution_receipts/`).\n"
            .into(),
    );

    md.push("## 2. Systemic Vulnerabilities\n".into());
    for v in catalog.g("systemic_vulnerabilities").items() {
        md.push(format!("### {}: {}\n", py_str(v.g("id")), py_str(v.g("title"))));
        md.push(format!("- **Severity**: `{}`", py_str(v.g("severity"))));
        md.push(format!("- **Affected Files**: `{}`", v.g("affected_files").items().iter().map(py_str).collect::<Vec<_>>().join(", ")));
        md.push(format!("- **Description**: {}", py_str(v.g("description"))));
        md.push(format!("- **Epistemic Impact**: {}", py_str(v.g("epistemic_impact"))));
        md.push(format!("- **Remediation**: {}\n", py_str(v.g("remediation"))));
    }

    md.push("## 3. Comprehensive Per-Node Test Gap Properties\n".into());
    let no_nodes = Vec::new();
    let nodes = catalog.g("nodes").as_obj().unwrap_or(&no_nodes);
    let mut by_layer: Vec<(String, Vec<&J>)> = Vec::new();
    for (_, n) in nodes {
        let layer = py_str(n.g("layer"));
        match by_layer.iter_mut().find(|(k, _)| *k == layer) {
            Some(slot) => slot.1.push(n),
            None => by_layer.push((layer, vec![n])),
        }
    }
    for (layer_name, layer_nodes) in &by_layer {
        md.push(format!("### Layer: {layer_name} ({} Nodes)\n", layer_nodes.len()));
        for n in layer_nodes {
            let cov = n.g("current_coverage");
            let a1 = n.g("adversary_1_findings");
            let a2 = n.g("adversary_2_findings");
            md.push(format!("#### `{}` — {}: {}\n", py_str(n.g("id")), py_str(n.g("code")), py_str(n.g("title"))));
            md.push(format!(
                "- **Layer**: `{}` | **Bucket**: `{}` | **Tripartite Status**: `{}`",
                py_str(n.g("layer")),
                py_str(n.g("bucket")),
                py_str(n.g("tripartite_status"))
            ));
            md.push(format!(
                "- **Current Coverage**: {} Lean theorems; Standalone Rust: `{}`; Meta-Validation Only: `{}`; Checks: `{}`",
                py_str(cov.g("lean_theorems_count")),
                py_bool(cov.g("standalone_rust_mechanization")),
                py_bool(cov.g("meta_validation_only")),
                py_repr(cov.g("rust_checks"))
            ));

            md.push("\n**Key Adversarial Vulnerabilities**:".into());
            for vuln in n.g("key_adversarial_vulnerabilities").items() {
                md.push(format!("- {}", py_str(vuln)));
            }

            if n.g("adversarial_review").as_str() == Some("PENDING") {
                md.push("\n**Independent adversarial review pending.**\n".into());
                continue;
            }

            md.push("\n**Adversary 1 Findings (Formal Soundness & Prose)**:".into());
            md.push(format!("- *Soundness*: {}", py_str(a1.g("soundness_critique"))));
            md.push(format!("- *Prose vs Code*: {}", py_str(a1.g("prose_vs_code"))));
            md.push(format!("- *Boundaries & Assumptions*: {}", py_str(a1.g("boundaries_and_assumptions"))));

            md.push("\n**Adversary 2 Findings (Mechanization & Integration)**:".into());
            md.push(format!("- *Mechanization*: {}", py_str(a2.g("mechanization_assessment"))));
            md.push(format!("- *Integration Seams*: {}", py_str(a2.g("integration_seams"))));
            md.push(format!("- *Admission Traceability*: {}", py_str(a2.g("admission_traceability"))));

            for (heading, key) in [
                ("Missing Unit Tests", "missing_unit_tests"),
                ("Missing Integration Tests", "missing_integration_tests"),
                ("Missing End-to-End Tests", "missing_end_to_end_tests"),
                ("Missing Mutation Tests", "missing_mutation_tests"),
            ] {
                md.push(format!("\n**{heading}**:"));
                for item in n.g(key).items() {
                    md.push(format!("- {}", py_str(item)));
                }
            }

            let evidence = n.g("existing_tests_execution_evidence").items();
            if !evidence.is_empty() {
                md.push("\n**Existing Tests: Execution Evidence**:".into());
                for row in evidence {
                    let verdict = if row.g("sufficient").truthy() { "sufficient" } else { "insufficient" };
                    md.push(format!("- `{}`: `{}` ({verdict})", py_str(row.g("check")), py_str(row.g("execution_status"))));
                }
            }

            md.push("\n---\n".into());
        }
    }

    md.push("## 4. Master Cross-Facet Synthesis Matrix\n".into());
    md.push("| Node ID | Code | Layer | Tripartite Status | Lean Theorems | Meta Only | Unit Gaps | Integ Gaps | E2E Gaps | Mut Gaps | Total Gaps |".into());
    md.push("|---|---|---|---|---:|:---:|---:|---:|---:|---:|---:|".into());
    for (_, n) in nodes {
        let len = |k: &str| n.g(k).items().len();
        let (u, i, e, m) = (
            len("missing_unit_tests"),
            len("missing_integration_tests"),
            len("missing_end_to_end_tests"),
            len("missing_mutation_tests"),
        );
        let meta = if n.g("current_coverage").g("meta_validation_only").truthy() { "YES" } else { "NO" };
        md.push(format!(
            "| `{}` | `{}` | `{}` | `{}` | {} | {meta} | {u} | {i} | {e} | {m} | **{}** |",
            py_str(n.g("id")),
            py_str(n.g("code")),
            py_str(n.g("layer")),
            py_str(n.g("tripartite_status")),
            py_str(n.g("current_coverage").g("lean_theorems_count")),
            u + i + e + m
        ));
    }

    md.push("\n## 5. Downstream Prioritized Test Engineering Roadmap\n".into());
    md.push(
        "To systematically address the test gap without premature test suites during Milestone 4, \
         the following execution phases are recommended for downstream engineering cycles:\n\n\
         1. **Phase 1: Zero-Assertion Script Hardening (Immediate Priority)**\n   \
         - Refactor `dag/derivations/01_pregenesis/der_19/evidence/minimal_chain/2_mark_checks.py`, `4_frozen_checks.py`, and `5_forcing_checks.py`.\n   \
         - Replace unasserted print statements with strict equality assertions and non-zero exits.\n\n\
         2. **Phase 2: Trotter Calculator Restoration (DER-49)**\n   \
         - Port `trotter_characteristic_polynomials.py` into `scripts/` or `code/`.\n   \
         - Author dedicated unit tests verifying cyclic trace invariance, response matrix generation, and char poly roots.\n\n\
         3. **Phase 3: WDP Layer 6 Standalone Mechanization (DER-31..DER-56)**\n   \
         - Develop standalone Rust numerical checks for discrete Gauss-Bonnet, cochain transport, \
         and simplicial cohomology.\n   \
         - Replace Lean meta-script reliance with property-based tests in `code/rust/src/checks/`.\n\n\
         4. **Phase 4: Admission Closure and Graph Re-wiring**\n   \
         - Explicitly wire open bridges `OWE-05`, `OWE-06`, and `OWE-10` to downstream consumers.\n   \
         - Propagate conditional bridge debt `OWE-08` from `DER-22` into `DER-49`.\n"
            .into(),
    );

    Ok(md.join("\n"))
}

/// The current UTC time as Python's `datetime.now(timezone.utc).isoformat()` writes it.
pub fn utc_now_iso() -> String {
    let d = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default();
    iso_from_unix(d.as_secs(), d.subsec_micros())
}

/// `YYYY-MM-DDTHH:MM:SS[.ffffff]+00:00` for a Unix time (proleptic Gregorian calendar).
pub fn iso_from_unix(secs: u64, micros: u32) -> String {
    let days = (secs / 86400) as i64;
    let rem = secs % 86400;
    // civil-from-days (H. Hinnant's algorithm), days counted from 1970-01-01
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z.rem_euclid(146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + if month <= 2 { 1 } else { 0 };
    let frac = if micros == 0 { String::new() } else { format!(".{micros:06}") };
    format!("{year:04}-{month:02}-{day:02}T{:02}:{:02}:{:02}{frac}+00:00", rem / 3600, rem % 3600 / 60, rem % 60)
}

/// Write text as Python's `write_text` does on this platform (`\n` becomes `\r\n` on Windows).
fn write_text(path: &Path, text: &str) -> Result<(), String> {
    let data = if cfg!(windows) { text.replace('\n', "\r\n") } else { text.to_string() };
    std::fs::write(path, data).map_err(|e| format!("{}: {e}", path.display()))
}

fn run(root: &Path, out_dir: &Path) -> Result<(), String> {
    println!("Synthesizing test gap catalog from Adversary 1 and Adversary 2...");
    let catalog = synthesize_catalog(root, &utc_now_iso())?;

    let json_str = jsonw::dumps(&catalog, Opts { indent: Some(2), ensure_ascii: false, sort_keys: false });
    println!("Validating JSON claim hygiene...");
    assert_claim_hygiene(&json_str, "test_gap_catalog.json")?;

    let out_json = out_dir.join("test_gap_catalog.json");
    println!("Writing {}...", out_json.display());
    write_text(&out_json, &json_str)?;

    println!("Generating markdown summary...");
    let md_str = generate_markdown(&catalog)?;

    println!("Validating Markdown claim hygiene...");
    assert_claim_hygiene(&md_str, "test_gap_catalog.md")?;

    let out_md = out_dir.join("test_gap_catalog.md");
    println!("Writing {}...", out_md.display());
    write_text(&out_md, &md_str)?;

    let census = catalog.g("census_summary");
    let c = |k: &str| py_str(census.g(k));
    println!("Synthesis complete:");
    println!("  Total nodes: {}", c("total_nodes_audited"));
    println!("  Perfected: {}", c("perfected_nodes"));
    println!("  Conditionally Perfected: {}", c("conditionally_perfected_nodes"));
    println!("  Non-Perfected: {}", c("non_perfected_nodes"));
    println!("  Total test prescriptions: {}", c("total_missing_test_items"));
    println!("    Unit: {}", c("total_missing_unit_tests"));
    println!("    Integration: {}", c("total_missing_integration_tests"));
    println!("    End-to-End: {}", c("total_missing_end_to_end_tests"));
    println!("    Mutation: {}", c("total_missing_mutation_tests"));
    Ok(())
}

pub fn main(args: &[String]) -> i32 {
    let root = codex_check_common::repo_root();
    let mut out_dir: PathBuf = root.join("dag");
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match (a.as_str(), a.strip_prefix("--out-dir=")) {
            ("--out-dir", _) => match it.next() {
                Some(p) => out_dir = PathBuf::from(p),
                None => {
                    eprintln!("generate_test_gap_catalog: error: --out-dir expects a directory");
                    return 2;
                }
            },
            (_, Some(p)) => out_dir = PathBuf::from(p),
            _ => {
                eprintln!("usage: generate_test_gap_catalog [--out-dir DIR]\ngenerate_test_gap_catalog: error: unrecognized arguments: {a}");
                return 2;
            }
        }
    }
    match run(&root, &out_dir) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("generate_test_gap_catalog: {e}");
            1
        }
    }
}
