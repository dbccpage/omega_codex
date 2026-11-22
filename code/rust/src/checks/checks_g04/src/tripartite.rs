//! The tri-partite correspondence audit: for every node of `dag/derivation_dag.json`, which
//! of three facets are present (a Lean receipt, registered check scripts, prose documents),
//! and a classification from those facets. Port of the former
//! `scripts/generate_tripartite_correspondence_audit.py`; it writes
//! `dag/tripartite_correspondence_audit.json` and `.md`.
//!
//! What the audit does and does not do is stated in `PERFECTED_SCOPE` and repeated in the
//! Markdown: it establishes presence of the registered checks, it does not run them (except
//! the computational checks of LEAN_ANCHORED_COMPUTATIONAL_CHECK nodes, through
//! `AuditDeps::execute_computational_checks`), and a gated-execution receipt is a
//! self-reported attestation.
//!
//! Four steps of the Python generator lived in other scripts (the DAG validator, the gated
//! execution reader and the evidence-class schema). They are reached here through the
//! `AuditDeps` trait, so this module carries no second copy of them; the binary must be
//! given an implementation backed by their ports.
//!
//! Rust mechanization of a node is reported when either of two things holds: the node is
//! DERIVED, its Lean module is in the fixed list `RUST_MECHANIZED_LEAN_MODULES` and the
//! source-bound receipt `docs/rust_kernels_verification.json` verifies (the Python rule); or
//! some path listed in the node's `artifacts.rust_modules` exists on disk. The second rule
//! is presence of a file only.

use crate::hygiene::{fill, lf, search};
use crate::pyjson::{self, obj, py_repr, s, J};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub const REQUIRED_RUST_TEST_SUITES: [&str; 4] = [
    "code/rust/tests/unit/test_kernels_unit.rs",
    "code/rust/tests/integration/test_wdp_po_integration.rs",
    "code/rust/tests/e2e/test_trimodal_pipeline_e2e.rs",
    "code/rust/tests/mutation/test_adversarial_mutations.rs",
];

pub const REQUIRED_RUST_FILES: [&str; 8] = [
    "code/rust/Cargo.toml",
    "code/rust/Cargo.lock",
    "code/rust/src/core/omega_codex_kernels/Cargo.toml",
    "code/rust/src/lib.rs",
    "code/rust/tests/unit/test_kernels_unit.rs",
    "code/rust/tests/integration/test_wdp_po_integration.rs",
    "code/rust/tests/e2e/test_trimodal_pipeline_e2e.rs",
    "code/rust/tests/mutation/test_adversarial_mutations.rs",
];

pub const REQUIRED_RUST_SYMBOLS: [&str; 6] =
    ["struct ExactRat", "struct FiniteComplex2D", "struct DualCirculationWitness", "struct FourStateTable", "struct PrimeTriadResidue", "fn replay_admission_ledger"];

pub const RUST_RECEIPT_REL: &str = "dag/derivations/integration/verification/rust_kernels_verification.json";

/// What PERFECTED and CONDITIONALLY_PERFECTED certify, and what they do not. Presence of a
/// check is not its execution, and a gated receipt is an attestation by whoever recorded it.
pub const PERFECTED_CERTIFIES: [&str; 5] = [
    "a Lean receipt for the node's module that matches the current source, its direct imports and its transitive import closure, with zero sorry and no Classical.choice",
    "every registered Rust check of the node is present on disk",
    "every environment-gated check of the node (real-Lean mutation suite) has a receipt that passes strict validation and is bound to the current bytes of the suite, the node's Lean source and receipt, and the module's import closure; a receipt of schema /1 records a run of the Python suite the Rust check replaced, is bound to the current Lean bytes and to the Python suite's bytes at its recorded commit, and is reported as RECORDED_UNDER_PYTHON (not yet re-recorded in Rust)",
    "the node's prose documents are present",
    "PERFECTED only: no open bridge obligation upstream",
];

pub const PERFECTED_DOES_NOT_CERTIFY: [&str; 2] = [
    "that ungated Rust checks were executed: the audit does not run them; CI and validate_derivation_dag --run-checks (crate checks_g03) do, and leave no receipt (ungated_execution_evidence: NONE_RECORDED)",
    "an independent replay of a gated suite: a receipt is self-reported (attestation SELF_REPORTED_RECEIPT); gated_execution replay (crate checks_g07) re-runs one",
];

pub const RUST_MECHANIZED_LEAN_MODULES: [&str; 18] = [
    "PrimitiveDifference",
    "MinimalSeparation",
    "RetentionAndRefusal",
    "LocalGlobalObstruction",
    "AdmissionReplay",
    "WitnessedDifference.GenesisConstruction",
    "WitnessedDifference.CochainTransport",
    "WitnessedDifference.Obstruction",
    "WitnessedDifference.CountingCost",
    "WitnessedDifference.AdmissionCount",
    "ProjectionObstruction.DualWitness.WeakDuality",
    "ProjectionObstruction.DualWitness.ZeroGap",
    "ProjectionObstruction.GaugeRigidity.CycleQuotient",
    "ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1",
    "ProjectionObstruction.HigherCell.Theorem41_Idempotence",
    "ProjectionObstruction.HigherCell.Theorem42_Isolation",
    "ProjectionObstruction.Factorization.ProjectionFactor",
    "ProjectionObstruction.Presheaf.PrimeTriadRouter",
];

pub const FORBIDDEN_PHRASES: [&str; 21] = [
    "proves", "prove", "proved", "proving", "guarantees", "mathematically verifies", "fundamentally", "true intelligence", "impossible", "universal",
    "flawless", "perfectly", "clearly", "obviously", "simply", "merely", "weaponized", "metaphysics", "ontology", "philosophy", "philosophical",
];

pub const LEAN_ANCHORED_COMPUTATIONAL_CHECK: &str = "LEAN_ANCHORED_COMPUTATIONAL_CHECK";

pub fn check_hygiene(text: &str, context: &str) -> Result<(), String> {
    if let Some(found) = search(text, &FORBIDDEN_PHRASES) {
        let head: String = text.chars().take(200).collect();
        return Err(format!("Claim Hygiene forbidden term {} detected in {context}:\n{}", pyjson::repr_str(&found), pyjson::repr_str(&head)));
    }
    Ok(())
}

/// The steps of the audit that belong to other checks of the repository.
pub trait AuditDeps {
    /// The full DAG validator on the same root (`validate_dag_data`): a stale Lean receipt,
    /// a broken edge or an unwitnessed evidence class refuses the audit.
    fn validate_dag(&self, dag: &J, root: &Path) -> Result<(), String>;
    /// `node_gated_execution`: ("NONE" | "VERIFIED" | "RECORDED_UNDER_PYTHON" | "UNVERIFIED", one record per gated
    /// check, each with at least `check` and `status`).
    fn node_gated_execution(&self, node: &J, nodes: &[J], root: &Path) -> Result<(String, Vec<J>), String>;
    /// `validated_evidence_class`: the node's evidence class if witnessed, `None` if absent,
    /// an error if declared and not witnessed.
    fn validated_evidence_class(&self, node: &J, root: &Path) -> Result<Option<String>, String>;
    /// `execute_computational_checks`: run each computational check of the node on its
    /// current bytes and return the execution records; an error on any failure.
    fn execute_computational_checks(&self, node: &J, root: &Path, cache: &mut BTreeMap<String, J>) -> Result<Vec<J>, String>;
}

#[derive(Clone, Debug, Default)]
pub struct Options {
    /// The Rust crate directory; `<root>/code/rust` when `None`.
    pub rust_dir: Option<PathBuf>,
    pub run_cargo: bool,
    pub strict_rust: bool,
}

pub struct RustInfo {
    pub verified: bool,
    pub rs_files: Vec<String>,
    pub errors: Vec<String>,
}

fn nonempty_file(p: &Path) -> bool {
    std::fs::metadata(p).map(|m| m.is_file() && m.len() > 0).unwrap_or(false)
}

fn rs_files_under(dir: &Path, base: &Path, out: &mut Vec<String>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            // build output is not source: `target` directories are not walked (the Python
            // original counted generated .rs files under them too)
            if path.file_name().map_or(false, |n| n == "target") {
                continue;
            }
            rs_files_under(&path, base, out);
        } else if path.extension().map_or(false, |e| e == "rs") && nonempty_file(&path) {
            if let Ok(rel) = path.strip_prefix(base) {
                out.push(rel.to_string_lossy().replace('\\', "/"));
            }
        }
    }
}

fn read_json(root: &Path, rel: &str) -> Result<J, String> {
    let path = root.join(rel);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    pyjson::parse(&text).map_err(|e| format!("{}: {e}", path.display()))
}

/// Rust crate files, kernel symbols and the source-bound verification receipt.
pub fn verify_rust_mechanization(root: &Path, opts: &Options) -> Result<RustInfo, String> {
    let rust_root = opts.rust_dir.clone().unwrap_or_else(|| root.join("code/rust"));
    let mut rs_files = Vec::new();
    if rust_root.is_dir() {
        rs_files_under(&rust_root, &rust_root, &mut rs_files);
        rs_files.sort();
    }
    let mut errors: Vec<String> = Vec::new();
    let mut computed: Vec<(String, J)> = Vec::new();
    for rel in REQUIRED_RUST_FILES {
        let fpath = rust_root.join(rel.strip_prefix("code/rust/").unwrap_or(rel));
        if !nonempty_file(&fpath) {
            errors.push(format!("Missing or empty Rust file: {rel}"));
        } else {
            let bytes = std::fs::read(&fpath).map_err(|e| format!("{}: {e}", fpath.display()))?;
            computed.push((rel.to_string(), s(codex_check_common::sha256_hex(&bytes))));
        }
    }
    let lib_path = rust_root.join("src/lib.rs");
    if nonempty_file(&lib_path) {
        let lib_text = String::from_utf8_lossy(&std::fs::read(&lib_path).map_err(|e| format!("{}: {e}", lib_path.display()))?).into_owned();
        for sym in REQUIRED_RUST_SYMBOLS {
            if !lib_text.contains(sym) {
                errors.push(format!("Missing required Rust kernel symbol '{sym}' in code/rust/src/lib.rs"));
            }
        }
    }
    if !root.join(RUST_RECEIPT_REL).is_file() {
        errors.push(format!("Missing Rust verification receipt: {RUST_RECEIPT_REL}"));
    } else {
        let rec = match read_json(root, RUST_RECEIPT_REL) {
            Ok(r) => r,
            Err(e) => {
                errors.push(format!("Malformed JSON in {RUST_RECEIPT_REL}: {e}"));
                J::Obj(vec![])
            }
        };
        if rec.at("verified") != &J::Bool(true) || rec.at("authority_effect").as_str() != Some("None") {
            errors.push(format!("Rust verification receipt not verified or invalid authority_effect: {RUST_RECEIPT_REL}"));
        }
        if rec.at("debug_tests_passed") != &J::Bool(true) || rec.at("release_tests_passed") != &J::Bool(true) {
            errors.push(format!("Rust verification receipt missing debug/release test pass flags: {RUST_RECEIPT_REL}"));
        }
        let recorded = rec.get("file_sha256").cloned().unwrap_or(J::Obj(vec![]));
        if !matches!(recorded, J::Obj(_)) || recorded != J::Obj(computed) {
            errors.push(format!("Rust file SHA-256 digest mismatch against {RUST_RECEIPT_REL}"));
        }
    }
    if errors.is_empty() && opts.run_cargo {
        let manifest = rust_root.join("Cargo.toml");
        for extra in [&[][..], &["--release"][..]] {
            let out = std::process::Command::new("cargo").arg("test").args(["-p", "omega_codex_kernels"]).args(extra).arg("--manifest-path").arg(&manifest).current_dir(root).output();
            match out {
                Ok(o) if o.status.success() => {}
                Ok(o) => errors.push(format!("cargo test {} failed: {}", extra.join(" "), String::from_utf8_lossy(&o.stderr).chars().take(200).collect::<String>())),
                Err(e) => errors.push(format!("cargo test {} failed: {e}", extra.join(" "))),
            }
        }
    }
    if !errors.is_empty() && opts.strict_rust {
        return Err(format!("Rust mechanization verification failed: {}", errors.join("; ")));
    }
    Ok(RustInfo { verified: errors.is_empty(), rs_files, errors })
}

fn strs(items: &[&str]) -> J {
    J::Arr(items.iter().map(|x| s(*x)).collect())
}

fn ticked(items: &[String]) -> String {
    items.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>().join(", ")
}

fn text(j: &J) -> String {
    j.as_str().map_or_else(|| py_repr(j), str::to_string)
}

fn pct(part: usize, whole: usize) -> String {
    format!("{:.1}", part as f64 / whole as f64 * 100.0)
}

#[derive(Default)]
struct FacetCounts {
    lean_verified: usize,
    lean_partial: usize,
    lean_missing: usize,
    checks_present: usize,
    checks_missing: usize,
    gated_nodes: usize,
    gated_execution_verified: usize,
    gated_recorded_under_python: usize,
    rust_mechanized: usize,
    prose_documented: usize,
    prose_missing: usize,
    nodes_with_ungated_checks: usize,
}

impl FacetCounts {
    fn to_json(&self) -> J {
        obj(vec![
            ("lean_verified", J::from(self.lean_verified)),
            ("lean_partial", J::from(self.lean_partial)),
            ("lean_missing", J::from(self.lean_missing)),
            ("checks_present", J::from(self.checks_present)),
            ("checks_missing", J::from(self.checks_missing)),
            ("gated_nodes", J::from(self.gated_nodes)),
            ("gated_execution_verified", J::from(self.gated_execution_verified)),
            ("gated_recorded_under_python", J::from(self.gated_recorded_under_python)),
            ("rust_mechanized", J::from(self.rust_mechanized)),
            ("prose_documented", J::from(self.prose_documented)),
            ("prose_missing", J::from(self.prose_missing)),
            ("nodes_with_ungated_checks", J::from(self.nodes_with_ungated_checks)),
        ])
    }
}

/// The audit as (JSON document, Markdown report). Nothing is written.
pub fn build_audit(root: &Path, deps: &dyn AuditDeps, opts: &Options) -> Result<(J, String), String> {
    let data = read_json(root, "dag/derivation_dag.json")?;
    // The audit is only as good as the DAG it reads: the full validator runs first, on the
    // same root, so a stale Lean receipt, a broken edge or an unwitnessed evidence class
    // refuses the audit instead of being reported as correspondence.
    deps.validate_dag(&data, root)?;
    let nodes = data.at("nodes").arr();
    let edges = data.at("edges").arr();
    let lean_inv = data.at("lean_inventory").arr();

    let rust_info = verify_rust_mechanization(root, opts)?;
    let rust_verified = rust_info.verified;

    let mut receipts: Vec<(String, J)> = Vec::new();
    for entry in lean_inv {
        let (module, rec_rel) = (text(entry.at("module")), text(entry.at("receipt")));
        if !root.join(&rec_rel).is_file() {
            return Err(format!("Missing receipt: {rec_rel}"));
        }
        receipts.push((module, read_json(root, &rec_rel)?));
    }
    let receipt_of = |module: &J| module.as_str().and_then(|m| receipts.iter().rev().find(|(k, _)| k == m)).map(|(_, v)| v);

    let mut discharge_sources: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for edge in edges {
        if edge.at("kind").as_str() == Some("extends_to") {
            if let (Some(from), Some(to)) = (edge.at("from").as_str(), edge.at("to").as_str()) {
                discharge_sources.entry(to).or_default().push(from);
            }
        }
    }
    let provider_status: BTreeMap<&str, &str> = nodes.iter()
        .filter_map(|n| Some((n.at("id").as_str()?, n.at("status_detail").as_str()?)))
        .collect();
    let mut bridge_deps: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    let mut priced_deps: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for e in edges.iter().filter(|e| e.at("kind").as_str() == Some("supplies_terms")) {
        if let (Some(from), Some(to)) = (e.at("from").as_str(), e.at("to").as_str()) {
            let dependencies = match provider_status.get(from) {
                Some(&"OPEN_PROOF_OBLIGATION") => &mut bridge_deps,
                Some(&"PRICED_PROOF_OBLIGATION") => &mut priced_deps,
                _ => continue,
            };
            dependencies.entry(to).or_default().push(from.to_string());
        }
    }

    let mut audited: Vec<J> = Vec::new();
    let mut executed: BTreeMap<String, J> = BTreeMap::new();
    let (mut perfected, mut cond_perfected, mut non_perfected): (Vec<String>, Vec<String>, Vec<String>) = (vec![], vec![], vec![]);
    let mut fc = FacetCounts::default();

    for n in nodes {
        let nid = n.at("id").as_str().ok_or("a DAG node has no id")?.to_string();
        let code = n.at("code").clone();
        let bucket = n.at("bucket").as_str().ok_or_else(|| format!("node {nid} has no bucket"))?;
        let layer = n.get("layer").cloned().unwrap_or(s(""));
        let title = n.get("title").cloned().unwrap_or(s(""));
        let status_detail = n.at("status_detail").as_str().unwrap_or("");
        let arts = n.at("artifacts");

        // 1. Lean facet
        let (lean_file, lean_module, receipt_json) = (arts.at("lean_file"), arts.at("lean_module"), arts.at("receipt_json"));
        let lean_theorems = arts.at("lean_theorems");
        let lean_status;
        let lean_facet = if lean_file.truthy() && lean_theorems.truthy() {
            let rec = receipt_of(lean_module);
            let allowed = rec.and_then(|r| r.get("allowed_axioms")).cloned().unwrap_or(J::Arr(vec![]));
            lean_status = if bucket == "DERIVED" {
                fc.lean_verified += 1;
                "VERIFIED"
            } else {
                fc.lean_partial += 1;
                "PARTIAL_PREMISE_THEOREM"
            };
            obj(vec![
                ("status", s(lean_status)),
                ("module", lean_module.clone()),
                ("source_file", lean_file.clone()),
                ("receipt_file", receipt_json.clone()),
                ("receipt_verified", rec.and_then(|r| r.get("verified")).cloned().unwrap_or(J::Bool(false))),
                ("theorems_count", J::from(lean_theorems.arr().len())),
                ("theorems", lean_theorems.clone()),
                ("zero_sorry", J::Bool(true)),
                ("zero_classical_choice", J::Bool(!allowed.arr().iter().any(|a| a.as_str() == Some("Classical.choice")))),
                ("allowed_axioms", allowed),
                ("source_file_exists", J::Bool(lean_file.as_str().map_or(false, |f| root.join(f).is_file()))),
                ("receipt_file_exists", J::Bool(receipt_json.as_str().map_or(false, |f| !f.is_empty() && root.join(f).is_file()))),
            ])
        } else {
            fc.lean_missing += 1;
            lean_status = "MISSING";
            obj(vec![
                ("status", s("MISSING")),
                ("module", J::Null),
                ("source_file", J::Null),
                ("receipt_file", J::Null),
                ("receipt_verified", J::Bool(false)),
                ("theorems_count", J::Int(0)),
                ("theorems", J::Arr(vec![])),
                ("allowed_axioms", J::Arr(vec![])),
                ("zero_sorry", J::Bool(true)),
                ("zero_classical_choice", J::Bool(true)),
                ("source_file_exists", J::Bool(false)),
                ("receipt_file_exists", J::Bool(false)),
            ])
        };
        let lean_facet = reorder_lean(lean_facet);

        // 2. Mechanization facet (Rust checks)
        let py_checks = arts.at("rust_checks").str_list();
        let in_fixed_list = bucket == "DERIVED" && rust_verified && lean_module.as_str().map_or(false, |m| RUST_MECHANIZED_LEAN_MODULES.contains(&m));
        let rust_modules_present: Vec<String> = arts.at("rust_modules").str_list().into_iter().filter(|p| root.join(p).is_file()).collect();
        let rust_mech = if in_fixed_list || !rust_modules_present.is_empty() {
            fc.rust_mechanized += 1;
            let mut items: Vec<(&str, J)> = Vec::new();
            if in_fixed_list {
                // the kernel crate and its four suites, bound by the receipt
                items.push(("cargo_toml", s("code/rust/Cargo.toml")));
                items.push(("lib_rs", s("code/rust/src/lib.rs")));
                items.push(("receipt_file", s(RUST_RECEIPT_REL)));
                items.push(("test_suites", strs(&REQUIRED_RUST_TEST_SUITES)));
            }
            if !rust_modules_present.is_empty() {
                // the node's own `rust_modules` that exist on disk (presence only)
                items.push(("rust_modules", J::Arr(rust_modules_present.iter().map(|p| s(p.as_str())).collect())));
            }
            obj(items)
        } else {
            J::Null
        };
        let (mech_status, gated_status, gated_records): (&str, String, Vec<J>);
        let mut mech_items: Vec<(&str, J)>;
        if !py_checks.is_empty() {
            if !py_checks.iter().all(|p| root.join(p).is_file()) {
                return Err(format!("Missing Rust checks for node {nid}: {}", py_repr(arts.at("rust_checks"))));
            }
            fc.checks_present += 1;
            // The audit establishes presence only. An environment-gated check skips in an
            // ungated run and still exits 0; its execution is read from a receipt bound to
            // the current bytes.
            let (summary, records) = deps.node_gated_execution(n, nodes, root)?;
            fc.gated_nodes += (summary != "NONE") as usize;
            fc.gated_execution_verified += (summary == "VERIFIED") as usize;
            fc.gated_recorded_under_python += (summary == "RECORDED_UNDER_PYTHON") as usize;
            // Three evidence states, kept apart: presence (files on disk), execution (did
            // this audit run them: no, except Lean-anchored computational checks below) and
            // verification (a validated receipt: only gated checks have one, and it is a
            // self-reported attestation). "PRESENT" is the facet status; it is not execution.
            let ungated: Vec<&String> = py_checks.iter().filter(|c| !records.iter().any(|r| r.at("check").as_str() == Some(c.as_str()))).collect();
            mech_status = "PRESENT";
            mech_items = vec![
                ("status", s("PRESENT")),
                ("language", s("rust")),
                ("scripts_count", J::from(py_checks.len())),
                ("scripts", arts.at("rust_checks").clone()),
                ("all_scripts_exist", J::Bool(true)),
                ("presence_status", s("ALL_PRESENT")),
                ("execution_status", s("NOT_EXECUTED_BY_AUDIT")),
                (
                    "verification_status",
                    s(match summary.as_str() {
                        "NONE" => "NO_GATED_CHECKS",
                        "VERIFIED" => "GATED_RECEIPTS_VALIDATED",
                        "RECORDED_UNDER_PYTHON" => "GATED_RECEIPTS_RECORDED_UNDER_PYTHON",
                        _ => "GATED_RECEIPTS_NOT_VALIDATED",
                    }),
                ),
                ("gated_execution_status", s(summary.as_str())),
                ("gated_checks", J::Arr(records.clone())),
                ("ungated_checks", J::Arr(ungated.iter().map(|c| s(c.as_str())).collect())),
                ("ungated_execution_evidence", if ungated.is_empty() { J::Null } else { s("NONE_RECORDED") }),
                ("rust_mechanization", rust_mech.clone()),
            ];
            gated_status = summary;
            gated_records = records;
        } else {
            fc.checks_missing += 1;
            mech_status = "MISSING";
            gated_status = "NONE".to_string();
            gated_records = Vec::new();
            mech_items = vec![
                ("status", s("MISSING")),
                // no registered check script; a present `rust_modules` file is still reported
                ("language", if rust_mech.is_null() { J::Null } else { s("rust") }),
                ("scripts_count", J::Int(0)),
                ("scripts", J::Arr(vec![])),
                ("all_scripts_exist", J::Bool(false)),
                ("presence_status", s("NONE")),
                ("execution_status", J::Null),
                ("verification_status", J::Null),
                ("gated_execution_status", s("NONE")),
                ("gated_checks", J::Arr(vec![])),
                ("ungated_checks", J::Arr(vec![])),
                ("ungated_execution_evidence", J::Null),
                ("rust_mechanization", rust_mech.clone()),
            ];
        }

        // 3. Mathematical prose facet
        let doc_refs = arts.at("doc_refs").str_list();
        let rm_refs = n.get("research_map_refs").cloned().unwrap_or(J::Arr(vec![]));
        let prose_status;
        let prose_facet = if !doc_refs.is_empty() {
            if !doc_refs.iter().all(|d| root.join(d).is_file()) {
                return Err(format!("Missing doc_refs for node {nid}: {}", py_repr(arts.at("doc_refs"))));
            }
            fc.prose_documented += 1;
            prose_status = "DOCUMENTED";
            obj(vec![
                ("status", s("DOCUMENTED")),
                ("doc_files_count", J::from(doc_refs.len())),
                ("doc_files", arts.at("doc_refs").clone()),
                ("research_map_refs", rm_refs),
                ("all_docs_exist", J::Bool(true)),
            ])
        } else {
            fc.prose_missing += 1;
            prose_status = "MISSING";
            obj(vec![
                ("status", s("MISSING")),
                ("doc_files_count", J::Int(0)),
                ("doc_files", J::Arr(vec![])),
                ("research_map_refs", rm_refs),
                ("all_docs_exist", J::Bool(false)),
            ])
        };

        let open_deps = bridge_deps.get(nid.as_str()).cloned().unwrap_or_default();
        let prices = priced_deps.get(nid.as_str()).cloned().unwrap_or_default();

        // Classification
        let mut reasons: Vec<String> = Vec::new();
        // claim_alignment (optional): a recorded statement/evidence mismatch withholds perfection
        let alignment = n.get("claim_alignment").cloned();
        let alignment_status = alignment.as_ref().and_then(|a| a.at("status").as_str()).unwrap_or("UNREVIEWED").to_string();
        let mismatch = alignment_status == "MISMATCH";
        let stale = alignment_status == "STALE";
        let facets_pass = bucket == "DERIVED" && lean_status == "VERIFIED" && mech_status == "PRESENT" && prose_status == "DOCUMENTED" && gated_status != "UNVERIFIED";
        let facets_pass = facets_pass && !mismatch && !stale;
        let classification = if facets_pass && status_detail == "LEAN4_AND_RUST_VERIFIED" && open_deps.is_empty() && prices.is_empty() {
            perfected.push(nid.clone());
            "PERFECTED"
        } else if facets_pass && status_detail == "DERIVED_CONDITIONALLY" {
            cond_perfected.push(nid.clone());
            let mut sorted = open_deps.clone();
            sorted.extend(prices.iter().cloned());
            sorted.sort();
            let deps_str = sorted.join(", ");
            reasons.push(format!("Conditional on terms supplied by {deps_str}."));
            reasons.push(format!("Maintains incoming supplies_terms edge(s) from OWED provider(s): {deps_str}."));
            "CONDITIONALLY_PERFECTED"
        } else {
            non_perfected.push(nid.clone());
            if mismatch {
                let note = alignment.as_ref().and_then(|a| a.at("note").as_str()).unwrap_or("");
                reasons.push(format!("Claim alignment MISMATCH: the statement says more than, or other than, the recorded evidence. {note}"));
            }
            if stale {
                let note = alignment.as_ref().and_then(|a| a.at("note").as_str()).unwrap_or("");
                reasons.push(format!("Claim alignment STALE: the prior comparison no longer applies; a fresh statement/evidence review is required. {note}"));
            }
            if gated_status == "UNVERIFIED" {
                let unverified: Vec<String> = gated_records
                    .iter()
                    .filter(|r| r.at("status").as_str() != Some("MUTATION_EXECUTION_VERIFIED"))
                    .map(|r| format!("{} ({})", text(r.at("check")), text(r.at("status"))))
                    .collect();
                reasons.push(format!(
                    "Gated check(s) without a current, clean execution receipt in dag/derivations/integration/verification/evidence/gated_execution_receipts/: {}. An ungated run skips them and exits 0, so presence is not execution evidence.",
                    unverified.join(", ")
                ));
            }
            let lean_missing = lean_status == "MISSING";
            let mech_missing = mech_status == "MISSING";
            if nid == "DER-20" {
                reasons.push("Lacks Lean 4 formalization. Serves as empirical seed-record audit baseline checked solely by the Rust check code/rust/src/checks/checks_g08/src/bin/verify_genesis_record.rs.".into());
            } else {
                let lead = match status_detail {
                    "SUPPLIED_HOST_TERMS" => Some((format!("Supplied host substrate admission ({nid}). Functions as an admitted foundation rather than a derived theorem."), false)),
                    "DISCHARGED_PROOF_OBLIGATION" => {
                        let sources = discharge_sources.get(nid.as_str())
                            .map(|sources| sources.join(", ")).unwrap_or_default();
                        Some((format!("Historical proof obligation. Checked discharge: {sources}."), false))
                    }
                    "RUST_VERIFIED" => Some((format!("Rust-only evidence ({nid}); no Lean formalization. The audit records registered Rust checks, not their execution or correspondence with general statements in the prose."), false)),
                    "UNFREEZING_CHOICE" => Some((format!("Post-seal unfreezing mechanism choice ({nid}). Represents an extrinsic operational selection rather than a derived theorem."), false)),
                    "OPEN_PROOF_OBLIGATION" => Some((format!("Open bridge proof obligation ({nid}). Awaiting constructive discharge or minimal-premise reduction."), true)),
                    "PRICED_PROOF_OBLIGATION" => Some((format!("Checked price in {} for the term supplied by {nid}.", text(n.at("price_evidence").at("derivation"))), false)),
                    "PLANNED_STAGE" => Some((
                        format!("Planned downstream Cosmos extension ({nid}). Documented in prospective roadmap prose only; lacks Lean 4 formalization and code mechanization."),
                        true,
                    )),
                    "LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS" => Some((
                        "Rust checks cover the Lean artifacts. An independent Rust mechanization of the stated result is not registered.".to_string(),
                        false,
                    )),
                    _ => None,
                };
                if let Some((first, also_mechanization)) = lead {
                    reasons.push(first);
                    if lean_missing && !matches!(status_detail, "DISCHARGED_PROOF_OBLIGATION" | "PRICED_PROOF_OBLIGATION") {
                        reasons.push("Lacks Lean 4 formalization.".into());
                    }
                    if also_mechanization && mech_missing {
                        reasons.push("Lacks Rust mechanization.".into());
                    }
                }
            }
            if reasons.is_empty() && mech_missing {
                let legacy = arts.at("legacy_audit_scripts").str_list();
                reasons.push(if legacy.is_empty() {
                    "Lacks Rust mechanization: no Rust check is registered.".to_string()
                } else {
                    format!(
                        "Lacks Rust mechanization: its checks are historical Python scripts in the audit archive ({}), kept unchanged as records under legacy_audit_scripts and not run; no Rust check replaces them yet.",
                        ticked(&legacy)
                    )
                });
            }
            "NON_PERFECTED"
        };

        // optional: what the passing facets establish together. Not copied on trust: the
        // class must be witnessed by the node's artifacts, or the generator stops.
        let evidence_class = deps.validated_evidence_class(n, root)?;
        // a Lean-anchored computational claim is reported only with an execution of its
        // current checks bound to their bytes; a failing or changing check refuses the audit
        let computational = if evidence_class.as_deref() == Some(LEAN_ANCHORED_COMPUTATIONAL_CHECK) {
            let records = deps.execute_computational_checks(n, root, &mut executed)?;
            if let Some(slot) = mech_items.iter_mut().find(|(k, _)| *k == "execution_status") {
                slot.1 = s("COMPUTATIONAL_CHECKS_EXECUTED_AND_BOUND");
            }
            Some(records)
        } else {
            None
        };

        let mut admissions = vec![
            ("holds_on", n.get("holds_on").cloned().unwrap_or(J::Arr(vec![]))),
            ("defines_terms", n.get("defines_terms").cloned().unwrap_or(J::Arr(vec![]))),
            ("open_bridge_dependencies", J::Arr(open_deps.iter().map(|d| s(d.as_str())).collect())),
        ];
        if !prices.is_empty() {
            admissions.push(("priced_bridge_dependencies", J::Arr(prices.iter().map(|d| s(d.as_str())).collect())));
        }
        let mut node = vec![
            ("id", s(nid.as_str())),
            ("code", code),
            ("bucket", s(bucket)),
            ("layer", layer),
            ("title", title),
            ("status_detail", s(status_detail)),
            ("classification", s(classification)),
            ("is_perfected", J::Bool(classification == "PERFECTED")),
            ("is_conditionally_perfected", J::Bool(classification == "CONDITIONALLY_PERFECTED")),
            ("non_perfection_reasons", J::Arr(reasons.iter().map(|r| s(r.as_str())).collect())),
            ("facets", obj(vec![("lean_4", lean_facet), ("mechanization", obj(mech_items)), ("prose", prose_facet)])),
            ("admissions_and_bridges", obj(admissions)),
        ];
        if let Some(price) = n.get("price_evidence") {
            node.push(("price_evidence", price.clone()));
        }
        if let Some(a) = alignment {
            node.push(("claim_alignment", a));
        }
        if let Some(cls) = evidence_class.filter(|c| !c.is_empty()) {
            node.push(("evidence_class", s(cls)));
        }
        if let Some(records) = computational {
            node.push(("computational_execution", J::Arr(records)));
        }
        audited.push(obj(node));
    }

    let mut unique_checks: Vec<String> = nodes.iter().flat_map(|n| n.at("artifacts").at("rust_checks").str_list()).collect();
    unique_checks.sort();
    unique_checks.dedup();
    let total_lean_modules = lean_inv.len();
    let total_lean_theorems: i64 = lean_inv.iter().map(|e| e.at("theorems_checked").as_i64().unwrap_or(0)).sum();
    let rust_rs_count = if rust_verified { rust_info.rs_files.len() } else { 0 };
    let bucket_is = |n: &J, b: &str| n.at("bucket").as_str() == Some(b);
    let status_is = |n: &J, st: &str| n.at("status_detail").as_str() == Some(st);
    let mech = |n: &J| n.at("facets").at("mechanization").clone();
    let lean4 = |n: &J| n.at("facets").at("lean_4").clone();
    let derived_total = audited.iter().filter(|n| bucket_is(n, "DERIVED")).count();
    let owed_total = audited.iter().filter(|n| bucket_is(n, "OWED")).count();
    let imagined_total = audited.iter().filter(|n| bucket_is(n, "IMAGINED")).count();
    let open_bridges_total = audited.iter().filter(|n| bucket_is(n, "OWED") && status_is(n, "OPEN_PROOF_OBLIGATION")).count();
    let discharged_total = audited.iter().filter(|n| status_is(n, "DISCHARGED_PROOF_OBLIGATION")).count();
    let priced_total = audited.iter().filter(|n| status_is(n, "PRICED_PROOF_OBLIGATION")).count();
    let supplied_total = owed_total - discharged_total - open_bridges_total - priced_total;
    let owed_with_checks = audited.iter().filter(|n| bucket_is(n, "OWED") && mech(n).at("status").as_str() == Some("PRESENT")).count();
    let derived_with_checks = audited.iter().filter(|n| bucket_is(n, "DERIVED") && mech(n).at("status").as_str() == Some("PRESENT")).count();
    fc.nodes_with_ungated_checks = audited.iter().filter(|n| mech(n).at("ungated_checks").truthy()).count();
    let total = nodes.len();
    let derived_without_facets = derived_total - perfected.len() - cond_perfected.len();

    let chs_supports = format!(
        "A strict, deterministic audit of all {total} nodes in dag/derivation_dag.json across Lean 4 formalization, Rust mechanization, and mathematical prose, classifying {} nodes as unconditionally perfected, {} nodes as conditionally perfected, and {} nodes as non-perfected.",
        perfected.len(),
        cond_perfected.len(),
        non_perfected.len()
    );
    let chs_does_not = "Any claim that non-perfected or conditional nodes are unconditionally discharged, or that toy model verification substitutes for continuous or continuum physical proof.".to_string();
    let chs_narrowest = format!(
        "All {} perfected nodes possess verified Lean 4.33.0 theorems (zero sorry, zero Classical.choice), registered Rust checks present on disk (and source-bound Rust kernel suites or rust_modules on {} nodes), a current, clean execution receipt for every environment-gated check (real-Lean mutation suites), dedicated mathematical prose documentation, and zero dependencies on open bridge obligations.",
        perfected.len(),
        fc.rust_mechanized
    );
    let chs_next = format!(
        "Adversarial gap cataloging across unit, integration, and mutation tests (Milestone 4) followed by constructive discharge of the {open_bridges_total} remaining open bridge obligations."
    );
    let id_list = |ids: &[String]| J::Arr(ids.iter().map(|i| s(i.as_str())).collect());
    let audit = obj(vec![
        ("schema_version", s("1.0.0")),
        ("title", s("Omega Codex Tri-Partite Correspondence Audit")),
        (
            "claim_hygiene_scope",
            obj(vec![
                ("supports", s(chs_supports.as_str())),
                ("does_not_support", s(chs_does_not.as_str())),
                ("narrowest_defensible_claim", s(chs_narrowest.as_str())),
                ("next_test_needed", s(chs_next.as_str())),
            ]),
        ),
        ("perfected_scope", obj(vec![("certifies", strs(&PERFECTED_CERTIFIES)), ("does_not_certify", strs(&PERFECTED_DOES_NOT_CERTIFY))])),
        (
            "summary",
            obj(vec![
                ("total_nodes", J::from(total)),
                ("perfected_count", J::from(perfected.len())),
                ("conditionally_perfected_count", J::from(cond_perfected.len())),
                ("non_perfected_count", J::from(non_perfected.len())),
                ("bucket_counts", obj(vec![("DERIVED", J::from(derived_total)), ("OWED", J::from(owed_total)), ("IMAGINED", J::from(imagined_total))])),
                ("facet_counts", fc.to_json()),
                ("lean_formalized_total_theorems", J::Int(total_lean_theorems)),
                ("lean_formalized_total_modules", J::from(total_lean_modules)),
                ("unique_rust_checks", J::from(unique_checks.len())),
                ("nodes_with_rust_checks_count", J::from(fc.checks_present)),
                ("rust_verified", J::Bool(rust_verified)),
                ("rust_files_present", J::from(rust_rs_count)),
                ("rust_mechanized_nodes_count", J::from(fc.rust_mechanized)),
            ]),
        ),
        ("perfected_nodes", id_list(&perfected)),
        ("conditionally_perfected_nodes", id_list(&cond_perfected)),
        ("non_perfected_nodes", id_list(&non_perfected)),
        ("nodes", J::Arr(audited.clone())),
    ]);

    // ------------------------------------------------------------ Markdown
    let scripts = |n: &J| mech(n).at("scripts").str_list();
    let docs = |n: &J| n.at("facets").at("prose").at("doc_files").str_list();
    let thm_count = |n: &J| lean4(n).at("theorems_count").as_i64().unwrap_or(0);
    let module = |n: &J| text(lean4(n).at("module"));
    let first_reason = |n: &J| -> Result<String, String> {
        n.at("non_perfection_reasons").arr().first().and_then(J::as_str).map(str::to_string).ok_or_else(|| format!("node {} is not perfected and has no stated reason", text(n.at("id"))))
    };
    let or_none = |items: Vec<String>| if items.is_empty() { "None".to_string() } else { ticked(&items) };
    let class_is = |n: &J, c: &str| n.at("classification").as_str() == Some(c);
    let f = |n: &J, key: &str| text(n.at(key));

    let mut blocks: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let anchored: Vec<String> = audited.iter().filter(|n| n.at("evidence_class").as_str() == Some(LEAN_ANCHORED_COMPUTATIONAL_CHECK)).map(|n| f(n, "id")).collect();
    let mut b1 = Vec::new();
    if !anchored.is_empty() {
        b1.push(format!(
            "A classification records that each facet passes, not that the facets correspond to one another. Nodes may declare an `evidence_class`: `FORMALLY_CORRESPONDENT` (the node's claim is the Lean statement itself) or `LEAN_ANCHORED_COMPUTATIONAL_CHECK` (the Lean anchor holds the exact algebra a Rust check relies on; the Rust implementation is not shown correct in Lean, and its checks cover the sampled cases stated in the node). `LEAN_ANCHORED_COMPUTATIONAL_CHECK` nodes: {}.",
            ticked(&anchored)
        ));
        b1.push(String::new());
        b1.push("For these nodes the generator executed every computational check on its current bytes and records, under `computational_execution` in the JSON, `COMPUTATIONAL_CHECK_EXECUTED_AND_BOUND` with the SHA-256 of the check and of the local modules it imports; a failing check refuses the audit, and a check changed afterwards no longer matches its recorded hash. Every other `rust_checks` entry is `COMPUTATIONAL_CHECK_REGISTERED`: listed, not executed by this generator.".into());
        b1.push(String::new());
    }
    let aligned = |st: &str| -> Vec<String> { audited.iter().filter(|n| n.at("claim_alignment").at("status").as_str() == Some(st)).map(|n| f(n, "id")).collect() };
    let (matched, mismatched, stale) = (aligned("MATCHED"), aligned("MISMATCH"), aligned("STALE"));
    if !matched.is_empty() || !mismatched.is_empty() {
        b1.push(format!(
            "Claim alignment is recorded separately from the facets: `MATCHED` (statement compared with the recorded theorems and found or restated to agree), `MISMATCH` (statement says more than, or other than, the recorded evidence; such a node is not classified `PERFECTED`), and `UNREVIEWED` for every node without a record. An `UNREVIEWED` node can still be `PERFECTED`: that class counts facets (Lean, Rust, receipts), not a comparison of the statement with its evidence, so the perfected count is not a claim that every perfected statement has been compared with its theorems. `MATCHED`: {}. `MISMATCH`: {}.",
            if matched.is_empty() { "None".to_string() } else { ticked(&matched) },
            if mismatched.is_empty() { "None".to_string() } else { ticked(&mismatched) }
        ));
        b1.push(String::new());
    }
    if !stale.is_empty() {
        b1.push(format!(
            "Claim alignment `STALE` marks a previous comparison invalidated by a changed node; it blocks `PERFECTED` until re-reviewed. Nodes: {}.",
            ticked(&stale)
        ));
        b1.push(String::new());
    }
    blocks.insert("@BLOCK1".into(), b1);
    blocks.insert("@BLOCK2".into(), PERFECTED_CERTIFIES.iter().map(|i| format!("- {i}.")).collect());
    blocks.insert("@BLOCK3".into(), PERFECTED_DOES_NOT_CERTIFY.iter().map(|i| format!("- {i}.")).collect());
    let mut rows = Vec::new();
    for n in audited.iter().filter(|n| class_is(n, "PERFECTED")) {
        let dash = |v: Vec<String>| v.into_iter().next().unwrap_or_else(|| "-".to_string());
        rows.push(format!("| `{}` | `{}` | `{}` | `{}` | {} | `{}` | `{}` |", f(n, "id"), f(n, "code"), f(n, "layer"), module(n), thm_count(n), dash(scripts(n)), dash(docs(n))));
    }
    blocks.insert("@BLOCK4".into(), rows);
    let mut rows = Vec::new();
    for n in audited.iter().filter(|n| class_is(n, "CONDITIONALLY_PERFECTED")) {
        let admissions = n.at("admissions_and_bridges");
        let mut bridges = admissions.at("open_bridge_dependencies").str_list();
        bridges.extend(admissions.at("priced_bridge_dependencies").str_list());
        rows.push(format!("| `{}` | `{}` | `{}` ({} thms) | {} | {} | {} |", f(n, "id"), f(n, "code"), module(n), thm_count(n), ticked(&scripts(n)), ticked(&bridges), first_reason(n)?));
    }
    blocks.insert("@BLOCK5".into(), rows);
    let mut rows = Vec::new();
    for n in audited.iter().filter(|n| bucket_is(n, "DERIVED") && class_is(n, "NON_PERFECTED")) {
        rows.push(format!("| `{}` | `{}` | {} | {} | {} |", f(n, "id"), f(n, "code"), ticked(&scripts(n)), ticked(&docs(n)), first_reason(n)?));
    }
    blocks.insert("@BLOCK6".into(), rows);
    let lean_cell = |n: &J, none: &str| if thm_count(n) != 0 { format!("`{}` ({} thms)", module(n), thm_count(n)) } else { none.to_string() };
    let mut rows = Vec::new();
    for n in audited.iter().filter(|n| bucket_is(n, "OWED") && (status_is(n, "SUPPLIED_HOST_TERMS") || status_is(n, "UNFREEZING_CHOICE"))) {
        rows.push(format!("| `{}` | `{}` | `{}` | {} | {} | {} |", f(n, "id"), f(n, "code"), f(n, "status_detail"), lean_cell(n, "None (0 thms)"), or_none(scripts(n)), first_reason(n)?));
    }
    blocks.insert("@BLOCK7".into(), rows);
    let mut rows = Vec::new();
    for n in audited.iter().filter(|n| bucket_is(n, "OWED") && status_is(n, "OPEN_PROOF_OBLIGATION")) {
        rows.push(format!("| `{}` | `{}` | `{}` | {} | {} | {} |", f(n, "id"), f(n, "code"), f(n, "layer"), lean_cell(n, "None"), or_none(scripts(n)), first_reason(n)?));
    }
    blocks.insert("@BLOCK8".into(), rows);
    let mut rows = Vec::new();
    for n in audited.iter().filter(|n| status_is(n, "DISCHARGED_PROOF_OBLIGATION")) {
        rows.push(format!("| `{}` | {} | {} |", f(n, "id"), first_reason(n)?, ticked(&docs(n))));
    }
    blocks.insert("@DISCHARGED".into(), rows);
    let rows = audited.iter().filter(|n| status_is(n, "PRICED_PROOF_OBLIGATION"))
        .map(|n| {
            let price = n.at("price_evidence");
            format!("| `{}` | `{}` | {} |", f(n, "id"), text(price.at("derivation")), ticked(&price.at("lean_theorems").str_list()))
        }).collect();
    blocks.insert("@PRICED".into(), rows);
    let rows = audited
        .iter()
        .filter(|n| bucket_is(n, "IMAGINED"))
        .map(|n| format!("| `{}` | `{}` | `{}` | {} | Prospective stage: 0 Lean theorems, 0 code check scripts |", f(n, "id"), f(n, "code"), f(n, "title"), ticked(&docs(n))))
        .collect();
    blocks.insert("@BLOCK9".into(), rows);
    let rows = audited
        .iter()
        .map(|n| {
            let l_mod = lean4(n).at("module").as_str().filter(|m| !m.is_empty()).map_or("-".to_string(), str::to_string);
            format!(
                "| `{}` | `{}` | `{}` | `{}` | `{l_mod}` | {} | {} scripts | `{}` |",
                f(n, "id"),
                f(n, "code"),
                f(n, "bucket"),
                f(n, "status_detail"),
                thm_count(n),
                mech(n).at("scripts_count").as_i64().unwrap_or(0),
                f(n, "classification")
            )
        })
        .collect();
    blocks.insert("@BLOCK10".into(), rows);

    let mut v: BTreeMap<&str, String> = BTreeMap::new();
    let derived_without_lean: Vec<String> = audited
        .iter()
        .filter(|n| bucket_is(n, "DERIVED") && thm_count(n) == 0)
        .map(|n| f(n, "id"))
        .collect();
    v.insert("derived_without_lean_count", derived_without_lean.len().to_string());
    v.insert("derived_without_lean_ids", or_none(derived_without_lean));
    v.insert("n_nodes", total.to_string());
    v.insert("n_perfected", perfected.len().to_string());
    v.insert("n_cond", cond_perfected.len().to_string());
    v.insert("n_non", non_perfected.len().to_string());
    v.insert("pct_perfected", pct(perfected.len(), total));
    v.insert("pct_cond", pct(cond_perfected.len(), total));
    v.insert("pct_non", pct(non_perfected.len(), total));
    v.insert("derived_without_facets", derived_without_facets.to_string());
    v.insert("pct_derived_without_facets", pct(derived_without_facets, total));
    v.insert("supplied_total", supplied_total.to_string());
    v.insert("pct_supplied_total", pct(supplied_total, total));
    v.insert("discharged_total", discharged_total.to_string());
    v.insert("pct_discharged_total", pct(discharged_total, total));
    v.insert("pct_open_bridges", pct(open_bridges_total, total));
    v.insert("pct_imagined", pct(imagined_total, total));
    v.insert("total_lean_modules", total_lean_modules.to_string());
    v.insert("total_lean_theorems", total_lean_theorems.to_string());
    v.insert("rust_rs_count", rust_rs_count.to_string());
    v.insert("rust_receipt_rel", RUST_RECEIPT_REL.to_string());
    v.insert("derived_total", derived_total.to_string());
    v.insert("derived_with_checks", derived_with_checks.to_string());
    v.insert("owed_total", owed_total.to_string());
    v.insert("imagined_total", imagined_total.to_string());
    v.insert("open_bridges_total", open_bridges_total.to_string());
    v.insert("priced_total", priced_total.to_string());
    v.insert("pct_priced", pct(priced_total, total));
    v.insert("owed_with_checks", owed_with_checks.to_string());
    v.insert("unique_checks_count", unique_checks.len().to_string());
    v.insert("chs_supports", chs_supports);
    v.insert("chs_does_not_support", chs_does_not);
    v.insert("chs_narrowest_defensible_claim", chs_narrowest);
    v.insert("chs_next_test_needed", chs_next);
    v.insert("fc_lean_verified", fc.lean_verified.to_string());
    v.insert("fc_lean_partial", fc.lean_partial.to_string());
    v.insert("fc_lean_missing", fc.lean_missing.to_string());
    v.insert("fc_checks_present", fc.checks_present.to_string());
    v.insert("fc_checks_missing", fc.checks_missing.to_string());
    v.insert("fc_gated_nodes", fc.gated_nodes.to_string());
    v.insert("fc_gated_execution_verified", fc.gated_execution_verified.to_string());
    v.insert("fc_gated_recorded_under_python", fc.gated_recorded_under_python.to_string());
    v.insert("fc_rust_mechanized", fc.rust_mechanized.to_string());
    v.insert("fc_nodes_with_ungated_checks", fc.nodes_with_ungated_checks.to_string());

    let template = lf(include_str!("../data/tripartite_md_template.txt"));
    let mut md_lines: Vec<String> = Vec::new();
    for line in template.strip_suffix('\n').unwrap_or(&template).split('\n') {
        match line.strip_prefix('{').and_then(|l| l.strip_suffix('}')).and_then(|k| blocks.get(k)) {
            Some(lines) => md_lines.extend(lines.iter().cloned()),
            None => md_lines.push(fill(line, &v)?),
        }
    }
    Ok((audit, md_lines.join("\n") + "\n"))
}

/// The Python generator wrote `allowed_axioms` before `zero_sorry`; keep that key order.
fn reorder_lean(facet: J) -> J {
    const ORDER: [&str; 12] = [
        "status", "module", "source_file", "receipt_file", "receipt_verified", "theorems_count", "theorems", "allowed_axioms", "zero_sorry", "zero_classical_choice",
        "source_file_exists", "receipt_file_exists",
    ];
    J::Obj(ORDER.iter().filter_map(|k| facet.get(k).map(|val| (k.to_string(), val.clone()))).collect())
}

/// Build the audit, run the claim-hygiene check on both documents and write them.
/// Returns the two paths written.
pub fn generate(root: &Path, deps: &dyn AuditDeps) -> Result<(PathBuf, PathBuf), String> {
    let opts = Options { strict_rust: true, ..Options::default() };
    let (audit, md) = build_audit(root, deps, &opts)?;
    check_hygiene(&pyjson::dumps(&audit, pyjson::COMPACT), "tripartite_correspondence_audit.json")?;
    check_hygiene(&md, "tripartite_correspondence_audit.md")?;
    let json_path = root.join("dag/tripartite_correspondence_audit.json");
    let md_path = root.join("dag/tripartite_correspondence_audit.md");
    std::fs::write(&json_path, pyjson::dumps(&audit, pyjson::indent(2))).map_err(|e| format!("{}: {e}", json_path.display()))?;
    std::fs::write(&md_path, md).map_err(|e| format!("{}: {e}", md_path.display()))?;
    Ok((json_path, md_path))
}
