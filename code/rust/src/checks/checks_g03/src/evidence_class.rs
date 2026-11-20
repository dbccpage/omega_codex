//! Witness conditions of the optional `evidence_class` field of a DAG node, as the DAG
//! validator applies them. This is the part of the retired `scripts/dag_evidence_class.py`
//! that the validator calls; the execution binding of computational checks is not here.
//!
//! What a pass does not show: that the Lean statement says what the node's prose says.

use crate::pyjson::{py_repr_list, J};
use crate::source::Source;

pub const FORMALLY_CORRESPONDENT: &str = "FORMALLY_CORRESPONDENT";
pub const LEAN_ANCHORED_COMPUTATIONAL_CHECK: &str = "LEAN_ANCHORED_COMPUTATIONAL_CHECK";
pub const ALLOWED: [&str; 2] = [FORMALLY_CORRESPONDENT, LEAN_ANCHORED_COMPUTATIONAL_CHECK];
pub const COMPUTATIONAL: &str = "computational";
pub const DAG_META: &str = "dag_meta";
pub const LEAN_MUTATION: &str = "lean_mutation";

/// Declared roles of the checks that are not a computation of a node's claim. Anything not
/// listed is COMPUTATIONAL (fail closed), wherever the file lives.
pub const CHECK_ROLES: [(&str, &str); 2] = [
    ("code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs", DAG_META),
    ("code/rust/src/checks/checks_g08/tests/test_ftc_lean_mutations.rs", LEAN_MUTATION),
];

pub fn check_role(path: &str) -> &'static str {
    CHECK_ROLES.iter().find(|(p, _)| *p == path).map(|(_, r)| *r).unwrap_or(COMPUTATIONAL)
}

/// The entries of `artifacts.rust_checks` whose role is computational.
pub fn computational_checks(node: &J) -> Vec<String> {
    node.g("artifacts")
        .g("rust_checks")
        .items()
        .iter()
        .filter_map(|c| match c.as_str() {
            Some(s) if check_role(s) != COMPUTATIONAL => None,
            Some(s) => Some(s.to_string()),
            None => Some(c.repr()),
        })
        .collect()
}

/// The reasons the node's declared evidence_class is not witnessed (empty if it is, or if
/// the node declares none).
pub fn evidence_class_problems(node: &J, src: &Source) -> Vec<String> {
    let Some(cls_value) = node.get("evidence_class") else {
        return Vec::new();
    };
    let nid = node.g("id").as_str().unwrap_or("?").to_string();
    let cls = match cls_value.as_str() {
        Some(c) if ALLOWED.contains(&c) => c,
        _ => {
            return vec![format!(
                "{nid}: evidence_class {} is not one of {}",
                cls_value.repr(),
                py_repr_list(&ALLOWED)
            )]
        }
    };
    let mut problems = Vec::new();
    if node.g("bucket").as_str() != Some("DERIVED") {
        problems.push(format!("{nid}: evidence_class is only for DERIVED nodes, not {}", node.g("bucket").repr()));
    }
    let art = node.g("artifacts");
    let (lean_file, module, receipt_rel) = (art.g("lean_file"), art.g("lean_module"), art.g("receipt_json"));
    let theorems = art.g("lean_theorems");
    match (lean_file.as_str(), receipt_rel.as_str()) {
        (Some(lean_file), Some(receipt_rel)) if !lean_file.is_empty() && !receipt_rel.is_empty() && module.truthy() => {
            if !theorems.truthy() {
                problems.push(format!("{nid}: {cls} needs at least one Lean theorem"));
            } else {
                if !src.is_file(lean_file) {
                    problems.push(format!("{nid}: Lean file {lean_file} does not exist"));
                }
                if !src.is_file(receipt_rel) {
                    problems.push(format!("{nid}: receipt {receipt_rel} does not exist"));
                } else {
                    let receipt = match src.read_text(receipt_rel).and_then(|t| J::parse(&t)) {
                        Ok(r) => r,
                        Err(e) => {
                            problems.push(format!("{nid}: receipt {receipt_rel} is not JSON ({e})"));
                            return problems;
                        }
                    };
                    if receipt.g("verified") != &J::Bool(true) {
                        problems.push(format!("{nid}: receipt {receipt_rel} is not verified"));
                    }
                    if receipt.g("source").as_str() != Some(lean_file) {
                        problems.push(format!(
                            "{nid}: receipt {receipt_rel} is for {}, not {lean_file}",
                            receipt.g("source").repr()
                        ));
                    } else if src.is_file(lean_file)
                        && receipt.g("source_sha256").as_str() != src.sha256(lean_file).ok().as_deref()
                    {
                        problems.push(format!(
                            "{nid}: receipt {receipt_rel} source_sha256 does not match {lean_file} on disk (stale receipt)"
                        ));
                    }
                    match receipt.get("direct_imports") {
                        None => {}
                        Some(J::Obj(imports)) => {
                            for (imp_rel, imp_sha) in imports {
                                let current = if src.is_file(imp_rel) { src.sha256(imp_rel).ok() } else { None };
                                if current.is_none() || current.as_deref() != imp_sha.as_str() {
                                    problems.push(format!(
                                        "{nid}: receipt {receipt_rel} direct import {imp_rel} is missing or changed"
                                    ));
                                }
                            }
                        }
                        Some(_) => {
                            problems.push(format!("{nid}: receipt {receipt_rel} direct_imports is not an object"))
                        }
                    }
                    match receipt.get("dependencies") {
                        Some(deps @ J::Obj(_)) => {
                            let missing: Vec<String> = theorems
                                .items()
                                .iter()
                                .filter(|t| t.as_str().map(|name| !deps.has(name)).unwrap_or(true))
                                .map(|t| t.as_str().map(str::to_string).unwrap_or_else(|| t.repr()))
                                .collect();
                            if !missing.is_empty() {
                                problems.push(format!(
                                    "{nid}: theorems not in the receipt census: {}",
                                    py_repr_list(&missing)
                                ));
                            }
                        }
                        _ => problems.push(format!("{nid}: receipt {receipt_rel} has no dependency census")),
                    }
                }
            }
        }
        _ => problems.push(format!("{nid}: {cls} needs lean_file, lean_module and receipt_json")),
    }
    let comp = computational_checks(node);
    if cls == FORMALLY_CORRESPONDENT && !comp.is_empty() {
        problems.push(format!(
            "{nid}: FORMALLY_CORRESPONDENT but the claim rests on computational checks {}",
            py_repr_list(&comp)
        ));
    }
    if cls == LEAN_ANCHORED_COMPUTATIONAL_CHECK {
        if comp.is_empty() {
            problems.push(format!("{nid}: LEAN_ANCHORED_COMPUTATIONAL_CHECK needs a computational check script"));
        }
        for c in &comp {
            if !src.is_file(c) {
                problems.push(format!("{nid}: computational check {c} does not exist"));
            }
        }
    }
    problems
}

/// The node's evidence_class if witnessed, `None` if absent; an error naming every unmet
/// condition otherwise.
pub fn validated_evidence_class(node: &J, src: &Source) -> Result<Option<String>, String> {
    let problems = evidence_class_problems(node, src);
    if !problems.is_empty() {
        return Err(problems.join("; "));
    }
    Ok(node.get("evidence_class").and_then(|c| c.as_str()).map(str::to_string))
}
