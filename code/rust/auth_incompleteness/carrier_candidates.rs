//! Validator for the computability-carrier candidate inventory.
//!
//! A structural gate over computability_carrier_candidates.json: the record stays globally `open`,
//! no candidate is selected or admitted, every candidate carries exactly the eight required
//! admission fields with a ceiling and evidence, a `closed` field needs a closure basis, evidence
//! paths are relative without parent segments, and the candidate identifier set is exactly
//! {AIT-DTM0, PO-022, PO-023, AIT-PACKET4}. It admits nothing; it only refuses premature promotion.
//!
//! Evidence outside the recovered folder (PO-022 and PO-023 sources, the GenX lakefile) is not in
//! this repository, so `strict = false` collects it as unresolved; `strict = true` reproduces the
//! original all-must-exist rule. The original also searched the PO-022 and PO-023 Lean scaffolds;
//! those files are not recovered, so that check is reported as not rerunnable.

use crate::replay_packet::{map_path, ORIGINAL_PREFIX};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::fmt;
use std::path::Path;

pub const SCHEMA: &str = "ait.computability_carrier_candidates.v1";
pub const REQUIRED_TOP_LEVEL: [&str; 5] = ["schema_version", "authority_effect", "admission_status", "required_admission_fields", "candidates"];
pub const REQUIRED_IDS: [&str; 4] = ["AIT-DTM0", "PO-022", "PO-023", "AIT-PACKET4"];
pub const FIELD_STATUSES: [&str; 3] = ["open", "partial", "closed"];
pub const PROSE_DIR: &str = "atlas/papers/000_anomalon_cosmos/ANA-004-WDP/docs/authorization_incompleteness/sources/";
pub const RECORD_RELATIVE: &str =
    "coda_university/coda_research/authorization_an_incompleteness_theory/computability_carrier_candidates.json";

/// The record violates a structural rule; the text mirrors the PowerShell throw text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CarrierRecordError(pub String);

impl fmt::Display for CarrierRecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for CarrierRecordError {}

type R<T> = Result<T, CarrierRecordError>;

fn fail<T>(message: impl Into<String>) -> R<T> {
    Err(CarrierRecordError(message.into()))
}

/// Existence test for evidence paths in this repository: the mapped path, or for an original
/// path the prose file beside the evidence tree.
pub fn default_exists(root: &Path) -> impl Fn(&str) -> bool + '_ {
    move |relative: &str| {
        if root.join(map_path(relative)).exists() {
            return true;
        }
        relative.strip_prefix(ORIGINAL_PREFIX).is_some_and(|rest| root.join(PROSE_DIR).join(rest).exists())
    }
}

fn text<'a>(value: &'a Value, what: &str) -> R<&'a str> {
    value.as_str().map_or_else(|| fail(format!("{what} is not a string")), Ok)
}

fn nonblank(value: &Value) -> bool {
    value.as_str().is_some_and(|s| !s.trim().is_empty())
}

struct Walk<'a, F: Fn(&str) -> bool> {
    exists: &'a F,
    strict: bool,
    unresolved: BTreeSet<String>,
}

impl<F: Fn(&str) -> bool> Walk<'_, F> {
    fn evidence(&mut self, cid: &str, name: &str, paths: &[Value]) -> R<()> {
        for path in paths {
            let relative = text(path, &format!("candidate {cid} field {name} evidence"))?;
            let b = relative.as_bytes();
            if relative.starts_with('/') || (b.len() > 1 && b[1] == b':') || relative.split('/').any(|s| s == "..") {
                return fail(format!("candidate {cid} field {name} has unsafe evidence path"));
            }
            if !(self.exists)(relative) {
                if self.strict {
                    return fail(format!("candidate {cid} field {name} evidence is absent"));
                }
                self.unresolved.insert(relative.to_string());
            }
        }
        Ok(())
    }

    fn field(&mut self, cid: &str, name: &str, field: &Value) -> R<()> {
        let status = field["status"].as_str().unwrap_or("");
        if !FIELD_STATUSES.contains(&status) {
            return fail(format!("candidate {cid} field {name} has an invalid status"));
        }
        if status == "closed" && !nonblank(&field["closure_basis"]) {
            return fail(format!("candidate {cid} field {name} closed field lacks closure basis"));
        }
        if !nonblank(&field["ceiling"]) {
            return fail(format!("candidate {cid} field {name} lacks a ceiling"));
        }
        match field["evidence"].as_array() {
            Some(paths) if !paths.is_empty() => self.evidence(cid, name, paths),
            _ => fail(format!("candidate {cid} field {name} lacks evidence")),
        }
    }

    fn candidate(&mut self, candidate: &Value, required: &[&str], seen: &mut BTreeSet<String>) -> R<()> {
        let cid = text(&candidate["id"], "candidate id")?;
        if !seen.insert(cid.to_string()) {
            return fail("candidate identifiers must be unique");
        }
        if candidate["selected"] != json!(false) {
            return fail(format!("record is globally open; candidate {cid} cannot be selected"));
        }
        match candidate["admission_status"].as_str() {
            Some("admitted") => return fail(format!("candidate {cid} cannot be admitted while the record is open")),
            Some("open" | "partial") => {}
            _ => return fail(format!("candidate {cid} has an invalid admission status")),
        }
        let Some(fields) = candidate["fields"].as_object().filter(|f| f.len() == required.len()) else {
            return fail(format!("candidate {cid} has an invalid admission field set"));
        };
        for name in required {
            let Some(field) = fields.get(*name) else {
                return fail(format!("candidate {cid} is missing field {name}"));
            };
            self.field(cid, name, field)?;
        }
        Ok(())
    }
}

fn check_header(record: &Value) -> R<Vec<&str>> {
    let Some(top) = record.as_object().filter(|o| o.len() == REQUIRED_TOP_LEVEL.len()) else {
        return fail("record has an invalid top-level field set");
    };
    if let Some(key) = REQUIRED_TOP_LEVEL.iter().find(|k| !top.contains_key(**k)) {
        return fail(format!("record is missing required top-level field {key}"));
    }
    if top["schema_version"] != SCHEMA {
        return fail("record schema version is not supported");
    }
    if top["authority_effect"] != "None" {
        return fail("record authority effect must be None");
    }
    if top["admission_status"] != "open" {
        return fail("record must remain globally open");
    }
    let required = top["required_admission_fields"]
        .as_array()
        .and_then(|a| a.iter().map(Value::as_str).collect::<Option<Vec<&str>>>())
        .map_or_else(|| fail("record admission fields must be strings"), Ok)?;
    if required.len() != 8 {
        return fail("record must name exactly eight admission fields");
    }
    if required.iter().collect::<BTreeSet<_>>().len() != required.len() {
        return fail("record admission fields must be unique");
    }
    Ok(required)
}

fn check_direct(candidates: &[Value]) -> R<()> {
    let direct: Vec<&Value> = candidates.iter().filter(|c| c["id"] == "AIT-DTM0").collect();
    if direct.len() != 1 {
        return fail("direct-machine candidate is not unique");
    }
    let d = direct[0];
    let f = &d["fields"];
    let expectations = [
        (&d["admission_status"], "partial", "direct candidate status"),
        (&f["syntax_and_encoding"]["status"], "partial", "direct syntax ceiling"),
        (&f["execution_semantics"]["status"], "partial", "direct execution ceiling"),
        (&f["universality"]["status"], "open", "direct universality ceiling"),
    ];
    for (actual, wanted, label) in expectations {
        if *actual != wanted {
            let got = actual.as_str().map_or_else(|| actual.to_string(), str::to_string);
            return fail(format!("{label} expected '{wanted}' but got '{got}'"));
        }
    }
    Ok(())
}

/// Port of Test-CarrierRecord: a report, or the first structural violation.
pub fn validate_record(record: &Value, exists: &impl Fn(&str) -> bool, strict: bool) -> R<Value> {
    let required = check_header(record)?;
    let Some(candidates) = record["candidates"].as_array() else {
        return fail("record candidates must be an array");
    };
    let mut walk = Walk { exists, strict, unresolved: BTreeSet::new() };
    let mut seen = BTreeSet::new();
    for candidate in candidates {
        walk.candidate(candidate, &required, &mut seen)?;
    }
    if seen != REQUIRED_IDS.iter().map(|s| s.to_string()).collect() {
        return fail("record candidate identifiers do not match the declared inventory");
    }
    check_direct(candidates)?;
    Ok(json!({
        "candidates": seen,
        "unresolved_evidence": walk.unresolved,
        "scaffold_ceiling_check": "not_rerunnable_po022_po023_sources_not_recovered",
    }))
}

/// The five mutations of the original test: (label, mutated record, expected error fragment).
pub fn mutation_cases(record: &Value) -> Vec<(&'static str, Value, &'static str)> {
    let mut out = Vec::new();
    let mut m = record.clone();
    m["candidates"][0]["selected"] = json!(true);
    out.push(("premature selection mutation", m, "globally open"));
    let mut m = record.clone();
    m["candidates"][0]["admission_status"] = json!("admitted");
    out.push(("premature admission mutation", m, "cannot be admitted"));
    let mut m = record.clone();
    m["candidates"][0]["fields"]["universality"]["status"] = json!("closed");
    out.push(("unsupported closure mutation", m, "closed field lacks closure basis"));
    let mut m = record.clone();
    m["candidates"][0]["fields"]["syntax_and_encoding"]["evidence"][0] = json!("../outside.lean");
    out.push(("evidence path escape mutation", m, "unsafe evidence path"));
    let mut m = record.clone();
    if let Some(fields) = m["candidates"][0]["fields"].as_object_mut() {
        fields.remove("universality");
    }
    out.push(("missing field mutation", m, "invalid admission field set"));
    out
}
