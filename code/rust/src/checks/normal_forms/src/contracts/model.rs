//! Shared contract text, findings, and schema-ref resolution.
//!
//! Ports `normal_forms/contract_model.py`.
//!
//! AuthorityEffect: None.

use std::fmt;
use std::path::{Path, PathBuf};

use super::pyvalue::{py_eq, py_str, py_strip, set_contains, PyDict, PyValue, NONE};
use super::ContractError;

/// `CANONICAL_TERMINALS_DEFAULT`.
pub const CANONICAL_TERMINALS_DEFAULT: [&str; 16] = [
    "Preserve",
    "Repair",
    "Invalidate",
    "Recompute",
    "Serialize",
    "Lift",
    "Escalate",
    "Unsupported",
    "ClosureFailure",
    "BudgetUnknown",
    "ConservativeInvalidate",
    "Quarantine",
    "Decompose",
    "Refuse",
    "Reject",
    "Abstain",
];

/// `ALLOWED_TOP_LEVEL_KEYS`.
pub const ALLOWED_TOP_LEVEL_KEYS: [&str; 25] = [
    "schema_version",
    "schema_ref",
    "contract_kind",
    "identity",
    "classification",
    "purpose",
    "declarations_required",
    "evidence_required",
    "validation_criteria",
    "terminal_routes",
    "local_terminal_routes",
    "terminal_route_map",
    "canonical_terminal_map",
    "definition",
    "quadrilateral",
    "certification",
    "authorization",
    "failure_modes",
    "examples",
    "references",
    "proof_obligations",
    "obstruction_substrate",
    "activity_predicate",
    "authority_effect",
    "extensions",
];

/// The default canonical terminal set as Python set members.
pub fn canonical_default_set() -> Vec<PyValue> {
    CANONICAL_TERMINALS_DEFAULT.iter().map(|s| PyValue::from(*s)).collect()
}

/// One validation finding (`Finding` dataclass).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Finding {
    /// The file name or contract label the finding is about.
    pub path: String,
    /// Short machine code, such as `unknown_field`.
    pub code: String,
    /// Human-readable message.
    pub message: String,
}

impl Finding {
    /// Builds a finding.
    pub fn new(path: impl Into<String>, code: impl Into<String>, message: impl Into<String>) -> Self {
        Finding { path: path.into(), code: code.into(), message: message.into() }
    }

    /// `Finding.format()`: `"{path}: {code}: {message}"`.
    pub fn format(&self) -> String {
        format!("{}: {}: {}", self.path, self.code, self.message)
    }
}

impl fmt::Display for Finding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.format())
    }
}

/// Collects findings under one label (the Python `fail` closure).
#[derive(Debug)]
pub struct FindingSink {
    label: String,
    findings: Vec<Finding>,
}

impl FindingSink {
    /// A sink writing findings under `label`.
    pub fn new(label: impl Into<String>) -> Self {
        FindingSink { label: label.into(), findings: Vec::new() }
    }

    /// `fail(code, message)`.
    pub fn fail(&mut self, code: &str, message: impl Into<String>) {
        self.findings.push(Finding::new(self.label.clone(), code, message));
    }

    /// The collected findings.
    pub fn into_findings(self) -> Vec<Finding> {
        self.findings
    }
}

/// `load_yaml`: reads one JSON copy of a YAML file, keeping key order.
pub fn load_json(path: &Path) -> Result<PyValue, ContractError> {
    let text = std::fs::read_to_string(path).map_err(|e| ContractError::Io {
        path: path.display().to_string(),
        message: e.to_string(),
    })?;
    PyValue::from_json_str(&text).map_err(|e| ContractError::Json {
        path: path.display().to_string(),
        message: e.to_string(),
    })
}

/// `lookup(doc, dotted)`: follows a dotted key path, `None` when any step is missing.
pub fn lookup<'a>(doc: &'a PyValue, dotted: &str) -> &'a PyValue {
    let mut current = doc;
    for part in dotted.split('.') {
        match current.as_dict().and_then(|d| d.get(part)) {
            Some(next) => current = next,
            None => return &NONE,
        }
    }
    current
}

/// `quadrilateral_of(doc)`: `definition.quadrilateral`, else a top-level `quadrilateral`.
pub fn quadrilateral_of(doc: &PyDict) -> Option<&PyDict> {
    if let Some(def) = doc.get("definition").and_then(PyValue::as_dict) {
        if let Some(q) = def.get("quadrilateral").and_then(PyValue::as_dict) {
            return Some(q);
        }
    }
    doc.get("quadrilateral").and_then(PyValue::as_dict)
}

/// `as_text(value)`: stripped text of a value; lists are joined with spaces.
pub fn as_text(value: &PyValue) -> String {
    match value {
        PyValue::None => String::new(),
        PyValue::Str(s) => py_strip(s).to_string(),
        PyValue::List(items) => {
            let parts: Vec<String> = items.iter().map(as_text).collect();
            py_strip(&parts.join(" ")).to_string()
        }
        other => py_strip(&py_str(other)).to_string(),
    }
}

/// `route_image(doc, route, canonical)`: the canonical terminal a local route maps to.
///
/// Fails like Python when `route` is a list or dict (unhashable).
pub fn route_image(
    doc: &PyDict,
    route: &PyValue,
    canonical: &[PyValue],
) -> Result<Option<String>, ContractError> {
    if set_contains(canonical, route)? {
        return Ok(Some(py_str(route)));
    }
    for key in ["terminal_route_map", "canonical_terminal_map"] {
        if let Some(table) = doc.get(key).and_then(PyValue::as_dict) {
            let image = match route {
                PyValue::Str(r) => table.get(r),
                _ => None,
            };
            if let Some(PyValue::Str(img)) = image {
                if set_contains(canonical, &PyValue::from(img.as_str()))? {
                    return Ok(Some(img.clone()));
                }
            }
        }
    }
    Ok(None)
}

/// `declared_routes(doc)`: string entries of `terminal_routes` then `local_terminal_routes`.
pub fn declared_routes(doc: &PyDict) -> Vec<String> {
    let mut routes = Vec::new();
    for key in ["terminal_routes", "local_terminal_routes"] {
        if let Some(PyValue::List(values)) = doc.get(key) {
            routes.extend(values.iter().filter_map(|v| v.as_str().map(str::to_string)));
        }
    }
    routes
}

/// File name of a path (`Path.name`).
pub fn path_name(path: &Path) -> String {
    path.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()
}

/// File stem of a path (`Path.stem`).
pub fn path_stem(path: &Path) -> String {
    path.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()
}

/// `document_label(doc, path, fallback)`.
pub fn document_label(doc: &PyValue, path: Option<&Path>, fallback: &str) -> String {
    if let Some(p) = path {
        return path_name(p);
    }
    if let Some(identity) = doc.as_dict().and_then(|d| d.get("identity")).and_then(PyValue::as_dict) {
        let id = identity.get_or_none("id");
        if id.truthy() {
            return py_str(id);
        }
    }
    fallback.to_string()
}

/// Maps a reference written against the YAML tree onto the JSON copy:
/// a trailing `.yaml` becomes `.json`; other names are kept.
pub fn json_counterpart(reference: &str) -> String {
    match reference.strip_suffix(".yaml") {
        Some(stem) => format!("{stem}.json"),
        None => reference.to_string(),
    }
}

fn existing_file(p: &Path) -> Option<PathBuf> {
    if p.is_file() {
        Some(p.canonicalize().unwrap_or_else(|_| p.to_path_buf()))
    } else {
        None
    }
}

/// `resolve_schema_ref(contract_path, schema_ref)`.
///
/// Tries the reference relative to the contract, then `_golden_nfs/<name>`
/// beside the contract and one level up. Each candidate is looked up as its
/// JSON counterpart (see [`json_counterpart`]).
pub fn resolve_schema_ref(contract_path: &Path, schema_ref: &str) -> Option<PathBuf> {
    let parent = contract_path.parent().unwrap_or_else(|| Path::new(""));
    let mapped = json_counterpart(schema_ref);
    if let Some(p) = existing_file(&parent.join(&mapped)) {
        return Some(p);
    }
    let name = path_name(Path::new(&mapped));
    let mut candidates = vec![parent.join("_golden_nfs").join(&name)];
    if let Some(grand) = parent.parent() {
        candidates.push(grand.join("_golden_nfs").join(&name));
    }
    candidates.iter().find_map(|c| existing_file(c))
}

/// `reject_unknown_fields(doc, fail)`.
pub fn reject_unknown_fields(doc: &PyDict, sink: &mut FindingSink) {
    for key in doc.keys() {
        if !ALLOWED_TOP_LEVEL_KEYS.contains(&key) {
            sink.fail(
                "unknown_field",
                format!("unknown top-level field '{key}'; must be in extensions"),
            );
        }
    }
}

/// `check_schema_ref(doc, path, fail, require_path=...)`.
pub fn check_schema_ref(doc: &PyDict, path: Option<&Path>, sink: &mut FindingSink, require_path: bool) {
    let Some(schema_ref) = doc.get("schema_ref") else {
        return;
    };
    if require_path && path.is_none() {
        return;
    }
    let text = match schema_ref {
        PyValue::Str(s) if !py_strip(s).is_empty() => s,
        _ => {
            sink.fail("invalid_schema_ref", "schema_ref must be a non-empty string path");
            return;
        }
    };
    if let Some(p) = path {
        if resolve_schema_ref(p, text).is_none() {
            sink.fail("invalid_schema_ref", format!("schema_ref '{text}' does not exist on disk"));
        }
    }
}

/// `check_index_status(identity, index_data, fail)`.
pub fn check_index_status(
    identity: &PyDict,
    index_data: Option<&PyValue>,
    sink: &mut FindingSink,
) -> Result<(), ContractError> {
    let contract_id = identity.get_or_none("id");
    let (Some(index), PyValue::Str(cid)) = (index_data, contract_id) else {
        return Ok(());
    };
    let empty = PyValue::Dict(PyDict::new());
    let empty_list = PyValue::List(Vec::new());
    let contracts = index.attr_get_or("contracts", &empty)?;
    let draft = super::pyvalue::py_set(contracts.attr_get_or("draft", &empty_list)?)?;
    let status = {
        let cs = identity.get_or_none("contract_status");
        if cs.truthy() {
            cs
        } else {
            identity.get_or_none("status")
        }
    };
    if draft.iter().any(|d| py_eq(d, contract_id)) && py_eq(status, &PyValue::from("active")) {
        sink.fail(
            "misleading_active_status",
            format!("contract '{cid}' is indexed under draft but claims contract_status: active"),
        );
    }
    Ok(())
}

/// `check_verified_claim(doc, identity, fail)`.
pub fn check_verified_claim(doc: &PyDict, identity: &PyDict, sink: &mut FindingSink) {
    let status = identity.get_or_none("verification_status");
    let claimed = ["verified", "machine_checked"].iter().any(|s| py_eq(status, &PyValue::from(*s)));
    if !claimed {
        return;
    }
    let has_receipt = doc
        .get("certification")
        .and_then(PyValue::as_dict)
        .is_some_and(|c| c.get_or_none("verifier_receipt").truthy());
    if !has_receipt && !doc.get_or_none("evidence_required").truthy() {
        sink.fail(
            "unsupported_verified_status",
            format!(
                "contract claims verification_status: '{}' without verified receipt or checked proof",
                py_str(status)
            ),
        );
    }
}
