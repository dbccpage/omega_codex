//! Validator for `smplx.nf.contract.v0` four-pillar contracts.
//!
//! Ports `normal_forms/validate_v0.py`. Where the Python raises (a missing key
//! in the standard, an unhashable value, a non-dict where `.get` is called),
//! this returns `Err` carrying the Python exception kind.
//!
//! AuthorityEffect: None.

use std::path::Path;

use super::model::{
    as_text, canonical_default_set, check_index_status, check_schema_ref, check_verified_claim,
    declared_routes, lookup, path_stem, quadrilateral_of, reject_unknown_fields,
    route_image, Finding, FindingSink,
};
use super::pyvalue::{
    py_eq, py_is, py_repr, py_set, py_str, set_contains, unhashable, PyDict, PyValue, NONE,
};
use super::ContractError;
use super::parser::Flavor;

/// `validate_contract_v0(doc, standard, path=None, index_data=None)`.
pub fn validate_contract_v0(
    doc: &PyValue,
    standard: &PyDict,
    path: Option<&Path>,
    index_data: Option<&PyValue>,
) -> Result<Vec<Finding>, ContractError> {
    validate_v0_with(doc, standard, path, index_data, Flavor::Current)
}

pub(crate) fn validate_v0_with(
    doc: &PyValue,
    standard: &PyDict,
    path: Option<&Path>,
    index_data: Option<&PyValue>,
    flavor: Flavor,
) -> Result<Vec<Finding>, ContractError> {
    let mut sink = FindingSink::new(flavor.label(doc, path, "contract_v0"));
    let Some(doc) = doc.as_dict() else {
        sink.fail("document", "the file does not hold a mapping");
        return Ok(sink.into_findings());
    };
    let standard_value = PyValue::Dict(standard.clone());

    reject_unknown_fields(doc, &mut sink);
    let shape = standard_value.index("document")?;
    let version = doc.get_or_none("schema_version");
    if !py_eq(version, &PyValue::from("smplx.nf.contract.v0")) {
        sink.fail("schema_version", format!("expected smplx.nf.contract.v0, got {}", py_str(version)));
    }
    if !shape.index("contract_kinds")?.py_contains(doc.get_or_none("contract_kind"))? {
        sink.fail("contract_kind", "contract_kind is missing or outside the standard");
    }
    match flavor {
        Flavor::Current => check_schema_ref(doc, path, &mut sink, false),
        Flavor::Legacy => super::parser::legacy_schema_ref_v0(doc, path, &mut sink),
    }

    let empty = PyDict::new();
    let identity = match doc.get("identity").and_then(PyValue::as_dict) {
        Some(i) => i,
        None => {
            sink.fail("identity", "identity is missing");
            &empty
        }
    };
    for field in shape.index("identity_required")?.py_iter()? {
        let name = py_str(&field);
        if as_text(get_by(identity, &field)?).is_empty() {
            sink.fail("identity", format!("identity.{name} is missing"));
        }
    }
    let contract_id = identity.get_or_none("id");
    if let (Some(p), PyValue::Str(cid)) = (path, contract_id) {
        let stem = path_stem(p);
        if *cid != stem {
            sink.fail("id_filename_mismatch", format!("{cid} does not match {stem}"));
        }
    }
    check_index_status(identity, index_data, &mut sink)?;
    check_verified_claim(doc, identity, &mut sink);

    let purpose = doc.get("purpose").and_then(PyValue::as_dict).unwrap_or(&empty);
    for field in shape.index("purpose_required")?.py_iter()? {
        let name = py_str(&field);
        let value = get_by(purpose, &field)?;
        let non_empty_list = matches!(value, PyValue::List(l) if !l.is_empty());
        if name == "non_claims" {
            if !non_empty_list {
                sink.fail("non_claims", "purpose.non_claims needs at least one entry");
            }
        } else if name == "protected_skeleton" {
            if !non_empty_list {
                sink.fail("protected_skeleton", "purpose.protected_skeleton needs at least one entry");
            }
        } else if as_text(value).is_empty() {
            sink.fail("purpose", format!("purpose.{name} is missing"));
        }
    }

    if !matches!(doc.get("declarations_required"), Some(PyValue::List(l)) if !l.is_empty()) {
        sink.fail("declarations", "declarations_required needs at least one entry");
    }
    if !matches!(doc.get("validation_criteria"), Some(PyValue::List(l)) if !l.is_empty()) {
        sink.fail("validation", "validation_criteria needs at least one entry");
    }
    if declared_routes(doc).is_empty() {
        sink.fail("terminals", "terminal_routes needs at least one route");
    }

    let quad = match quadrilateral_of(doc) {
        Some(q) => q,
        None => {
            sink.fail("quadrilateral", "the four-pillar block is missing");
            &empty
        }
    };
    for field in shape.index("quadrilateral_required")?.py_iter()? {
        let name = py_str(&field);
        if !contains_by(quad, &field)? {
            sink.fail("quadrilateral", format!("quadrilateral.{name} is missing"));
        }
    }
    if quad.contains_key("qualifies_as_true_normal_form")
        && !matches!(quad.get_or_none("qualifies_as_true_normal_form"), PyValue::Bool(_))
    {
        sink.fail("quadrilateral", "qualifies_as_true_normal_form is not a boolean");
    }
    if as_text(quad.get_or_none("anomaly_exclusion")).is_empty() {
        sink.fail("anomaly_exclusion", "pillar I does not name an anomaly");
    }

    let pillar_fields = shape.index("pillar_fields")?.py_iter()?;
    for pillar in ["lossless_join", "dependency_preservation", "syntactic_decision"] {
        let Some(block) = quad.get(pillar).and_then(PyValue::as_dict) else {
            sink.fail(pillar, format!("pillar {pillar} is missing"));
            continue;
        };
        for field in &pillar_fields {
            let name = py_str(field);
            if as_text(get_by(block, field)?).is_empty() {
                sink.fail(pillar, format!("{pillar}.{name} is missing"));
            }
        }
    }

    if py_is(quad.get_or_none("qualifies_as_true_normal_form"), &PyValue::Bool(true)) {
        let lossless = quad.get_or_none("lossless_join");
        let empty_value = PyValue::Dict(PyDict::new());
        let holder = if lossless.truthy() { lossless } else { &empty_value };
        let status = holder.attr_get("status")?;
        let allowed = py_set(standard_value.index("true_normal_form_reconstruction_statuses")?)?;
        if !set_contains(&allowed, status)? {
            sink.fail(
                "true_form_reconstruction",
                format!(
                    "a true normal form needs reconstruction status in {}",
                    sorted_set_repr(&allowed)?
                ),
            );
        }
    }

    let canonical = match standard.get("canonical_terminals") {
        Some(v) => py_set(v)?,
        None => canonical_default_set(),
    };
    for route in declared_routes(doc) {
        if route_image(doc, &PyValue::from(route.as_str()), &canonical)?.is_none() {
            sink.fail("unmapped_terminal", format!("{route} has no canonical terminal"));
        }
    }

    let expected = shape.index("authorization")?.index("certified_implies_authorized")?;
    let authorized_ok = doc
        .get("authorization")
        .and_then(PyValue::as_dict)
        .is_some_and(|a| py_is(a.get_or_none("certified_implies_authorized"), expected));
    if !authorized_ok {
        sink.fail("authorization", "certified_implies_authorized must be false");
    }

    let no_checks = PyValue::List(Vec::new());
    let checks = standard.get("membership_checks").unwrap_or(&no_checks).py_iter()?;
    for check in &checks {
        if !py_eq(check.attr_get("id")?, contract_id) {
            continue;
        }
        let check_dict = check.as_dict().expect("attr_get succeeded on a dict");
        if let Some(wanted) = check_dict.get("qualifies_as_true_normal_form") {
            let actual = quad.get_or_none("qualifies_as_true_normal_form");
            if !py_is(actual, wanted) {
                sink.fail("membership", format!("qualifies_as_true_normal_form is {}", py_str(actual)));
            }
        }
        let definition = doc.get_or_none("definition");
        let empty_value = PyValue::Dict(PyDict::new());
        let holder = if definition.truthy() { definition } else { &empty_value };
        let statement = as_text(holder.attr_get("formal_statement")?).to_lowercase();
        let no_phrases = PyValue::List(Vec::new());
        for phrase in check_dict.get("formal_statement_contains").unwrap_or(&no_phrases).py_iter()? {
            let Some(text) = phrase.as_str() else {
                return Err(ContractError::Type(format!(
                    "'{}' object has no attribute 'lower'",
                    phrase.type_name()
                )));
            };
            if !statement.contains(&text.to_lowercase()) {
                sink.fail("membership", format!("formal statement does not contain {text}"));
            }
        }
        let fields = check_dict.get_or_none("fields");
        if fields.truthy() {
            let Some(table) = fields.as_dict() else {
                return Err(ContractError::Type(format!(
                    "'{}' object has no attribute 'items'",
                    fields.type_name()
                )));
            };
            let whole = PyValue::Dict(doc.clone());
            for (dotted, expected_value) in table.iter() {
                let actual = lookup(&whole, dotted);
                if !py_eq(actual, expected_value) {
                    sink.fail("membership", format!("{dotted} is {}", py_repr(actual)));
                }
            }
        }
    }
    Ok(sink.into_findings())
}

/// `d.get(key)` for a key given as a decoded value (non-string keys never
/// match the string keys of a decoded mapping).
pub(crate) fn get_by<'a>(d: &'a PyDict, key: &PyValue) -> Result<&'a PyValue, ContractError> {
    Ok(if contains_by(d, key)? { d.get_or_none(key.as_str().unwrap_or_default()) } else { &NONE })
}

/// `key in d` for a key given as a decoded value.
pub(crate) fn contains_by(d: &PyDict, key: &PyValue) -> Result<bool, ContractError> {
    if !key.hashable() {
        return Err(unhashable(key));
    }
    Ok(key.as_str().is_some_and(|k| d.contains_key(k)))
}

/// `repr(sorted(set_of_strings))`.
pub(crate) fn sorted_set_repr(items: &[PyValue]) -> Result<String, ContractError> {
    let mut strings = Vec::new();
    for item in items {
        match item {
            PyValue::Str(s) => strings.push(s.clone()),
            other => {
                return Err(ContractError::Type(format!(
                    "'<' not supported between instances of '{}' and 'str'",
                    other.type_name()
                )))
            }
        }
    }
    strings.sort();
    strings.dedup();
    let list = PyValue::List(strings.into_iter().map(PyValue::from).collect());
    Ok(py_repr(&list))
}
