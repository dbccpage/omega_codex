//! Schema for the normal-form standard (`coda.normal_form_standard.v1`).
//!
//! Ports `normal_forms/_golden_nfs/normal_form_standard_schema.py`: the
//! four-pillar relational schema profile, the classical spectrum,
//! reconstruction targets, the canonical terminal list and the documentation
//! lints. Every model forbids extra keys except `KeyComponentScreen`.
//!
//! AuthorityEffect: None.

use std::collections::BTreeSet;
use std::path::Path;

use super::contract_schema::must_be_false;
use super::lax::*;
use super::{finish, load_file, GoldenError, SchemaIssues, CANONICAL_TERMINALS};
use crate::contracts::pyvalue::{PyDict, PyValue};

/// The four pillar keys.
pub const PILLAR_IDS: [&str; 4] =
    ["anomaly_exclusion", "lossless_join", "dependency_preservation", "syntactic_decision"];

/// `ProfileDefinition`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProfileDefinition {
    pub name: String,
    pub scope: String,
    pub description: String,
}

/// `Pillar`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pillar {
    pub id: String,
    pub name: String,
    pub requirement: String,
}

/// `DocumentShape`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocumentShape {
    pub schema_version: String,
    pub contract_kinds: Vec<String>,
    pub identity_required: Vec<String>,
    pub purpose_required: Vec<String>,
    pub quadrilateral_required: Vec<String>,
    pub pillar_fields: Vec<String>,
    /// `authorization.certified_implies_authorized` (always false when valid).
    pub certified_implies_authorized: bool,
    pub terminal_route_mapping_rule: String,
}

/// `UniquenessRules`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniquenessRules {
    pub id_matches_filename: bool,
    pub one_file_per_id: bool,
}

/// `KeyComponentScreen` (extra keys allowed).
#[derive(Clone, Debug, PartialEq)]
pub struct KeyComponentScreen {
    pub note: String,
    pub extra: PyDict,
}

/// `SpectrumItem`.
#[derive(Clone, Debug, PartialEq)]
pub struct SpectrumItem {
    pub id: String,
    pub short_name: String,
    pub author: String,
    pub year: Option<i128>,
    pub mathematical_normal_form: bool,
    pub qualifies_as_true_normal_form: bool,
    pub qualification_gap: Option<String>,
    pub invariant: String,
    pub anomaly: String,
    pub reconstruction: String,
    pub dependency_preservation: Option<String>,
    pub key_component_screen: Option<KeyComponentScreen>,
    pub binary_fact_shape_defines_membership: Option<bool>,
    pub syntactic_decision: Option<String>,
    pub decidable_subclass_fence: Option<String>,
    pub unrestricted_first_order_status: Option<String>,
}

/// `ExtendedFormItem`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtendedFormItem {
    pub id: String,
    pub short_name: String,
    pub status: Option<String>,
    pub alias_of: Option<String>,
}

/// `DocumentationLint` (also the shape of `membership_checks`).
#[derive(Clone, Debug, PartialEq)]
pub struct DocumentationLint {
    pub id: String,
    pub qualifies_as_true_normal_form: Option<bool>,
    pub formal_statement_contains: Option<Vec<String>>,
    pub fields: Option<PyDict>,
}

/// `NormalFormStandard`: the root of the standard document.
#[derive(Clone, Debug, PartialEq)]
pub struct NormalFormStandard {
    pub standard_id: String,
    pub source: String,
    pub authority_effect: String,
    pub summary: String,
    pub profile: ProfileDefinition,
    pub reconstruction_targets: Vec<String>,
    pub decision_subjects: Vec<String>,
    pub decision_modes: Vec<String>,
    /// `decision_status_semantics.budget_unknown_policy`.
    pub budget_unknown_policy: String,
    pub pillars: Vec<Pillar>,
    pub true_normal_form_reconstruction_statuses: Vec<String>,
    pub document: DocumentShape,
    pub canonical_terminals: Vec<String>,
    pub uniqueness: UniquenessRules,
    pub spectrum: Vec<SpectrumItem>,
    pub extended_forms_defined_by_the_source: Vec<ExtendedFormItem>,
    pub named_in_the_source_without_a_definition: Vec<String>,
    pub documentation_lints: Vec<DocumentationLint>,
    pub membership_checks: Option<Vec<DocumentationLint>>,
}

fn read_profile(v: &PyValue, loc: &str, is: &mut Issues) -> Option<ProfileDefinition> {
    let d = as_model(v, loc, is)?;
    forbid_extra(d, &["name", "scope", "description"], loc, is);
    let name = required(d, "name", loc, is, read_str);
    let scope = required(d, "scope", loc, is, read_str);
    let description = required(d, "description", loc, is, read_str);
    Some(ProfileDefinition { name: name?, scope: scope?, description: description? })
}

fn read_pillar(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Pillar> {
    let d = as_model(v, loc, is)?;
    forbid_extra(d, &["id", "name", "requirement"], loc, is);
    let id = required(d, "id", loc, is, |v, l, i| read_literal(v, &PILLAR_IDS, l, i));
    let name = required(d, "name", loc, is, read_str);
    let requirement = required(d, "requirement", loc, is, read_str);
    Some(Pillar { id: id?, name: name?, requirement: requirement? })
}

fn read_shape(v: &PyValue, loc: &str, is: &mut Issues) -> Option<DocumentShape> {
    let d = as_model(v, loc, is)?;
    forbid_extra(
        d,
        &[
            "schema_version",
            "contract_kinds",
            "identity_required",
            "purpose_required",
            "quadrilateral_required",
            "pillar_fields",
            "authorization",
            "terminal_route_mapping_rule",
        ],
        loc,
        is,
    );
    let schema_version = required(d, "schema_version", loc, is, read_str);
    let contract_kinds = required(d, "contract_kinds", loc, is, read_str_list);
    let identity_required = required(d, "identity_required", loc, is, read_str_list);
    let purpose_required = required(d, "purpose_required", loc, is, read_str_list);
    let quadrilateral_required = required(d, "quadrilateral_required", loc, is, read_str_list);
    let pillar_fields = required(d, "pillar_fields", loc, is, read_str_list);
    let authorization = required(d, "authorization", loc, is, |v, l, i| {
        let m = as_model(v, l, i)?;
        forbid_extra(m, &["certified_implies_authorized"], l, i);
        with_default(m, "certified_implies_authorized", l, i, || false, must_be_false)
    });
    let rule = required(d, "terminal_route_mapping_rule", loc, is, read_str);
    Some(DocumentShape {
        schema_version: schema_version?,
        contract_kinds: contract_kinds?,
        identity_required: identity_required?,
        purpose_required: purpose_required?,
        quadrilateral_required: quadrilateral_required?,
        pillar_fields: pillar_fields?,
        certified_implies_authorized: authorization?,
        terminal_route_mapping_rule: rule?,
    })
}

fn read_uniqueness(v: &PyValue, loc: &str, is: &mut Issues) -> Option<UniquenessRules> {
    let d = as_model(v, loc, is)?;
    forbid_extra(d, &["id_matches_filename", "one_file_per_id"], loc, is);
    let a = with_default(d, "id_matches_filename", loc, is, || true, read_bool);
    let b = with_default(d, "one_file_per_id", loc, is, || true, read_bool);
    Some(UniquenessRules { id_matches_filename: a?, one_file_per_id: b? })
}

fn read_spectrum_item(v: &PyValue, loc: &str, is: &mut Issues) -> Option<SpectrumItem> {
    let d = as_model(v, loc, is)?;
    forbid_extra(
        d,
        &[
            "id",
            "short_name",
            "author",
            "year",
            "mathematical_normal_form",
            "qualifies_as_true_normal_form",
            "qualification_gap",
            "invariant",
            "anomaly",
            "reconstruction",
            "dependency_preservation",
            "key_component_screen",
            "binary_fact_shape_defines_membership",
            "syntactic_decision",
            "decidable_subclass_fence",
            "unrestricted_first_order_status",
        ],
        loc,
        is,
    );
    let id = required(d, "id", loc, is, read_str);
    let short_name = required(d, "short_name", loc, is, read_str);
    let author = required(d, "author", loc, is, read_str);
    let year = optional(d, "year", loc, is, read_int);
    let mnf = required(d, "mathematical_normal_form", loc, is, read_bool);
    let qualifies = required(d, "qualifies_as_true_normal_form", loc, is, read_bool);
    let gap = optional(d, "qualification_gap", loc, is, read_str);
    let invariant = required(d, "invariant", loc, is, read_str);
    let anomaly = required(d, "anomaly", loc, is, read_str);
    let reconstruction = required(d, "reconstruction", loc, is, read_str);
    let dp = optional(d, "dependency_preservation", loc, is, read_str);
    let kcs = optional(d, "key_component_screen", loc, is, |v, l, i| {
        let m = as_model(v, l, i)?;
        let note = required(m, "note", l, i, read_str)?;
        Some(KeyComponentScreen { note, extra: extra_of(m, &["note"]) })
    });
    let bfs = optional(d, "binary_fact_shape_defines_membership", loc, is, read_bool);
    let sd = optional(d, "syntactic_decision", loc, is, read_str);
    let fence = optional(d, "decidable_subclass_fence", loc, is, read_str);
    let fo = optional(d, "unrestricted_first_order_status", loc, is, read_str);
    Some(SpectrumItem {
        id: id?,
        short_name: short_name?,
        author: author?,
        year: year?,
        mathematical_normal_form: mnf?,
        qualifies_as_true_normal_form: qualifies?,
        qualification_gap: gap?,
        invariant: invariant?,
        anomaly: anomaly?,
        reconstruction: reconstruction?,
        dependency_preservation: dp?,
        key_component_screen: kcs?,
        binary_fact_shape_defines_membership: bfs?,
        syntactic_decision: sd?,
        decidable_subclass_fence: fence?,
        unrestricted_first_order_status: fo?,
    })
}

fn read_extended(v: &PyValue, loc: &str, is: &mut Issues) -> Option<ExtendedFormItem> {
    let d = as_model(v, loc, is)?;
    forbid_extra(d, &["id", "short_name", "status", "alias_of"], loc, is);
    let id = required(d, "id", loc, is, read_str);
    let short_name = required(d, "short_name", loc, is, read_str);
    let status = optional(d, "status", loc, is, read_str);
    let alias_of = optional(d, "alias_of", loc, is, read_str);
    Some(ExtendedFormItem { id: id?, short_name: short_name?, status: status?, alias_of: alias_of? })
}

fn read_lint(v: &PyValue, loc: &str, is: &mut Issues) -> Option<DocumentationLint> {
    let d = as_model(v, loc, is)?;
    forbid_extra(d, &["id", "qualifies_as_true_normal_form", "formal_statement_contains", "fields"], loc, is);
    let id = required(d, "id", loc, is, read_str);
    let q = optional(d, "qualifies_as_true_normal_form", loc, is, read_bool);
    let phrases = optional(d, "formal_statement_contains", loc, is, read_str_list);
    let fields = optional(d, "fields", loc, is, read_any_dict);
    Some(DocumentationLint {
        id: id?,
        qualifies_as_true_normal_form: q?,
        formal_statement_contains: phrases?,
        fields: fields?,
    })
}

impl NormalFormStandard {
    fn read(v: &PyValue, loc: &str, is: &mut Issues) -> Option<Self> {
        let d = as_model(v, loc, is)?;
        forbid_extra(
            d,
            &[
                "standard_id",
                "source",
                "authority_effect",
                "summary",
                "profile",
                "reconstruction_targets",
                "decision_subjects",
                "decision_modes",
                "decision_status_semantics",
                "pillars",
                "true_normal_form_reconstruction_statuses",
                "document",
                "canonical_terminals",
                "uniqueness",
                "spectrum",
                "extended_forms_defined_by_the_source",
                "named_in_the_source_without_a_definition",
                "documentation_lints",
                "membership_checks",
            ],
            loc,
            is,
        );
        let standard_id =
            required(d, "standard_id", loc, is, |v, l, i| read_literal(v, &["coda.normal_form_standard.v1"], l, i));
        let source = required(d, "source", loc, is, read_str);
        let authority_effect = required(d, "authority_effect", loc, is, |v, l, i| read_literal(v, &["None"], l, i));
        let summary = required(d, "summary", loc, is, read_str);
        let profile = required(d, "profile", loc, is, read_profile);
        let targets = required(d, "reconstruction_targets", loc, is, read_str_list);
        let subjects = required(d, "decision_subjects", loc, is, read_str_list);
        let modes = required(d, "decision_modes", loc, is, read_str_list);
        let semantics = required(d, "decision_status_semantics", loc, is, |v, l, i| {
            let m = as_model(v, l, i)?;
            forbid_extra(m, &["budget_unknown_policy"], l, i);
            required(m, "budget_unknown_policy", l, i, read_str)
        });
        let pillars = required(d, "pillars", loc, is, |v, l, i| read_list(v, l, i, read_pillar));
        let statuses = required(d, "true_normal_form_reconstruction_statuses", loc, is, read_str_list);
        let document = required(d, "document", loc, is, read_shape);
        let canonical = required(d, "canonical_terminals", loc, is, |v, l, i| {
            let terms = read_str_list(v, l, i)?;
            let unknown: BTreeSet<&String> =
                terms.iter().filter(|t| !CANONICAL_TERMINALS.contains(&t.as_str())).collect();
            if !unknown.is_empty() {
                let names: Vec<String> = unknown.iter().map(|s| format!("'{s}'")).collect();
                i.push(l, "value_error", format!("Value error, Unknown canonical terminals: {{{}}}", names.join(", ")));
                return None;
            }
            Some(terms)
        });
        let uniqueness = required(d, "uniqueness", loc, is, read_uniqueness);
        let spectrum = required(d, "spectrum", loc, is, |v, l, i| read_list(v, l, i, read_spectrum_item));
        let extended =
            required(d, "extended_forms_defined_by_the_source", loc, is, |v, l, i| read_list(v, l, i, read_extended));
        let named = required(d, "named_in_the_source_without_a_definition", loc, is, read_str_list);
        let lints = required(d, "documentation_lints", loc, is, |v, l, i| read_list(v, l, i, read_lint));
        let checks = optional(d, "membership_checks", loc, is, |v, l, i| read_list(v, l, i, read_lint));
        let model = NormalFormStandard {
            standard_id: standard_id?,
            source: source?,
            authority_effect: authority_effect?,
            summary: summary?,
            profile: profile?,
            reconstruction_targets: targets?,
            decision_subjects: subjects?,
            decision_modes: modes?,
            budget_unknown_policy: semantics?,
            pillars: pillars?,
            true_normal_form_reconstruction_statuses: statuses?,
            document: document?,
            canonical_terminals: canonical?,
            uniqueness: uniqueness?,
            spectrum: spectrum?,
            extended_forms_defined_by_the_source: extended?,
            named_in_the_source_without_a_definition: named?,
            documentation_lints: lints?,
            membership_checks: checks?,
        };
        let ids: BTreeSet<&str> = model.pillars.iter().map(|p| p.id.as_str()).collect();
        let expected: BTreeSet<&str> = PILLAR_IDS.iter().copied().collect();
        if ids != expected {
            let missing: Vec<String> = expected.difference(&ids).map(|s| format!("'{s}'")).collect();
            is.push(
                loc,
                "value_error",
                format!("Value error, Standard must declare exactly the 4 pillars. Missing: {{{}}}", missing.join(", ")),
            );
            return None;
        }
        Some(model)
    }

    /// `NormalFormStandard.model_validate(data)`.
    pub fn model_validate(data: &PyValue) -> Result<Self, SchemaIssues> {
        let mut is = Issues::default();
        let got = Self::read(data, "", &mut is);
        finish(got, is)
    }

    /// `NormalFormStandard.from_yaml_file(path)`, reading the JSON copy.
    pub fn from_json_file(path: &Path) -> Result<Self, GoldenError> {
        let data = load_file(path)?;
        Self::model_validate(&data).map_err(GoldenError::Invalid)
    }
}
