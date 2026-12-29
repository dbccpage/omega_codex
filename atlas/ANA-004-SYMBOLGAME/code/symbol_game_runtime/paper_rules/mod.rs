//! Research-paper package gate rules. AuthorityEffect: None.
//!
//! Ported from `omega_codex/atlas/research/domain/rules`. Each rule reads a
//! package (relative path -> bytes) and returns PASS or FAIL with findings.
//! A PASS shows only that the named pattern was not found; it is not evidence
//! that a paper's mathematics is correct.
//!
//! Two rules judge Python syntax. This crate has no Python parser, so the
//! caller supplies syntax facts (`python_syntax`) for the files they read and
//! the rules decide over those facts. A rule that needs facts the caller did
//! not supply refuses instead of passing.

mod code_tests;
mod deposit;
mod latex;
mod lean;
mod math_claims;
mod notebooks;
mod package;
mod packaging;
pub mod pandoc;
pub mod review;
mod supplement;
mod text;

pub use package::{Package, PackageError};

use serde_json::{json, Map, Value};

/// Default severity of a rule, and the severity of each finding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Blocker,
    Major,
    Minor,
}

impl Severity {
    pub fn as_str(self) -> &'static str {
        match self {
            Severity::Blocker => "BLOCKER",
            Severity::Major => "MAJOR",
            Severity::Minor => "MINOR",
        }
    }
}

/// Static description of one rule.
#[derive(Debug, Clone, Copy)]
pub struct Meta {
    pub id: &'static str,
    pub name: &'static str,
    pub category: &'static str,
    pub severity: Severity,
    pub description: &'static str,
}

/// One defect found by a rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    pub severity: Severity,
    pub message: String,
    pub file_path: Option<String>,
    pub line_number: Option<usize>,
    pub remediation: Option<String>,
}

impl Finding {
    pub fn new(meta: &Meta, message: impl Into<String>) -> Self {
        Finding {
            severity: meta.severity,
            message: message.into(),
            file_path: None,
            line_number: None,
            remediation: None,
        }
    }
    pub fn at(mut self, path: impl Into<String>) -> Self {
        self.file_path = Some(path.into());
        self
    }
    pub fn line(mut self, line: usize) -> Self {
        self.line_number = Some(line);
        self
    }
    pub fn fix(mut self, remediation: impl Into<String>) -> Self {
        self.remediation = Some(remediation.into());
        self
    }
    pub fn sev(mut self, severity: Severity) -> Self {
        self.severity = severity;
        self
    }
}

/// The decided outcome of one rule over one package.
#[derive(Debug, Clone)]
pub struct Outcome {
    pub passed: bool,
    pub findings: Vec<Finding>,
    pub details: Value,
}

pub fn pass(details: Value) -> Outcome {
    Outcome {
        passed: true,
        findings: Vec::new(),
        details,
    }
}

pub fn fail(findings: Vec<Finding>, details: Value) -> Outcome {
    Outcome {
        passed: false,
        findings,
        details,
    }
}

/// FAIL with the findings when there are any, otherwise PASS; both carry `details`.
pub fn verdict(findings: Vec<Finding>, details: Value) -> Outcome {
    if findings.is_empty() {
        pass(details)
    } else {
        fail(findings, details)
    }
}

pub fn no_details() -> Value {
    Value::Object(Map::new())
}

/// Facts a rule needs that the package bytes alone cannot give.
#[derive(Debug, Default, Clone)]
pub struct Facts {
    /// Python syntax facts per path (see `deposit`), supplied by the caller.
    pub python_syntax: Map<String, Value>,
}

/// A rule's evaluation error: it could not decide.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleRefusal {
    pub code: &'static str,
    pub message: String,
}

pub type Evaluate = fn(&Meta, &Package, &Facts) -> Result<Outcome, RuleRefusal>;

pub struct Rule {
    pub meta: Meta,
    pub evaluate: Evaluate,
}

/// Every rule, in the order the Python `ALL_RULES` tuple listed them.
pub fn all_rules() -> Vec<&'static Rule> {
    let mut rules: Vec<&'static Rule> = Vec::new();
    rules.extend(deposit::RULES.iter());
    rules.extend(supplement::RULES.iter());
    rules.extend(packaging::RULES.iter());
    rules.extend(latex::RULES.iter());
    rules.extend(pandoc::RULES.iter());
    rules.extend(notebooks::RULES.iter());
    rules.extend(code_tests::RULES.iter());
    rules.extend(lean::RULES.iter());
    rules.extend(math_claims::RULES.iter());
    rules
}

pub fn find_rule(rule_id: &str) -> Option<&'static Rule> {
    all_rules().into_iter().find(|rule| rule.meta.id == rule_id)
}

pub fn meta_json(meta: &Meta) -> Value {
    json!({
        "rule_id": meta.id,
        "name": meta.name,
        "category": meta.category,
        "severity": meta.severity.as_str(),
        "description": meta.description,
    })
}

pub fn result_json(meta: &Meta, outcome: &Outcome) -> Value {
    let findings: Vec<Value> = outcome
        .findings
        .iter()
        .map(|f| {
            json!({
                "rule_id": meta.id,
                "severity": f.severity.as_str(),
                "message": f.message,
                "file_path": f.file_path,
                "line_number": f.line_number,
                "remediation": f.remediation,
            })
        })
        .collect();
    json!({
        "rule_id": meta.id,
        "name": meta.name,
        "category": meta.category,
        "severity": meta.severity.as_str(),
        "status": if outcome.passed { "PASS" } else { "FAIL" },
        "findings": findings,
        "details": outcome.details,
        "authority_effect": "None",
    })
}

/// `paper_rules_catalog`: every rule's static description, in order, and the
/// reader constants the build kit and its tests share.
pub fn catalog() -> Value {
    let rules: Vec<Value> = all_rules().iter().map(|r| meta_json(&r.meta)).collect();
    json!({
        "schema_version": "omega.paper_rules.catalog.v1",
        "rules": rules,
        "constants": {
            "canonical_pandoc_markdown_reader": pandoc::CANONICAL_PANDOC_MARKDOWN_READER,
            "single_backslash_math_extension": pandoc::SINGLE_BACKSLASH_MATH_EXTENSION,
        },
        "authority_effect": "None",
    })
}

fn refusal(code: &str, message: impl Into<String>) -> String {
    format!("{code}: {}", message.into())
}

/// `paper_rules_evaluate`: `{package, rule_ids?, python_syntax?}` -> results.
///
/// `rule_ids` absent means every rule, in catalog order. An unknown id, a bad
/// package or a rule that cannot decide is an error string `CODE: message`.
pub fn evaluate(payload: &Value) -> Result<Value, String> {
    let Some(object) = payload.as_object() else {
        return Err(refusal(
            "PAPER_RULES_REQUEST_INVALID",
            "payload must be an object",
        ));
    };
    if let Some(key) = object
        .keys()
        .find(|k| !matches!(k.as_str(), "package" | "rule_ids" | "python_syntax"))
    {
        return Err(refusal(
            "PAPER_RULES_REQUEST_INVALID",
            format!("unknown field {key}"),
        ));
    }
    let package =
        Package::from_wire(object.get("package")).map_err(|e| refusal(e.code, e.message))?;
    let rules: Vec<&'static Rule> = match object.get("rule_ids") {
        None | Some(Value::Null) => all_rules(),
        Some(Value::Array(ids)) => {
            let mut chosen = Vec::with_capacity(ids.len());
            for id in ids {
                let Some(id) = id.as_str() else {
                    return Err(refusal(
                        "PAPER_RULES_REQUEST_INVALID",
                        "rule_ids must be strings",
                    ));
                };
                match find_rule(id) {
                    Some(rule) => chosen.push(rule),
                    None => return Err(refusal("PAPER_RULE_UNKNOWN", id.to_owned())),
                }
            }
            chosen
        }
        Some(_) => {
            return Err(refusal(
                "PAPER_RULES_REQUEST_INVALID",
                "rule_ids must be an array",
            ))
        }
    };
    let facts = Facts {
        python_syntax: match object.get("python_syntax") {
            None | Some(Value::Null) => Map::new(),
            Some(Value::Object(map)) => map.clone(),
            Some(_) => {
                return Err(refusal(
                    "PAPER_RULES_REQUEST_INVALID",
                    "python_syntax must be an object",
                ))
            }
        },
    };
    let mut results = Vec::with_capacity(rules.len());
    for rule in rules {
        let outcome = (rule.evaluate)(&rule.meta, &package, &facts)
            .map_err(|r| refusal(r.code, r.message))?;
        results.push(result_json(&rule.meta, &outcome));
    }
    Ok(json!({
        "schema_version": "omega.paper_rules.results.v1",
        "package_name": package.name(),
        "results": results,
        "authority_effect": "None",
    }))
}
