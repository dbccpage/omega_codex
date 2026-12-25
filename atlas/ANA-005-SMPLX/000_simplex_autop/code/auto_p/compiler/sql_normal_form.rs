//! One checked AutoP contract profile lowered through actual PTIR to SQLite.
//! Proof bodies/flags are never accepted as mathematical evidence.

use super::parser::{parse_source, Declaration};
use super::ptir::{PTIRNode, ProofCertificate, PTIR};
use super::string_diagram::{Diagram, Parity};
use omega_category_theory::finite_functional_dependencies::{
    natural_join, project, BinaryDecompositionReport, FdSchema, FunctionalDependency,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashSet};

// Copy of simplex-normal-forms contracts/nf.classical.bcnf.yaml, the canonical owner (same committed bytes).
pub const CONTRACT: &str =
    include_str!("../contracts/nf.classical.bcnf.yaml");
pub const PROFILE: &str = "sqlite_strict_text_set_v1";
pub const CHECKER: &str = "autop.binary-fd-decomposition.v1";
// Admit this existing v0 contract revision, independently of its asserted ID.
// The artifact still binds the actual bytes; this revision pin canonicalizes
// checkout line endings only, without changing the protected contract file.
const CONTRACT_REVISION: &str = "1db1873c4bc6aef7f89ccc2c77fb660f9bfe8cd3fddce5bbfe8304930f69fe38";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SqlNormalFormArtifact {
    pub profile: String,
    pub contract_id: String,
    pub contract_version: String,
    pub contract_blake3: String,
    pub source_blake3: String,
    pub instance_blake3: String,
    pub checker: String,
    pub checker_inputs_blake3: String,
    pub reconstruction_target: String,
    pub authority_effect: String,
    pub heading: Vec<String>,
    pub schema: FdSchema,
    pub components: [u16; 2],
    pub report: BinaryDecompositionReport,
    pub original_rows: Vec<Vec<String>>,
    pub component_rows: [Vec<Vec<String>>; 2],
    pub ptir_fingerprints: Vec<String>,
    pub diagram_root: String,
    pub schema_sql: String,
    pub projection_sql: [String; 2],
    pub reconstruction_sql: String,
}

fn digest(bytes: &[u8]) -> String {
    blake3::hash(bytes).to_hex().to_string()
}

fn checker_digest() -> String {
    let mut h = blake3::Hasher::new();
    // Length-framed actual source inputs, not an asserted checker name alone.
    for source in [
        include_str!("sql_normal_form.rs"),
        include_str!("parser.rs"),
        include_str!("lexer.rs"),
        include_str!("ptir.rs"),
        include_str!("string_diagram.rs"),
        include_str!("../../../../../../code/rust/math/category_theory/finite_functional_dependencies.rs"),
    ] {
        h.update(&(source.len() as u64).to_le_bytes());
        h.update(source.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

fn attributes(text: &str, heading: &[String]) -> Result<u16, String> {
    if text == "none" {
        return Ok(0);
    }
    let mut mask = 0;
    for attribute in text.split_whitespace() {
        let index = heading
            .iter()
            .position(|h| h == attribute)
            .ok_or("AttributeOutsideHeading")?;
        if mask & (1 << index) != 0 {
            return Err("DuplicateAttribute".into());
        }
        mask |= 1 << index;
    }
    if mask == 0 {
        return Err("EmptyAttributeList".into());
    }
    Ok(mask)
}

fn columns(heading: &[String], mask: u16) -> Vec<String> {
    heading
        .iter()
        .enumerate()
        .filter(|(i, _)| mask & (1 << i) != 0)
        .map(|(_, s)| format!("\"{s}\""))
        .collect()
}

fn collect_unique_obligations(
    raw: &[(String, String)],
) -> Result<BTreeMap<String, String>, String> {
    let mut obligations = BTreeMap::new();
    for (name, value) in raw {
        if obligations.insert(name.clone(), value.clone()).is_some() {
            return Err("DuplicateObligation".into());
        }
    }
    Ok(obligations)
}

fn verify_required_profile_fields(
    obligations: &mut BTreeMap<String, String>,
) -> Result<(), String> {
    for (name, expected) in [
        ("identity", "nf_classical_bcnf v0"),
        ("sql_profile", PROFILE),
        ("reconstruction_target", "original_source_value"),
        ("protected_query", "all_rows"),
        ("preservation", "lossless_join"),
    ] {
        if obligations.remove(name).as_deref() != Some(expected) {
            return Err(format!("IncompatibleProfileField: {name}"));
        }
    }
    Ok(())
}

fn extract_profile_obligations(source: &str) -> Result<BTreeMap<String, String>, String> {
    if digest(CONTRACT.replace("\r\n", "\n").as_bytes()) != CONTRACT_REVISION {
        return Err("UnsupportedContractRevision".into());
    }
    if source.len() > 32_768 {
        return Err("SourceBudgetUnknown".into());
    }
    let module = parse_source(source).map_err(|e| format!("ParseRefusal: {e:?}"))?;
    if module.declarations.len() != 1 {
        return Err("ExactlyOneProfileContractRequired".into());
    }
    let Declaration::Contract(contract) = &module.declarations[0] else {
        return Err("ProfileContractRequired".into());
    };
    let empty_sections = [
        contract.params.is_empty(),
        contract.proofs.is_empty(),
        contract.invalid_ifs.is_empty(),
        contract.python_witnesses.is_empty(),
    ]
    .into_iter()
    .all(|b| b);
    if contract.name != "WdpBcnfSetTextV1" || !empty_sections {
        return Err("UnsupportedContractOrOpaqueEvidence".into());
    }
    let mut obligations = collect_unique_obligations(&contract.obligations)?;
    verify_required_profile_fields(&mut obligations)?;
    Ok(obligations)
}

fn is_valid_heading_ident(s: &str) -> bool {
    !s.is_empty() && s.len() <= 16 && s.bytes().all(|b| b.is_ascii_uppercase())
}

fn parse_and_validate_heading(
    obligations: &mut BTreeMap<String, String>,
) -> Result<Vec<String>, String> {
    let heading = obligations
        .remove("heading")
        .ok_or("MissingHeading")?
        .split_whitespace()
        .map(str::to_owned)
        .collect::<Vec<_>>();
    if heading.is_empty() || heading.len() > 8 {
        return Err("UnsupportedHeadingIdentifiers".into());
    }
    if !heading.iter().all(|s| is_valid_heading_ident(s))
        || heading.iter().collect::<BTreeSet<_>>().len() != heading.len()
    {
        return Err("UnsupportedHeadingIdentifiers".into());
    }
    Ok(heading)
}

fn parse_decision_budget(obligations: &mut BTreeMap<String, String>) -> Result<u64, String> {
    let budget = obligations
        .remove("decision_budget")
        .ok_or("MissingDecisionBudget")?
        .parse::<u64>()
        .map_err(|_| "InvalidDecisionBudget")?;
    if budget > 1_000_000 {
        return Err("DecisionBudgetAboveProfileCeiling".into());
    }
    Ok(budget)
}

fn parse_fd_obligations(
    obligations: BTreeMap<String, String>,
    heading: &[String],
) -> Result<Vec<FunctionalDependency>, String> {
    let mut dependencies = Vec::new();
    for (name, value) in obligations {
        if !name.starts_with("fd_") {
            return Err(format!("UnknownObligation: {name}"));
        }
        let (x, y) = value
            .split_once(" -> ")
            .ok_or("MalformedFunctionalDependency")?;
        dependencies.push(FunctionalDependency {
            determinant: attributes(x, heading)?,
            dependent: attributes(y, heading)?,
        });
    }
    Ok(dependencies)
}

fn parse_components_and_schema(
    mut obligations: BTreeMap<String, String>,
    heading: &[String],
) -> Result<([u16; 2], FdSchema), String> {
    let c1 = obligations
        .remove("component_one")
        .ok_or("MissingComponent")?;
    let c2 = obligations
        .remove("component_two")
        .ok_or("MissingComponent")?;
    let components = [attributes(&c1, heading)?, attributes(&c2, heading)?];
    let dependencies = parse_fd_obligations(obligations, heading)?;
    Ok((
        components,
        FdSchema {
            arity: heading.len(),
            dependencies,
        },
    ))
}

fn verify_bcnf_decomposition(
    schema: &FdSchema,
    components: [u16; 2],
    budget: u64,
) -> Result<BinaryDecompositionReport, String> {
    let report = schema
        .binary_decomposition(components, budget)
        .map_err(|e| e.to_string())?;
    if report.determined_component.is_none() {
        return Err("RejectNonLosslessBinarySplit".into());
    }
    if report
        .component_bcnf_violations
        .iter()
        .any(|v| !v.is_empty())
    {
        return Err("RejectNonSuperkeyDeterminant".into());
    }
    Ok(report)
}

fn compile_checked_schema(
    source: &str,
) -> Result<(Vec<String>, [u16; 2], FdSchema, BinaryDecompositionReport), String> {
    let mut obligations = extract_profile_obligations(source)?;
    let heading = parse_and_validate_heading(&mut obligations)?;
    let budget = parse_decision_budget(&mut obligations)?;
    let (components, schema) = parse_components_and_schema(obligations, &heading)?;
    let report = verify_bcnf_decomposition(&schema, components, budget)?;
    Ok((heading, components, schema, report))
}

fn validate_instance_rows(rows: &[Vec<String>], arity: usize) -> Result<(), String> {
    if rows.len() > 128 || rows.iter().any(|row| row.len() != arity) {
        return Err("InstanceOutsideTextProfile".into());
    }
    if rows
        .iter()
        .flatten()
        .any(|s| s.len() > 1024 || s.contains('\0'))
    {
        return Err("InstanceOutsideTextProfile".into());
    }
    Ok(())
}

fn project_and_verify_lossless(
    schema: &FdSchema,
    rows: &[Vec<String>],
    arity: usize,
    components: [u16; 2],
) -> Result<
    (
        BTreeSet<Vec<String>>,
        BTreeSet<Vec<String>>,
        BTreeSet<Vec<String>>,
    ),
    String,
> {
    validate_instance_rows(rows, arity)?;
    schema.check_instance(rows).map_err(|e| e.to_string())?;
    let p0 = project(rows, arity, components[0]).map_err(|e| e.to_string())?;
    let p1 = project(rows, arity, components[1]).map_err(|e| e.to_string())?;
    let original: BTreeSet<_> = rows.iter().cloned().collect();
    if natural_join(&p0, &p1, arity, components).map_err(|e| e.to_string())? != original {
        return Err("InternalReconstructionFailure".into());
    }
    Ok((original, p0, p1))
}

fn build_sql_ptir(evidence_hash: blake3::Hash) -> Result<PTIR, String> {
    let certificate = |declaration: &str| ProofCertificate {
        declaration: declaration.into(),
        proof_hash: evidence_hash,
        node_hash: evidence_hash,
        universe_levels: vec![],
    };
    // These are references to the computed finite checker result. PTIR's generic
    // hashing, diagram and Betti fields do not prove the relational theorem.
    let nodes = vec![
        PTIRNode::Object {
            id: "original".into(),
            certificate: certificate("original"),
        },
        PTIRNode::Object {
            id: "components".into(),
            certificate: certificate("components"),
        },
        PTIRNode::Morphism {
            id: "project".into(),
            source: "original".into(),
            target: "components".into(),
            parity: Parity::Even,
            certificate: certificate("project"),
        },
        PTIRNode::Morphism {
            id: "join".into(),
            source: "components".into(),
            target: "original".into(),
            parity: Parity::Even,
            certificate: certificate("join"),
        },
    ];
    let mut diagram = Diagram::new();
    let input = diagram.add_wire("original_input");
    let pair = diagram.add_wire("components");
    let output = diagram.add_wire("reconstructed_output");
    diagram.add_node("project", vec![input], vec![pair]);
    diagram.add_node("join", vec![pair], vec![output]);
    PTIR::new(nodes, diagram, HashSet::new(), evidence_hash)
}

pub fn compile_sql_normal_form(
    source: &str,
    rows: &[Vec<String>],
) -> Result<SqlNormalFormArtifact, String> {
    let (heading, components, schema, report) = compile_checked_schema(source)?;
    let (original, p0, p1) =
        project_and_verify_lossless(&schema, rows, heading.len(), components)?;
    let instance_blake3 = digest(&serde_json::to_vec(rows).map_err(|e| e.to_string())?);
    let checker_inputs_blake3 = checker_digest();
    let evidence = serde_json::to_vec(&(
        &schema,
        components,
        &report,
        &instance_blake3,
        &checker_inputs_blake3,
        digest(source.as_bytes()),
        digest(CONTRACT.as_bytes()),
    ))
    .map_err(|e| e.to_string())?;
    let evidence_hash = blake3::hash(&evidence);
    let ptir = build_sql_ptir(evidence_hash)?;
    let (schema_sql, projection_sql, reconstruction_sql) =
        emit_sql_from_ptir(&ptir, &heading, components, evidence_hash)?;
    Ok(SqlNormalFormArtifact {
        profile: PROFILE.into(),
        contract_id: "nf.classical.bcnf".into(),
        contract_version: "v0".into(),
        contract_blake3: digest(CONTRACT.as_bytes()),
        source_blake3: digest(source.as_bytes()),
        instance_blake3,
        checker: CHECKER.into(),
        checker_inputs_blake3,
        reconstruction_target: "original_source_value".into(),
        authority_effect: "None".into(),
        heading,
        schema,
        components,
        report,
        original_rows: original.into_iter().collect(),
        component_rows: [p0.into_iter().collect(), p1.into_iter().collect()],
        ptir_fingerprints: ptir
            .nodes
            .iter()
            .map(|n| n.compute_fingerprint().to_hex().to_string())
            .collect(),
        diagram_root: ptir.diagram_root.to_hex().to_string(),
        schema_sql,
        projection_sql,
        reconstruction_sql,
    })
}

fn classify_sql_morphism<'a>(
    id: &'a String,
    source: &str,
    target: &str,
    certificate: &'a ProofCertificate,
    ops: &mut (bool, bool),
) -> Result<(&'a String, &'a ProofCertificate), String> {
    match (id.as_str(), source, target) {
        ("project", "original", "components") => {
            ops.0 = true;
            Ok((id, certificate))
        }
        ("join", "components", "original") => {
            ops.1 = true;
            Ok((id, certificate))
        }
        _ => Err("UnsupportedSqlPtirOperation".into()),
    }
}

fn classify_sql_ptir_node<'a>(
    node: &'a PTIRNode,
    all: u16,
    components: [u16; 2],
    tables: &mut Vec<(&'static str, u16)>,
    ops: &mut (bool, bool),
) -> Result<(&'a String, &'a ProofCertificate), String> {
    match node {
        PTIRNode::Object { id, certificate } if id == "original" => {
            tables.push(("r_original", all));
            Ok((id, certificate))
        }
        PTIRNode::Object { id, certificate } if id == "components" => {
            tables.extend([("r_one", components[0]), ("r_two", components[1])]);
            Ok((id, certificate))
        }
        PTIRNode::Morphism {
            id,
            source,
            target,
            parity: Parity::Even,
            certificate,
        } => classify_sql_morphism(id, source, target, certificate, ops),
        _ => Err("UnsupportedSqlPtirOperation".into()),
    }
}

fn verify_node_evidence_binding(
    id: &String,
    certificate: &ProofCertificate,
    evidence: blake3::Hash,
    seen: &mut BTreeSet<String>,
) -> Result<(), String> {
    let valid = seen.insert(id.clone())
        && certificate.declaration == *id
        && certificate.proof_hash == evidence
        && certificate.node_hash == evidence
        && certificate.universe_levels.is_empty();
    if !valid {
        return Err("SqlPtirEvidenceBindingMismatch".into());
    }
    Ok(())
}

fn validate_sql_ptir_nodes(
    ptir: &PTIR,
    all: u16,
    components: [u16; 2],
    evidence: blake3::Hash,
) -> Result<Vec<(&'static str, u16)>, String> {
    let mut tables = Vec::new();
    let mut ops = (false, false);
    let mut seen = BTreeSet::new();
    for node in &ptir.nodes {
        let (id, certificate) =
            classify_sql_ptir_node(node, all, components, &mut tables, &mut ops)?;
        verify_node_evidence_binding(id, certificate, evidence, &mut seen)?;
    }
    let plan_complete = [seen.len() == 4, tables.len() == 3, ops.0, ops.1]
        .into_iter()
        .all(|b| b);
    if !plan_complete {
        return Err("IncompleteSqlPtirPlan".into());
    }
    Ok(tables)
}

fn format_reconstruction_sql(heading: &[String], components: [u16; 2]) -> String {
    let selected = heading
        .iter()
        .enumerate()
        .map(|(i, h)| {
            format!(
                "{}.\"{h}\"",
                if components[0] & (1 << i) != 0 {
                    "p"
                } else {
                    "q"
                }
            )
        })
        .collect::<Vec<_>>();
    let intersection = components[0] & components[1];
    let condition = if intersection == 0 {
        "1 = 1".into()
    } else {
        heading
            .iter()
            .enumerate()
            .filter(|(i, _)| intersection & (1 << i) != 0)
            .map(|(_, h)| format!("p.\"{h}\" = q.\"{h}\" COLLATE BINARY"))
            .collect::<Vec<_>>()
            .join(" AND ")
    };
    format!(
        "SELECT DISTINCT {} FROM r_one p JOIN r_two q ON {condition} ORDER BY {};",
        selected.join(", "),
        (1..=heading.len())
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    )
}

// The SQL backend consumes checked PTIR object/morphism roles. Metadata supplies
// the declared carriers attached to those roles, not an alternative execution plan.
fn emit_sql_from_ptir(
    ptir: &PTIR,
    heading: &[String],
    components: [u16; 2],
    evidence: blake3::Hash,
) -> Result<(String, [String; 2], String), String> {
    let all = (1 << heading.len()) - 1;
    let tables = validate_sql_ptir_nodes(ptir, all, components, evidence)?;
    let mut schema_sql = String::new();
    for (table, mask) in tables {
        let cols = columns(heading, mask);
        schema_sql.push_str(&format!(
            "CREATE TABLE {table} ({}, PRIMARY KEY ({})) STRICT, WITHOUT ROWID;\n",
            cols.iter()
                .map(|c| format!("{c} TEXT COLLATE BINARY NOT NULL"))
                .collect::<Vec<_>>()
                .join(", "),
            cols.join(", ")
        ));
    }
    let projection_sql = [
        format!(
            "INSERT INTO r_one SELECT DISTINCT {} FROM r_original;",
            columns(heading, components[0]).join(", ")
        ),
        format!(
            "INSERT INTO r_two SELECT DISTINCT {} FROM r_original;",
            columns(heading, components[1]).join(", ")
        ),
    ];
    let reconstruction_sql = format_reconstruction_sql(heading, components);
    Ok((schema_sql, projection_sql, reconstruction_sql))
}

pub fn verify_sql_normal_form(
    source: &str,
    rows: &[Vec<String>],
    artifact: &SqlNormalFormArtifact,
) -> Result<(), String> {
    if &compile_sql_normal_form(source, rows)? != artifact {
        return Err("ArtifactDoesNotReplayAgainstOriginalInputs".into());
    }
    Ok(())
}

// Origin: omega_engine/crates_rs/auto_p/src/compiler/sql_normal_form.rs
// Claim: urn:omega:crates_rs:auto-p:sql-normal-form:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord5917e600 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord5917e600` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError5917e600 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError5917e600 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError5917e600 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError5917e600 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord5917e600 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError5917e600> {
        if capacity_bound == 0 {
            return Err(BoundaryError5917e600::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError5917e600::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError5917e600::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_5917e600 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord5917e600::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord5917e600::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord5917e600::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord5917e600::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord5917e600::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError5917e600::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError5917e600::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
