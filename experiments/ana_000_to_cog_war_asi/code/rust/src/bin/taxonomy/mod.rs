use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    error::Error,
    path::Path,
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

/// One parsed claim, borrowed from whichever DAG representation the caller holds.
pub struct RecordedNode<'a> {
    pub id: &'a str,
    /// Absent when the claim JSON has no statement. An empty statement is present.
    pub statement: Option<&'a str>,
    pub status_detail: &'a str,
    pub source_group: Option<&'a str>,
    pub paths: Vec<&'a str>,
}

pub struct RecordedGroup<'a> {
    pub previous_id: &'a str,
    pub source_statement: &'a str,
}

pub struct RecordedEdge<'a> {
    pub from: &'a str,
    pub to: &'a str,
}

#[derive(Clone, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Catalogue {
    pub schema_version: String,
    pub generated_from: String,
    pub policy: String,
    pub counts: BTreeMap<String, usize>,
    pub unit_counts: BTreeMap<String, usize>,
    pub groups: Vec<Group>,
}

#[derive(Clone, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Group {
    pub source_group: String,
    pub unit_kind: String,
    pub members: usize,
    pub member_ids: Vec<String>,
    pub classification: String,
    pub signals: Vec<String>,
    pub source_types: Vec<String>,
    pub graph_links: usize,
}

struct ClassRule {
    name: &'static str,
    signal: &'static str,
    terms: &'static [&'static str],
    /// A Lean source is theorem-shaped even when the prose names no result.
    lean_source: bool,
}

const CLASSES: &[ClassRule] = &[
    ClassRule {
        name: "archive_administration",
        signal: "administrative_or_release_language",
        lean_source: false,
        terms: &[
            "version",
            "release",
            "license",
            "licence",
            "copyright",
            "doi",
            "archive",
            "zip",
            "build",
            "install",
            "dependency",
            "dependencies",
            "render",
            "repository",
            "path",
            "checksum",
            "sha256",
            "manifest",
        ],
    },
    ClassRule {
        name: "literature_scope",
        signal: "external_or_comparative_source",
        lean_source: false,
        terms: &[
            "references",
            "bibliography",
            "literature",
            " cited",
            "citation",
            "arxiv.org",
            "doi.org",
            "proceedings",
            "scope: interpretive",
            "external result",
        ],
    },
    ClassRule {
        name: "executable_evidence",
        signal: "executable_or_empirical_evidence",
        lean_source: false,
        terms: &[
            "test",
            "tests",
            "checker",
            "check ",
            "replay",
            "fixture",
            "benchmark",
            "experiment",
            "regression",
            "mutation",
            "witness:",
            "break:",
            "run ",
        ],
    },
    ClassRule {
        name: "derivation_candidate",
        signal: "theorem_like_or_compressed_result",
        lean_source: true,
        terms: &[
            "theorem",
            "lemma",
            "proposition",
            "corollary",
            "proof",
            "no-go",
            "invariant",
            "equivalence",
            "iff",
            " if and only if",
            "lower bound",
            "upper bound",
            "minimax",
            "\u{2200}",
            "\u{2203}",
            "\u{21d2}",
            "\u{21d4}",
            "\\forall",
            "\\exists",
            "\\frac",
        ],
    },
    ClassRule {
        name: "model_contract",
        signal: "definition_or_scope_condition",
        lean_source: false,
        terms: &[
            "definition",
            "assumption",
            "assume",
            "admissible",
            "model",
            "domain",
            "input",
            "output",
            "protocol",
            "interface",
            "condition",
            "premise",
            "scope:",
            "requires",
        ],
    },
];

fn contains_any(text: &str, terms: &[&str]) -> bool {
    terms.iter().any(|term| text.contains(term))
}

fn classify(statement: &str, source_types: &[String]) -> (&'static str, &'static str) {
    for rule in CLASSES {
        let lean = rule.lean_source && source_types.iter().any(|kind| kind == "lean");
        if lean || contains_any(statement, rule.terms) {
            return (rule.name, rule.signal);
        }
    }
    ("expository_context", "no_compressed_result_signal")
}

fn source_types(members: &[&RecordedNode<'_>]) -> Vec<String> {
    let mut result = BTreeSet::new();
    for node in members {
        for path in &node.paths {
            let extension = Path::new(path)
                .extension()
                .and_then(|extension| extension.to_str())
                .unwrap_or("no_extension")
                .to_ascii_lowercase();
            result.insert(extension);
        }
    }
    result.into_iter().collect()
}

pub fn build(
    nodes: &[RecordedNode<'_>],
    groups: &[RecordedGroup<'_>],
    edges: &[RecordedEdge<'_>],
) -> Result<Catalogue> {
    // Last duplicate id wins, matching a map built in file order.
    let mut nodes_by_id = BTreeMap::<&str, &RecordedNode>::new();
    for node in nodes {
        nodes_by_id.insert(node.id, node);
    }
    let mut original_statements = BTreeMap::<&str, &str>::new();
    for group in groups {
        original_statements.insert(group.previous_id, group.source_statement);
    }
    let mut links = BTreeMap::<&str, usize>::new();
    for edge in edges {
        // Each endpoint counts. An edge whose ends both sit in the unit counts twice.
        *links.entry(edge.from).or_default() += 1;
        *links.entry(edge.to).or_default() += 1;
    }

    let mut current_units = BTreeMap::<String, (bool, Vec<&RecordedNode>)>::new();
    for node in nodes_by_id.values().copied() {
        if node.status_detail != "SOURCE_CLAIM_OWED_REVIEW" {
            continue;
        }
        let group_id = node.source_group;
        let key = group_id.unwrap_or(node.id);
        let entry = current_units
            .entry(key.to_owned())
            .or_insert_with(|| (group_id.is_some(), Vec::new()));
        if entry.0 != group_id.is_some() {
            return Err(format!("mixed source grouping for {key}").into());
        }
        entry.1.push(node);
    }

    let mut counts = BTreeMap::new();
    let mut unit_counts = BTreeMap::new();
    let mut catalogue_groups = Vec::new();
    for (source_group, (is_source_group, members)) in current_units {
        let unit_kind = if is_source_group {
            "source_group"
        } else {
            "standalone"
        };
        let statement = if is_source_group {
            original_statements.get(source_group.as_str()).copied()
        } else {
            members.first().and_then(|node| node.statement)
        }
        .ok_or_else(|| format!("Source unit {source_group} has no statement"))?
        .to_ascii_lowercase();
        let source_types = source_types(&members);
        let (classification, signal) = classify(&statement, &source_types);
        *counts.entry(classification.to_owned()).or_default() += 1;
        *unit_counts.entry(unit_kind.to_owned()).or_default() += 1;
        catalogue_groups.push(Group {
            source_group,
            unit_kind: unit_kind.to_owned(),
            members: members.len(),
            member_ids: members.iter().map(|node| node.id.to_owned()).collect(),
            classification: classification.to_owned(),
            signals: vec![signal.to_owned()],
            source_types,
            graph_links: members
                .iter()
                .map(|node| links.get(node.id).copied().unwrap_or_default())
                .sum(),
        });
    }
    catalogue_groups.sort_by(|left, right| left.source_group.cmp(&right.source_group));
    Ok(Catalogue {
        schema_version: "1.1.0".to_owned(),
        generated_from: "dag/derivation_dag.json current SOURCE_CLAIM_OWED_REVIEW nodes, grouped before clause segmentation".to_owned(),
        policy: "shape-only triage. A classification is not a proof, endorsement, or consumer adoption decision.".to_owned(),
        counts,
        unit_counts,
        groups: catalogue_groups,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn owed<'a>(
        id: &'a str,
        statement: Option<&'a str>,
        source_group: Option<&'a str>,
        paths: &'a [&'a str],
    ) -> RecordedNode<'a> {
        RecordedNode {
            id,
            statement,
            status_detail: "SOURCE_CLAIM_OWED_REVIEW",
            source_group,
            paths: paths.to_vec(),
        }
    }

    #[test]
    fn groups_members_by_source_unit_and_classifies_the_original_statement() {
        let nodes = [
            owed("a", None, Some("group"), &[]),
            owed("b", None, Some("group"), &[]),
            owed("c", Some("Scope condition"), None, &[]),
        ];
        let groups = [RecordedGroup {
            previous_id: "group",
            source_statement: "Theorem",
        }];
        let expected = build(&nodes, &groups, &[]).unwrap();
        assert_eq!(
            expected.groups[1].member_ids,
            ["a".to_owned(), "b".to_owned()]
        );
        assert_eq!(expected.groups[1].classification, "derivation_candidate");
        assert_eq!(expected.groups[0].classification, "model_contract");
    }

    #[test]
    fn classification_priority_checks_administration_before_results() {
        let nodes = [
            owed("admin", Some("Theorem path"), None, &[]),
            owed(
                "later",
                Some("See the bibliography for this theorem"),
                None,
                &[],
            ),
            owed("lean", Some("A note"), None, &["Proof.lean"]),
        ];
        let labels: Vec<_> = build(&nodes, &[], &[])
            .unwrap()
            .groups
            .into_iter()
            .map(|group| (group.source_group, group.classification))
            .collect();
        assert_eq!(
            labels,
            [
                ("admin".to_owned(), "archive_administration".to_owned()),
                ("later".to_owned(), "literature_scope".to_owned()),
                ("lean".to_owned(), "derivation_candidate".to_owned()),
            ]
        );
    }
}
