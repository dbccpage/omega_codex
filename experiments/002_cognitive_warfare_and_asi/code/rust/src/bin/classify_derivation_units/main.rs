#[path = "../taxonomy/mod.rs"]
mod taxonomy;

use serde::Deserialize;
use std::{
    env,
    error::Error,
    fs,
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

/// DAG fields the classifier reads. The file carries many other fields.
#[derive(Deserialize)]
struct SourceGraph {
    nodes: Vec<DagNode>,
    source_groups: Vec<DagGroup>,
    #[serde(default)]
    edges: Vec<DagEdge>,
}

#[derive(Deserialize)]
struct DagNode {
    id: String,
    #[serde(default)]
    statement: Option<String>,
    #[serde(default)]
    status_detail: String,
    #[serde(default)]
    source_group: Option<String>,
    #[serde(default)]
    sources: Vec<DagSource>,
}

#[derive(Deserialize)]
struct DagSource {
    #[serde(default)]
    path: Option<String>,
}

#[derive(Deserialize)]
struct DagGroup {
    previous_id: String,
    #[serde(default)]
    source_statement: Option<String>,
}

#[derive(Deserialize)]
struct DagEdge {
    #[serde(default)]
    from: Option<String>,
    #[serde(default)]
    to: Option<String>,
}

fn catalogue(graph: &SourceGraph) -> Result<taxonomy::Catalogue> {
    let path_refs: Vec<Vec<&str>> = graph
        .nodes
        .iter()
        .map(|node| {
            node.sources
                .iter()
                .filter_map(|source| source.path.as_deref())
                .collect()
        })
        .collect();
    let nodes: Vec<taxonomy::RecordedNode> = graph
        .nodes
        .iter()
        .zip(&path_refs)
        .map(|(node, paths)| taxonomy::RecordedNode {
            id: &node.id,
            statement: node.statement.as_deref(),
            status_detail: &node.status_detail,
            source_group: node.source_group.as_deref(),
            paths: paths.clone(),
        })
        .collect();
    let groups: Vec<taxonomy::RecordedGroup> = graph
        .source_groups
        .iter()
        .filter_map(|group| {
            Some(taxonomy::RecordedGroup {
                previous_id: &group.previous_id,
                source_statement: group.source_statement.as_deref()?,
            })
        })
        .collect();
    let edges: Vec<taxonomy::RecordedEdge> = graph
        .edges
        .iter()
        .filter_map(|edge| {
            Some(taxonomy::RecordedEdge {
                from: edge.from.as_deref()?,
                to: edge.to.as_deref()?,
            })
        })
        .collect();
    taxonomy::build(&nodes, &groups, &edges)
}

fn main() -> Result<()> {
    let arguments: Vec<_> = env::args_os().collect();
    let (graph_path, output_path): (PathBuf, PathBuf) = match arguments.as_slice() {
        [_] => {
            let root = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../..")
                .canonicalize()?;
            (
                root.join("dag/derivation_dag.json"),
                root.join("dag/derivation_unit_catalogue.json"),
            )
        }
        [_, graph, output] => (PathBuf::from(graph), PathBuf::from(output)),
        _ => {
            return Err("Usage: classify_derivation_units [DERIVATION_DAG_JSON OUTPUT_JSON]".into())
        }
    };
    let graph: SourceGraph = serde_json::from_slice(&fs::read(&graph_path)?)?;
    let catalogue = catalogue(&graph)?;
    fs::write(
        output_path,
        format!("{}\n", serde_json::to_string_pretty(&catalogue)?),
    )?;
    Ok(())
}
