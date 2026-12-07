mod archive;
mod graph;
mod markdown;
mod reading_log;
mod schema;
#[path = "../taxonomy/mod.rs"]
mod taxonomy;

use serde::Serialize;
use std::{env, error::Error, fs, path::Path, process::ExitCode};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[derive(Serialize)]
struct Verification {
    markdown_files: usize,
    nodes: usize,
    edges: usize,
}

fn verify() -> Result<Verification> {
    if env::args_os().len() != 1 {
        return Err("Usage: verify_atlas".into());
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    let markdown_files = markdown::verify_links(&root)?;
    let graph_path = root.join("dag/derivation_dag.json");
    let graph: schema::Graph = serde_json::from_slice(&fs::read(&graph_path)?)
        .map_err(|error| format!("{}: {error}", graph_path.display()))?;
    let (nodes, edges) = graph::verify_graph(&root, &graph)?;
    Ok(Verification {
        markdown_files,
        nodes,
        edges,
    })
}

fn main() -> ExitCode {
    match verify().and_then(|report| Ok(serde_json::to_string_pretty(&report)?)) {
        Ok(report) => {
            println!("{report}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
