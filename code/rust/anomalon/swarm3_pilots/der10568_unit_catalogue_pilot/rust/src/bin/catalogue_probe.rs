#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use der10568_unit_catalogue_pilot::{
    audit_catalogue_json, audit_cw_dag_ids, check_naive_assumptions, CATALOGUE_EXPECTED_SHA256,
};

fn repo_root() -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    dir.pop();
    dir.pop();
    dir.pop();
    dir
}

fn main() -> ExitCode {
    let mode = env::args().nth(1).unwrap_or_else(|| "round2-verified".to_string());
    let root = repo_root();
    let cat_path = root.join("dag/derivations/cw_migration/source/derivation_unit_catalogue.json");
    let raw = match fs::read(&cat_path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("IO_ERROR: {e}");
            return ExitCode::from(2);
        }
    };

    let census = match audit_catalogue_json(&raw, Some(CATALOGUE_EXPECTED_SHA256)) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("AUDIT_ERROR: {e}");
            return ExitCode::from(2);
        }
    };

    match mode.as_str() {
        "round1-naive" => {
            let defects = check_naive_assumptions(&census);
            if defects.is_empty() {
                println!("NO_DEFECTS");
                ExitCode::SUCCESS
            } else {
                let summary: Vec<String> = defects
                    .iter()
                    .map(|d| format!("{}=({})", d.assumption_id, d.actual))
                    .collect();
                eprintln!(
                    "COUNTEREXAMPLE_REPRODUCED: sha256={} groups={} members={} defects={}",
                    &census.sha256[..12],
                    census.total_groups,
                    census.total_members,
                    summary.join("; ")
                );
                ExitCode::from(1)
            }
        }
        "round2-verified" => {
            let dag_path = root.join("dag/derivation_dag.json");
            let dag_text = fs::read_to_string(&dag_path).expect("read derivation_dag.json");
            let cw_ids = audit_cw_dag_ids(&dag_text).expect("audit CW node ids");
            assert!(cw_ids.contains(&"DER-10568".to_string()));
            println!(
                "VERIFIED_CATALOGUE_SLICE: sha256={} groups={} members={} unique_ids={} \
                 single_sg={} nonzero_links={} cw_nodes={}",
                &census.sha256[..16],
                census.total_groups,
                census.total_members,
                census.unique_member_ids,
                census.single_member_source_groups_same_id
                    + census.single_member_source_groups_clause_id,
                census.nonzero_graph_links,
                cw_ids.len()
            );
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("UNKNOWN_MODE: {other}");
            ExitCode::from(2)
        }
    }
}
