//! Replaces `scripts/generate_tripartite_correspondence_audit.py`: writes
//! `dag/tripartite_correspondence_audit.json` and `.md`.
//!
//! NOT WIRED YET. Four steps of the audit belong to other checks of the repository (the DAG
//! validator, the gated-execution reader, the evidence-class schema and the execution of
//! computational checks). `checks_g04::tripartite::AuditDeps` names them; `Unwired` below
//! must be replaced by an implementation backed by their Rust ports. Until then this binary
//! refuses with exit status 2 and writes nothing, so that no audit is produced without the
//! validator having run.

use checks_g04::pyjson::J;
use checks_g04::tripartite::{generate, AuditDeps};
use std::collections::BTreeMap;
use std::path::Path;

struct Unwired;

const NEEDS: &str = "generate_tripartite_correspondence_audit is not wired: it needs the Rust ports of validate_derivation_dag.validate_dag_data, gated_execution.node_gated_execution, dag_evidence_class.validated_evidence_class and dag_evidence_class.execute_computational_checks (implement checks_g04::tripartite::AuditDeps in this binary)";

impl AuditDeps for Unwired {
    fn validate_dag(&self, _: &J, _: &Path) -> Result<(), String> {
        Err(NEEDS.into())
    }
    fn node_gated_execution(&self, _: &J, _: &[J], _: &Path) -> Result<(String, Vec<J>), String> {
        Err(NEEDS.into())
    }
    fn validated_evidence_class(&self, _: &J, _: &Path) -> Result<Option<String>, String> {
        Err(NEEDS.into())
    }
    fn execute_computational_checks(&self, _: &J, _: &Path, _: &mut BTreeMap<String, J>) -> Result<Vec<J>, String> {
        Err(NEEDS.into())
    }
}

fn main() {
    let root = codex_check_common::repo_root();
    match generate(&root, &Unwired) {
        Ok((json_path, md_path)) => {
            println!("Wrote machine-readable audit: {}", json_path.display());
            println!("Wrote human-readable audit: {}", md_path.display());
            println!("Audit generation successful. All claim hygiene checks passed.");
        }
        Err(e) if e == NEEDS => {
            eprintln!("{e}");
            std::process::exit(2);
        }
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }
}
