//! Replaces `scripts/generate_tripartite_correspondence_audit.py`: writes
//! `dag/tripartite_correspondence_audit.json` and `.md`.
//!
//! The four steps of the audit that belong to other checks of the repository (the DAG
//! validator, the gated-execution reader, the evidence-class schema and the execution of
//! computational checks) are reached through `checks_g04::audit_deps::RepoAuditDeps`, which
//! calls their Rust ports. The validator runs first; nothing is written if it refuses.

use checks_g04::audit_deps::RepoAuditDeps;
use checks_g04::tripartite::generate;

fn main() {
    let root = codex_check_common::repo_root();
    match generate(&root, &RepoAuditDeps) {
        Ok((json_path, md_path)) => {
            println!("Wrote machine-readable audit: {}", json_path.display());
            println!("Wrote human-readable audit: {}", md_path.display());
            println!("Audit generation successful. All claim hygiene checks passed.");
        }
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }
}
