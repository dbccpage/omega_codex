//! Rewrite the YAML frontmatter of the derivation papers (dag/derivations/**/*.md) so that
//! they name the Rust port of their oracle and Rust test files in place of the removed
//! code/python files (`codex_check_common::papers_port::migrate_paper` says how).
//! Deterministic and idempotent; `--check` writes nothing and exits 1 when a run would change
//! a file. A paper whose oracle has no Rust port keeps its `python_oracle` line (the paper
//! audit then reports the missing oracle) and is listed.

use codex_check_common::papers_port::{md_files, migrate_paper, port_test_files};
use codex_check_common::repo_root;
use std::process::ExitCode;

fn main() -> ExitCode {
    let check_only = std::env::args().nth(1).as_deref() == Some("--check");
    let root = repo_root();
    let port_files = port_test_files(&root);
    let mut papers = Vec::new();
    md_files(&root.join("dag/derivations"), &mut papers);
    papers.sort();
    let (mut changed, mut unmapped) = (0usize, Vec::new());
    for path in &papers {
        let Ok(text) = std::fs::read_to_string(path) else { continue };
        let Some((new_text, no_port)) = migrate_paper(&root, &port_files, &text) else { continue };
        if let Some(py) = no_port {
            unmapped.push(format!("{}: {py}", path.strip_prefix(&root).unwrap().display()));
        }
        if new_text != text {
            changed += 1;
            if !check_only {
                std::fs::write(path, new_text).expect("write paper");
            }
        }
    }
    println!("papers rewritten: {changed}");
    println!("papers whose Python oracle has no Rust port (python_oracle kept): {}", unmapped.len());
    for u in &unmapped {
        println!("  {u}");
    }
    if check_only && changed > 0 {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}
