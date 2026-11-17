//! Replays `tests/test_research_forum.py`: the crate carries no `docs/` tree.

use std::path::{Path, PathBuf};

fn files_under(dir: &Path) -> Vec<PathBuf> {
    let Ok(entries) = std::fs::read_dir(dir) else { return Vec::new() };
    let mut out = Vec::new();
    for e in entries {
        let p = e.expect("readable directory entry").path();
        if p.is_dir() {
            out.extend(files_under(&p));
        } else if p.is_file() {
            out.push(p);
        }
    }
    out
}

#[test]
fn docs_tree_is_absent() {
    let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    assert!(crate_dir.join("Cargo.toml").is_file());
    assert_eq!(files_under(&crate_dir.join("docs")), Vec::<PathBuf>::new());
    // The walker does find files, so an empty result above is meaningful.
    assert!(!files_under(&crate_dir.join("src").join("domain")).is_empty());
}
