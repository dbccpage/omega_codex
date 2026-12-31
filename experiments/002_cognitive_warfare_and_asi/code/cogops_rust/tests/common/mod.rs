//! Where the ported Lean modules live now.

use std::fs;
use std::path::{Path, PathBuf};

/// The current file of `lean4/CognitiveWarfare/Source/<name>`, read from the
/// repository's placement table, or `None` when the module was never ported.
pub fn ported_lean(root: &Path, name: &str) -> Option<PathBuf> {
    let source = format!("lean4/CognitiveWarfare/Source/{name}");
    let table = fs::read_to_string(root.join("dag/lean4_fm_placement.tsv")).unwrap();
    let mut rows = table.lines().filter_map(|line| {
        let mut fields = line.split('\t');
        (fields.next() == Some(source.as_str())).then(|| fields.next().unwrap().to_owned())
    });
    let found = rows.next();
    assert!(rows.next().is_none(), "repeated placement row: {source}");
    found.map(|path| root.join(path))
}
