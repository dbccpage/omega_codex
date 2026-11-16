//! Paths after the import into Omega Codex.
//!
//! The DAG, manifests and receipts keep their original LGGR repository-relative paths
//! (their bytes are preserved). `map` translates such a path to its location in the
//! Omega Codex checkout, and `unmap` reverses it.

use std::path::{Path, PathBuf};

/// (original LGGR prefix, Omega Codex prefix); the first match wins.
const MAP: [(&str, &str); 12] = [
    ("dag/derivation_dag.json", "dag/derivations/lggr/derivation_dag.json"),
    ("dag/derivations", "dag/derivations/lggr"),
    ("atlas/archive", "atlas/archive/lggr"),
    ("atlas/retired_code", "atlas/archive/lggr_retired_code"),
    ("atlas", "atlas/lggr"),
    ("lean4", "lean4/LGGR"),
    ("code/rust", "code/rust/lggr"),
    ("MANIFEST.sha256", "atlas/lggr/MANIFEST.sha256"),
    ("provenance.json", "atlas/lggr/provenance.json"),
    ("README.md", "atlas/lggr/LGGR_README.md"),
    ("LICENSE", "atlas/lggr/LICENSE"),
    (".github", "atlas/lggr/.github"),
];

fn swap(p: &str, from: &str, to: &str) -> Option<String> {
    if p == from {
        Some(to.to_string())
    } else {
        p.strip_prefix(from)
            .filter(|r| r.starts_with('/'))
            .map(|r| format!("{to}{r}"))
    }
}

/// Original LGGR path -> Omega Codex path.
pub fn map(p: &str) -> String {
    MAP.iter().find_map(|(a, b)| swap(p, a, b)).unwrap_or_else(|| p.to_string())
}

/// Omega Codex path -> original LGGR path (longest Omega prefix first).
pub fn unmap(p: &str) -> String {
    let mut m: Vec<_> = MAP.iter().collect();
    m.sort_by_key(|(_, b)| std::cmp::Reverse(b.len()));
    m.iter().find_map(|(a, b)| swap(p, b, a)).unwrap_or_else(|| p.to_string())
}

/// The Omega Codex checkout root.
pub fn omega_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

/// Stand-in for the former LGGR repository root: `join` takes an original LGGR path.
#[derive(Clone, Copy, Debug, Default)]
pub struct Root;

impl Root {
    pub fn join<P: AsRef<Path>>(&self, p: P) -> PathBuf {
        let s = p.as_ref().to_string_lossy().replace('\\', "/");
        omega_root().join(map(&s))
    }
    /// Original LGGR path of a file found under the checkout.
    pub fn relative(&self, abs: &Path) -> String {
        let r = abs.strip_prefix(omega_root()).unwrap().to_string_lossy().replace('\\', "/");
        unmap(&r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn map_round_trips() {
        for p in ["dag/derivation_dag.json", "dag/derivations/01_descent/x.json", "atlas/archive/papers/a.md",
                  "atlas/retired_code/README.md", "atlas/atlas.md", "lean4/LggrVII.lean", "code/rust/src/lib.rs",
                  "README.md", "MANIFEST.sha256"] {
            assert_eq!(unmap(&map(p)), p, "{p}");
        }
        assert_eq!(map("atlas/archive"), "atlas/archive/lggr");
        assert_eq!(map("dag/derivations_other"), "dag/derivations_other");
    }
}
