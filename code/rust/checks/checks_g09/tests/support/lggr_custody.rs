//! Read the current editions of the files in the historical LGGR custody manifests.
use codex_check_common::{recorded_path, sha256_hex};
use serde_json::Value;
use std::path::{Path, PathBuf};

const RUST_PINS: &str = include_str!(
    "../../../../../../anomalon/omega_engine_operations/operations/cicd/receipts/derivation_source_layout/lggr_rust_inputs.tsv"
);

pub fn input_path(root: &Path, recorded: &str) -> PathBuf {
    if let Some(file) = recorded
        .strip_prefix("atlas/archive/040_lggr/")
        .or_else(|| recorded.strip_prefix("atlas/archive/050_lggr_local_green_global_red/"))
    {
        return root.join("atlas/papers/005_local_green_global_red_lggr").join(file);
        return root.join("atlas/papers/000_anomalon_cosmos/ANA-005-LGGR").join(file);
    }
    if let Some(file) = recorded.strip_prefix("code/rust/checks/") {
        return root.join("code/rust/checks").join(file);
    }
    if let Some(file) = recorded.strip_prefix("code/rust/src/information/") {
        return root.join("code/rust/math/information_theory/information").join(file);
    }
    recorded_path(root, recorded)
}

/// The manifest still pins its original Rust edition. The separate pair of
/// digests binds the edited tests. The implementations must reproduce their
/// exact historical digests when their quoted Lean paths use the old spelling.
#[allow(dead_code)]
pub fn check_text(root: &Path, entry: &Value) {
    let path = entry["path"].as_str().expect("recorded input path");
    let previous = entry["sha256_lf"].as_str().expect("recorded SHA-256");
    let expected = current_digest(path, previous);
    let source =
        std::fs::read_to_string(input_path(root, path)).unwrap_or_else(|e| panic!("{path}: {e}"));
    let mut text = source.replace("\r\n", "\n");
    if path.starts_with("code/rust/spine/information") && path.ends_with(".rs") {
        let layout = include_str!("../../../../../dag/derivation_layout.tsv");
        for line in layout.lines().skip(1) {
            let fields: Vec<_> = line.split('\t').collect();
            if fields[3] == "lean-source" && text.contains(fields[1]) {
                text = text.replace(&format!("\"{}\"", fields[1]), &format!("\"{}\"", fields[0]));
            }
        }
    }
    assert_eq!(sha256_hex(text.as_bytes()), expected, "{path}");
}

fn current_digest<'a>(path: &str, previous: &'a str) -> &'a str {
    RUST_PINS
        .lines()
        .skip(1)
        .find_map(|line| {
            let mut cells = line.split('\t');
            if cells.next()? == path && cells.next()? == previous {
                cells.next()
            } else {
                None
            }
        })
        .unwrap_or(previous)
}

/// These manifests hash raw bytes, including line endings.
#[allow(dead_code)]
pub fn check_bytes(root: &Path, entry: &Value) {
    let path = entry["path"].as_str().expect("recorded input path");
    let previous = entry["sha256"].as_str().expect("recorded SHA-256");
    let bytes = std::fs::read(input_path(root, path)).unwrap_or_else(|e| panic!("{path}: {e}"));
    assert_eq!(sha256_hex(&bytes), current_digest(path, previous), "{path}");
}
