//! Each checker reproduces its committed receipt byte for byte.

use std::path::PathBuf;
use tfqm_gleason_checks::receipt::{find_repo_root, Receipt};

fn root() -> PathBuf {
    find_repo_root(&PathBuf::from(env!("CARGO_MANIFEST_DIR"))).expect("crate sits inside the repository")
}

fn assert_matches(r: Receipt) {
    let root = root();
    if let Err(e) = r.check_against(&root, &r.default_path(&root)) {
        panic!("{e}");
    }
}

#[test]
fn finite_receipt_matches() {
    assert_matches(Receipt::Finite);
}

#[test]
fn shadow_receipt_matches() {
    assert_matches(Receipt::Shadow);
}

#[test]
fn development_receipt_matches() {
    assert_matches(Receipt::Development);
}

#[test]
fn spine_receipt_matches() {
    assert_matches(Receipt::Spine);
}

#[test]
fn a_changed_receipt_is_caught() {
    let root = root();
    let dir = std::env::temp_dir().join(format!("gleason_checks_drift_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("spine.json");
    let text = Receipt::Spine.render(&root).unwrap().replacen("\"verified\": true", "\"verified\": false", 1);
    std::fs::write(&path, text).unwrap();
    let err = Receipt::Spine.check_against(&root, &path).unwrap_err();
    assert!(err.0.contains("drifted"), "{err}");
    std::fs::remove_dir_all(&dir).unwrap();
}
