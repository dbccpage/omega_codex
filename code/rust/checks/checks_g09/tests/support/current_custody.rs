//! Check the raw bytes declared for a current F2 replay.
use codex_check_common::sha256_hex;
use serde_json::Value;
use std::path::Path;

pub fn check_bytes(root: &Path, entry: &Value) {
    let relative = entry["path"].as_str().expect("replay input path");
    let expected = entry["sha256"].as_str().expect("replay input digest");
    let path = Path::new(relative);
    assert!(!path.is_absolute() && !relative.contains('\\'));
    assert!(path.components().all(|part| matches!(part, std::path::Component::Normal(_))));
    let bytes = std::fs::read(root.join(path)).unwrap_or_else(|error| panic!("{relative}: {error}"));
    assert_eq!(sha256_hex(&bytes), expected, "{relative}");
}
