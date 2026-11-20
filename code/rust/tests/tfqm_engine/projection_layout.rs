use engine_contracts::registry::projections::{verify_projected_corpus, MANIFEST};
use serde_json::Value;
use std::{fs, path::Path};

const LEGACY: &str = "code/rust/src/engine/engine_contracts/corpus";
const IMPORTED: &str = "code/rust/src/tfqm_import/engine/engine_contracts/corpus";

fn copy_fixture(root: &Path, layout: &str) -> (String, String) {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../src/tfqm_import/engine/engine_contracts/corpus");
    let manifest_name = Path::new(MANIFEST).strip_prefix(LEGACY).unwrap();
    let mut manifest: Value =
        serde_json::from_slice(&fs::read(source.join(manifest_name)).unwrap()).unwrap();
    manifest["entries"].as_array_mut().unwrap().truncate(1);
    manifest["unreconciled"].as_array_mut().unwrap().truncate(1);
    let entry = &manifest["entries"][0];
    let pending = manifest["unreconciled"][0]["projection"].as_str().unwrap();
    let reviewed_source = entry["source"].as_str().unwrap();
    let target = root.join(layout);
    for logical in [
        reviewed_source,
        entry["projection"].as_str().unwrap(),
        pending,
    ] {
        let name = Path::new(logical).strip_prefix(LEGACY).unwrap();
        let path = target.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::copy(source.join(name), path).unwrap();
    }
    fs::create_dir_all(target.join(manifest_name).parent().unwrap()).unwrap();
    fs::write(
        target.join(manifest_name),
        serde_json::to_vec(&manifest).unwrap(),
    )
    .unwrap();
    (reviewed_source.to_owned(), pending.to_owned())
}

#[test]
fn both_layouts_verify_the_same_inputs_and_watch_their_actual_files() {
    for layout in [LEGACY, IMPORTED] {
        let fixture = tempfile::tempdir().unwrap();
        let (_, pending) = copy_fixture(fixture.path(), layout);
        let report = verify_projected_corpus(fixture.path()).unwrap();
        assert_eq!(report.reviewed_projections, 1);
        assert_eq!(report.unreconciled, [pending]);
        assert_eq!(
            report.require_complete().unwrap_err().code,
            "PROJECTION_RECONCILIATION_INCOMPLETE"
        );
        let physical_corpus = fixture.path().canonicalize().unwrap().join(layout);
        assert_eq!(report.watched_paths.len(), 5);
        for path in report.watched_paths {
            assert!(
                path.starts_with(&physical_corpus) && path.exists(),
                "{}",
                path.display()
            );
        }
    }
}

#[test]
fn a_valid_legacy_copy_cannot_mask_changed_or_missing_imported_inputs() {
    let fixture = tempfile::tempdir().unwrap();
    copy_fixture(fixture.path(), LEGACY);
    let (reviewed, pending) = copy_fixture(fixture.path(), IMPORTED);
    let physical = |name: &str| {
        fixture
            .path()
            .join(IMPORTED)
            .join(Path::new(name).strip_prefix(LEGACY).unwrap())
    };
    let pending_path = physical(&pending);
    let original = fs::read(&pending_path).unwrap();
    fs::write(&pending_path, b"changed input\n").unwrap();
    assert_eq!(
        verify_projected_corpus(fixture.path()).unwrap_err().code,
        "PROJECTION_UNRECONCILED_INPUT_CHANGED"
    );
    fs::write(pending_path, original).unwrap();
    let source_path = physical(&reviewed);
    fs::write(&source_path, b"changed reviewed source\n").unwrap();
    assert_eq!(
        verify_projected_corpus(fixture.path()).unwrap_err().code,
        "PROJECTION_SOURCE_DIGEST_MISMATCH"
    );
    fs::remove_file(source_path).unwrap();
    assert_eq!(
        verify_projected_corpus(fixture.path()).unwrap_err().code,
        "PROJECTION_INPUT_MISSING_OR_ESCAPED"
    );
}
