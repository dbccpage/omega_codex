use std::path::Path;

use mub::artifact_manifest::{
    check_manifest_hashes, global_certificate_target_status, GlobalCertificateStatus,
};

#[test]
fn global_certificate_target_is_non_ignored_and_manifest_bound() {
    let crate_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    check_manifest_hashes(crate_root).expect("manifest hashes for present receipts match");

    match global_certificate_target_status(crate_root) {
        GlobalCertificateStatus::Ready => {}
        GlobalCertificateStatus::MissingArtifacts(missing) => {
            assert!(
                missing.iter().any(|m| m
                    .relative_path
                    .ends_with("global-wall-certificate-Q-exact.json.gz")),
                "missing list should name the loaded Q artifact"
            );
            assert!(
                missing.iter().any(|m| m
                    .relative_path
                    .ends_with("global-wall-certificate-psd-witness.json")),
                "missing list should name the PSD witness artifact"
            );
        }
    }
}
