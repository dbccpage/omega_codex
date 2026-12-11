//! RPL-02 acceptance: the offline bundle's envelopes verify with zero
//! network; a dropped envelope line is caught by the log and head pin, not by
//! the bundle; a registry version that differs from the pinned one is
//! refused. AuthorityEffect: None.

use omega_context_verify::offline_bundle::{
    verify_offline_bundle, OfflineBundleReport, TrustPin, POLICY_FILE, RECEIPTS_FILE, REGISTRY_FILE,
};
use omega_context_verify::{sha256_ref, Bundle, Ed25519RecordKey};
use omega_epistemic_immune_system::authenticated::{Purpose, TrustPolicy, TrustedKey, POLICY_SCHEMA};
use omega_epistemic_immune_system::authorization_envelope::TestKeySigner;
use omega_epistemic_immune_system::capability_registry::{seal_registry, Registry, REGISTRY_PREDICATE};
use omega_kernel::receipt_envelope::{seal, DsseSigner};
use omega_replay::record_log::{LogConfig, RecordLog};
use omega_types::execution_record::{
    BuildRef, ExecutionRecord, RecordMetadata, ReplayMaterialRef, UnixSeconds, RECORD_SCHEMA,
};
use serde_json::json;
use std::path::{Path, PathBuf};

const NOW: u64 = 1_700_000_000;
const LOG_RUN: &str = "rpl02-log";

fn digest(tag: &str) -> String {
    sha256_ref(tag.as_bytes())
}

fn record(n: usize) -> ExecutionRecord {
    ExecutionRecord {
        schema: RECORD_SCHEMA.into(),
        run_id: format!("run-{n}"),
        operation: Some("solve".into()),
        declaration_digest: None,
        operator: None,
        input_sha256: digest(&format!("input {n}")),
        instance_sha256: None,
        build: BuildRef::unbound(None, "test fixture"),
        accepted_limits: json!({}),
        steps: vec![],
        output_sha256: digest(&format!("output {n}")),
        outcome: json!({"kind": "refused", "code": "FIXTURE"}),
        replay: ReplayMaterialRef {
            retention: "RETAINED".into(),
            input_bytes: digest(&format!("input {n}")),
            command_bytes: None,
            output_bytes: digest(&format!("output {n}")),
        },
        metadata: RecordMetadata { wall_start: UnixSeconds(0), wall_end: UnixSeconds(0) },
    }
}

struct Fixture {
    bundle: Bundle,
    verifier: Ed25519RecordKey,
    pin: TrustPin,
    lines: Vec<Vec<u8>>,
}

fn scratch(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("rpl02-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn policy(registry_key: &TestKeySigner) -> TrustPolicy {
    TrustPolicy {
        schema_version: POLICY_SCHEMA.into(),
        trust_domain: "omega.test".into(),
        keys: vec![TrustedKey {
            issuer: "operator".into(),
            key_id: registry_key.keyid().into(),
            public_key_hex: registry_key.public_key_hex(),
            purposes: vec![Purpose::Admission],
            scopes: vec![REGISTRY_PREDICATE.into()],
            not_before: NOW - 10,
            not_after: NOW + 10,
            max_lifetime_seconds: 60,
            revoked: false,
            observer_source_digest: None,
        }],
    }
}

fn write_lines(root: &Path, lines: &[Vec<u8>]) {
    let mut body = Vec::new();
    for line in lines {
        body.extend_from_slice(line);
        body.push(b'\n');
    }
    std::fs::write(root.join(RECEIPTS_FILE), body).unwrap();
}

fn fixture(tag: &str, registry_version: u64) -> Fixture {
    let root = scratch(tag);
    let pin_dir = root.with_extension("pins");
    let _ = std::fs::remove_dir_all(&pin_dir);
    std::fs::create_dir_all(&pin_dir).unwrap();
    std::fs::create_dir_all(root.join("records")).unwrap();
    std::fs::create_dir_all(root.join("trust")).unwrap();

    let records_key = TestKeySigner::new("test-only/host-records", [7; 32]).unwrap();
    let verifier = Ed25519RecordKey::from_hex(records_key.keyid(), &records_key.public_key_hex()).unwrap();
    let mut log = RecordLog::create(&root.join("log"), &pin_dir, LOG_RUN, LogConfig::default()).unwrap();
    let mut lines = Vec::new();
    for n in 0..3 {
        let r = record(n);
        let bytes = seal(&r.to_statement().unwrap(), &records_key).unwrap().to_bytes().unwrap();
        assert!(!bytes.contains(&b'\n'));
        std::fs::write(root.join("records").join(format!("{}.dsse.json", r.run_id)), &bytes).unwrap();
        log.append(json!({
            "kind": "record",
            "run_id": r.run_id,
            "record_custody": sha256_ref(&bytes),
            "record_semantic": r.replay_identity().unwrap(),
        }))
        .unwrap();
        lines.push(bytes);
    }
    write_lines(&root, &lines);

    let registry_key = TestKeySigner::new("test-only/operator", [9; 32]).unwrap();
    let policy_bytes = serde_json::to_vec(&policy(&registry_key)).unwrap();
    std::fs::write(root.join(POLICY_FILE), &policy_bytes).unwrap();
    let registry = Registry::new(registry_version, vec![], vec![]).unwrap();
    let registry_bytes = seal_registry(&registry, &registry_key).unwrap().to_bytes().unwrap();
    std::fs::write(root.join(REGISTRY_FILE), registry_bytes).unwrap();

    Fixture {
        bundle: Bundle {
            root,
            pin_dir,
            log_run: LOG_RUN.into(),
        },
        verifier,
        pin: TrustPin {
            policy_sha256: sha256_ref(&policy_bytes),
            registry_version: 3,
        },
        lines,
    }
}

fn run(f: &Fixture) -> OfflineBundleReport {
    verify_offline_bundle(&f.bundle, &f.verifier, &f.pin, NOW)
}

#[test]
fn a_complete_bundle_verifies_offline() {
    let f = fixture("ok", 3);
    let report = run(&f);
    assert_eq!(report.trust_policy.status, "VERIFIED");
    assert_eq!(report.registry.status, "VERIFIED", "{:?}", report.registry);
    assert_eq!(report.registry_version, Some(3));
    assert_eq!(report.envelopes.status, "VERIFIED");
    assert_eq!(report.chain.status, "COMPLETE");
    assert_eq!(report.completeness.status, "COMPLETE");
    assert_eq!(report.sigstore.status, "ABSENT");
    assert_eq!((report.failed, report.incomplete), (0, 0));
    assert_eq!(report.lines.len(), 3);
}

#[test]
fn a_dropped_envelope_line_is_caught_by_the_log_not_the_bundle() {
    let f = fixture("dropped", 3);
    let kept = vec![f.lines[0].clone(), f.lines[2].clone()];
    write_lines(&f.bundle.root, &kept);
    let report = run(&f);
    // The bundle alone looks fine: every remaining line verifies.
    assert_eq!(report.envelopes.status, "VERIFIED");
    assert_eq!(report.completeness.status, "ENVELOPE_MISSING");
    assert!(report.completeness.detail.as_deref().unwrap().starts_with("run-1:"));
    assert_eq!(report.failed, 1);
}

#[test]
fn reordered_lines_are_not_evidence_either_way() {
    let f = fixture("reordered", 3);
    let reordered = vec![f.lines[2].clone(), f.lines[0].clone(), f.lines[1].clone()];
    write_lines(&f.bundle.root, &reordered);
    assert_eq!(run(&f).completeness.status, "COMPLETE");
}

#[test]
fn an_envelope_the_log_does_not_name_is_refused() {
    let f = fixture("extra", 3);
    let records_key = TestKeySigner::new("test-only/host-records", [7; 32]).unwrap();
    let extra = seal(&record(9).to_statement().unwrap(), &records_key).unwrap().to_bytes().unwrap();
    let mut lines = f.lines.clone();
    lines.push(extra);
    write_lines(&f.bundle.root, &lines);
    assert_eq!(run(&f).completeness.status, "ENVELOPE_NOT_IN_LOG");
}

#[test]
fn a_registry_version_that_differs_from_the_pin_is_refused() {
    let f = fixture("version", 4);
    let report = run(&f);
    assert_eq!(report.registry.status, "REGISTRY_VERSION_MISMATCH");
    assert_eq!(report.registry_version, Some(4));
    assert_eq!(report.failed, 1);
}

#[test]
fn a_policy_other_than_the_pinned_one_is_refused() {
    let mut f = fixture("policy", 3);
    f.pin.policy_sha256 = digest("another policy");
    let report = run(&f);
    assert_eq!(report.trust_policy.status, "TRUST_POLICY_MISMATCH");
    assert_eq!(report.registry.status, "NOT_CHECKED");
}

#[test]
fn a_tampered_line_and_a_foreign_signer_are_named() {
    let f = fixture("tamper", 3);
    let mut lines = f.lines.clone();
    let other = TestKeySigner::new("test-only/someone-else", [3; 32]).unwrap();
    lines[1] = seal(&record(1).to_statement().unwrap(), &other).unwrap().to_bytes().unwrap();
    write_lines(&f.bundle.root, &lines);
    let report = run(&f);
    assert_eq!(report.envelopes.status, "SIGNATURE_REFUSED");
    assert_eq!(report.lines[1].status, "SIGNATURE_REFUSED");
    assert_eq!(report.lines[0].status, "VERIFIED");
}

#[test]
fn without_the_head_pin_completeness_is_unverifiable() {
    let f = fixture("nopin", 3);
    std::fs::remove_dir_all(&f.bundle.pin_dir).unwrap();
    std::fs::create_dir_all(&f.bundle.pin_dir).unwrap();
    let report = run(&f);
    assert_eq!(report.completeness.status, "UNVERIFIABLE");
    assert!(report.incomplete >= 1);
}

#[test]
fn carried_sigstore_bundles_are_not_counted_as_checked() {
    let f = fixture("sigstore", 3);
    std::fs::create_dir_all(f.bundle.root.join("sigstore")).unwrap();
    std::fs::write(f.bundle.root.join("sigstore/a.sigstore.json"), b"{}").unwrap();
    let report = run(&f);
    assert_eq!(report.sigstore.status, "SIGSTORE_NOT_VERIFIED");
    assert_eq!(report.incomplete, 1);
}

#[test]
fn the_offline_module_names_no_network_api() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(root.join("src/offline_bundle.rs")).unwrap();
    for word in ["std::net", "TcpStream", "UdpSocket", "reqwest", "ureq", "hyper", "rekor.sigstore.dev"] {
        assert!(!text.contains(word), "offline_bundle.rs names {word}");
    }
}

#[test]
fn a_non_directory_sigstore_path_is_not_reported_absent() {
    let f = fixture("sigstore-file", 3);
    std::fs::write(f.bundle.root.join("sigstore"), b"carried data").unwrap();
    let report = run(&f);
    assert_eq!(report.sigstore.status, "SIGSTORE_DIRECTORY_INVALID");
    assert_eq!((report.failed, report.incomplete), (1, 0));
}

#[test]
fn a_non_file_sigstore_bundle_is_refused() {
    let f = fixture("sigstore-directory-entry", 3);
    std::fs::create_dir_all(f.bundle.root.join("sigstore/a.sigstore.json")).unwrap();
    let report = run(&f);
    assert_eq!(report.sigstore.status, "SIGSTORE_ENTRY_INVALID");
    assert_eq!((report.failed, report.incomplete), (1, 0));
}
