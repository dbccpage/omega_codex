//! The MCP client (omega_mcp_client) against Omega's own stdio server
//! (`omega_symbol_game --mcp`): nothing is exposed until the registry pins
//! it, and once pinned every tool is admitted with the registry's tier.
//! AuthorityEffect: None.

use omega_epistemic_immune_system::authenticated::{
    Purpose, TrustPolicy, TrustedKey, POLICY_SCHEMA,
};
use omega_epistemic_immune_system::authorization_envelope::TestKeySigner;
use omega_epistemic_immune_system::capability_registry::{
    capability_digest, seal_registry, verify_registry, CapabilityEntry, CapabilityKind, Registry,
    Tier, VerifiedRegistry, REGISTRY_PREDICATE,
};
use omega_mcp_client::{check_session, ListedTool, ServerListing, StdioServer, Verdict};
use std::path::Path;
use std::time::Duration;

const NOW: u64 = 1_700_000_000;

fn list() -> (Vec<ListedTool>, String) {
    let mut server = StdioServer::spawn(
        Path::new(env!("CARGO_BIN_EXE_omega_symbol_game")),
        &["--mcp".to_owned()],
        Duration::from_secs(30),
    )
    .unwrap();
    let version = server.protocol_version().to_owned();
    (server.list_tools().unwrap().0, version)
}

fn verified(entries: Vec<CapabilityEntry>) -> VerifiedRegistry {
    use omega_kernel::receipt_envelope::DsseSigner;
    let registry = Registry::new(1, entries, vec![]).unwrap();
    let held = TestKeySigner::new("test-only/registry-held", [3; 32]).unwrap();
    let bytes = seal_registry(&registry, &held).unwrap().to_bytes().unwrap();
    let policy = TrustPolicy {
        schema_version: POLICY_SCHEMA.into(),
        trust_domain: "omega.test".into(),
        keys: vec![TrustedKey {
            issuer: "operator".into(),
            key_id: held.keyid().into(),
            public_key_hex: held.public_key_hex(),
            purposes: vec![Purpose::Admission],
            scopes: vec![REGISTRY_PREDICATE.into()],
            not_before: NOW - 10,
            not_after: NOW + 10,
            max_lifetime_seconds: 60,
            revoked: false,
            observer_source_digest: None,
        }],
    };
    verify_registry(&bytes, &policy, NOW).unwrap()
}

#[test]
fn omega_server_tools_are_refused_until_pinned_then_admitted() {
    let (tools, version) = list();
    assert_eq!(version, "2025-06-18", "the newest version both sides speak");
    assert!(!tools.is_empty());
    let listing = ServerListing {
        server_id: "omega".into(),
        tools: tools.clone(),
        ttl_ms: None,
    };

    let empty = check_session(&verified(vec![]), &[listing.clone()], NOW).unwrap();
    assert_eq!(empty.admitted, 0);
    assert!(empty.servers[0]
        .tools
        .iter()
        .all(|t| t.verdict == Verdict::Unregistered));

    let mut entries: Vec<CapabilityEntry> = tools
        .iter()
        .map(|t| CapabilityEntry {
            capability_id: format!("omega/{}", t.listing.name),
            kind: CapabilityKind::Tool,
            source_revision: "test".into(),
            capability_digest: capability_digest(&t.listing).unwrap(),
            tier: Tier::Reversible,
            scopes: vec!["context".into()],
            predicate_types: vec![],
            signer_key_id: None,
            public_key_hex: None,
            max_calls_per_run: 1,
            not_before: NOW - 100,
            not_after: NOW + 100,
            revoked: false,
        })
        .collect();
    entries.sort_by(|a, b| a.capability_id.cmp(&b.capability_id));
    let pinned = check_session(&verified(entries), &[listing], NOW).unwrap();
    assert_eq!(
        (pinned.admitted, pinned.refused),
        (tools.len(), 0),
        "{pinned:#?}"
    );
    assert!(pinned
        .exposed()
        .iter()
        .all(|(_, tier)| *tier >= Tier::Reversible));

    // A second listing from a fresh process pins the same set.
    let (again, _) = list();
    let second = ServerListing {
        server_id: "omega".into(),
        tools: again,
        ttl_ms: None,
    };
    let report = check_session(&verified(vec![]), &[second], NOW).unwrap();
    assert_eq!(
        report.servers[0].listing_set_digest,
        empty.servers[0].listing_set_digest
    );
}
