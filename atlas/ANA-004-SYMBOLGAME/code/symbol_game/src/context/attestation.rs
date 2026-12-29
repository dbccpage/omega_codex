//! Build attestation at the context seam (ticket EXE-03).
//!
//! At start the host hashes its own executable and compares it with the
//! `attestation.v1` sidecar that `attest_build` wrote beside it
//! (`contracts::build_attestation`). A release build refuses every
//! context route when the executable is not the attested one. A development
//! build serves them and marks each response `evidence: UNBOUND`, so an
//! answer from an unattested binary never reads as bound. The EXE-01 record
//! takes the same field. Binds bytes to bytes; it trusts the OS loader and the
//! file it hashes. AuthorityEffect: None.

use contracts::build_attestation::{self, BuildEvidence, Unbound};
use serde_json::{json, Value};
use std::sync::OnceLock;

/// A release build (no debug assertions) enforces the attestation.
pub const RELEASE: bool = !cfg!(debug_assertions);

static STARTUP: OnceLock<BuildEvidence> = OnceLock::new();

/// The host's own executable compared once with its sidecar; later calls
/// return the first result.
pub fn startup() -> &'static BuildEvidence {
    STARTUP.get_or_init(|| match std::env::current_exe() {
        Ok(path) => build_attestation::check(&path),
        Err(e) => BuildEvidence::Unbound(Unbound::ExecutableUnreadable(e.to_string())),
    })
}

/// The `evidence` value every context response carries, or the refusal code
/// when a release build is not bound.
pub fn gate(evidence: &BuildEvidence, release: bool) -> Result<Value, &'static str> {
    match evidence {
        BuildEvidence::Bound {
            attestation_sha256,
            manifest_sha256,
            executable_sha256,
        } => Ok(json!({
            "status": "BOUND",
            "attestation_sha256": attestation_sha256,
            "manifest_sha256": manifest_sha256,
            "executable_sha256": executable_sha256,
        })),
        BuildEvidence::Unbound(reason) if release => Err(reason.code()),
        BuildEvidence::Unbound(reason) => Ok(json!({
            "status": "UNBOUND",
            "reason": reason.code(),
        })),
    }
}

static SELF_DIGEST: OnceLock<Option<String>> = OnceLock::new();

/// The digest of the running executable, hashed once; `None` when it cannot
/// be read.
pub fn self_digest() -> Option<&'static str> {
    SELF_DIGEST
        .get_or_init(|| {
            let path = std::env::current_exe().ok()?;
            Some(build_attestation::sha256_ref(&std::fs::read(path).ok()?))
        })
        .as_deref()
}

/// The record's view of the build (EXE-01): BOUND with all three digests, or
/// UNBOUND with the reason and whatever executable digest is known.
pub fn build_ref(evidence: &BuildEvidence) -> r#type::execution_record::BuildRef {
    use r#type::execution_record::BuildRef;
    match evidence {
        BuildEvidence::Bound {
            attestation_sha256,
            manifest_sha256,
            executable_sha256,
        } => BuildRef::bound(
            executable_sha256.clone(),
            attestation_sha256.clone(),
            manifest_sha256.clone(),
        ),
        BuildEvidence::Unbound(Unbound::ExecutableMismatch { observed, .. }) => {
            BuildRef::unbound(Some(observed.clone()), evidence_code(evidence))
        }
        BuildEvidence::Unbound(_) => BuildRef::unbound(self_digest().map(str::to_owned), evidence_code(evidence)),
    }
}

fn evidence_code(evidence: &BuildEvidence) -> &'static str {
    match evidence {
        BuildEvidence::Bound { .. } => "BOUND",
        BuildEvidence::Unbound(reason) => reason.code(),
    }
}
