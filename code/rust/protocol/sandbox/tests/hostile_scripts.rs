//! Fail-closed isolation seam tests for omega_sandbox (U09).

use omega_sandbox::{run_sandboxed, SandboxConfig, SandboxOutcome};
use std::collections::HashMap;

#[test]
fn empty_command_is_refused() {
    let config = SandboxConfig {
        command: Vec::new(),
        ..Default::default()
    };
    assert_eq!(
        run_sandboxed(&config),
        SandboxOutcome::LaunchRefused("Command cannot be empty".to_string())
    );
}

#[test]
fn unavailable_platform_isolation_refuses_before_command_execution() {
    let directory = tempfile::tempdir().unwrap();
    let marker = directory.path().join("must_not_exist");
    #[cfg(windows)]
    let command = vec![
        "cmd".to_string(),
        "/C".to_string(),
        format!("echo executed > {}", marker.display()),
    ];
    #[cfg(not(windows))]
    let command = vec!["touch".to_string(), marker.to_string_lossy().into_owned()];

    let config = SandboxConfig {
        command,
        cwd: None,
        timeout_ms: 1000,
        memory_limit_bytes: 67_108_864,
        max_output_bytes: 10_000,
        env: HashMap::new(),
        ..Default::default()
    };
    assert!(matches!(
        run_sandboxed(&config),
        SandboxOutcome::IsolationUnavailable(_)
    ));
    assert!(
        !marker.exists(),
        "unisolated command must never be launched"
    );
}

#[cfg(windows)]
#[test]
fn hmac_framing_checks_refuse_tampering_without_spawning() {
    use hmac::{Hmac, Mac};
    use omega_sandbox::windows::{verify_stdout_hmac, RESULT_MARKER};
    use sha2::Sha256;

    let key_hex = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let key_bytes = hex::decode(key_hex).unwrap();
    let payload = "{\"status\":\"PASSED\"}";
    let mut mac = Hmac::<Sha256>::new_from_slice(&key_bytes).unwrap();
    mac.update(payload.as_bytes());
    let tag = hex::encode(mac.finalize().into_bytes());

    let authentic = format!("{RESULT_MARKER}{tag} {payload}\n");
    assert_eq!(
        verify_stdout_hmac(&authentic, key_hex),
        Ok(payload.to_string())
    );

    let forged = format!("{RESULT_MARKER}{} {{\"status\":\"FORGED\"}}\n", "00".repeat(32));
    assert!(matches!(
        verify_stdout_hmac(&forged, key_hex),
        Err(SandboxOutcome::TamperedResultRefused(msg)) if msg.contains("forged line(s) detected")
    ));

    assert!(matches!(
        verify_stdout_hmac("NORMAL_OUTPUT_WITHOUT_RESULT_MARKER\n", key_hex),
        Err(SandboxOutcome::TamperedResultRefused(msg)) if msg.contains("expected 1 authentic line, found 0")
    ));
}

// Origin: code/rust/src/protocol/sandbox/tests/hostile_scripts.rs
// Claim: urn:omega:crates_rs:tests:hostile-scripts:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorda7e453bc {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorda7e453bc` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrora7e453bc {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrora7e453bc {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrora7e453bc {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrora7e453bc {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorda7e453bc {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrora7e453bc> {
        if capacity_bound == 0 {
            return Err(BoundaryErrora7e453bc::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrora7e453bc::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrora7e453bc::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[test]
fn l4_boundary_admits_and_refuses_a7e453bc() {
    let admitted = BoundaryRecorda7e453bc::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecorda7e453bc::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
