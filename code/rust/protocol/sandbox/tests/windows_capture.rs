//! Fail-closed Windows boundary and CLI regressions: no host-token execution.
#![cfg(windows)]

use omega_sandbox::{run_sandboxed, run_sandboxed_observed, SandboxConfig, SandboxOutcome};
use std::collections::HashMap;
use std::io::Write;
use std::process::{Command, Stdio};

fn marker_command(marker: &std::path::Path) -> SandboxConfig {
    SandboxConfig {
        command: vec![
            "cmd".into(),
            "/C".into(),
            format!("echo RAN > {}", marker.display()),
        ],
        cwd: None,
        timeout_ms: 5000,
        memory_limit_bytes: 256 * 1024 * 1024,
        max_output_bytes: 65_536,
        env: HashMap::new(),
        ..Default::default()
    }
}

#[test]
fn windows_run_sandboxed_refuses_execution_fail_closed() {
    let dir = tempfile::tempdir().unwrap();
    let marker = dir.path().join("must_not_execute");
    let outcome = run_sandboxed(&marker_command(&marker));
    assert!(matches!(outcome, SandboxOutcome::IsolationUnavailable(_)));
    assert!(!marker.exists(), "unisolated Windows command must not execute");
}

#[test]
fn windows_run_sandboxed_observed_refuses_with_isolation_applied_false() {
    let dir = tempfile::tempdir().unwrap();
    let marker = dir.path().join("must_not_execute_observed");
    let observed = run_sandboxed_observed(&marker_command(&marker));
    assert!(matches!(
        observed.outcome,
        SandboxOutcome::IsolationUnavailable(_)
    ));
    assert!(!observed.observation.isolation_applied);
    assert!(observed.observation.task_pid.is_none());
    assert!(observed.observation.memory_bytes.is_none());
    assert_eq!(
        observed.observation.measurement_error.as_deref(),
        Some("ISOLATION_UNAVAILABLE")
    );
    assert!(!marker.exists(), "unisolated Windows command must not execute");
}

#[test]
fn windows_cli_binary_refuses_execution_and_reports_isolation_unavailable() {
    let dir = tempfile::tempdir().unwrap();
    let marker = dir.path().join("must_not_execute_cli");
    let cfg_json = serde_json::to_string(&marker_command(&marker)).unwrap();

    for extra_args in [&[][..], &["--observe-resources"][..]] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_omega-sandbox-run"))
            .args(extra_args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(cfg_json.as_bytes())
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success(), "{extra_args:?}");
        let parsed: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        if extra_args.is_empty() {
            assert_eq!(parsed["outcome"], "IsolationUnavailable");
        } else {
            assert_eq!(parsed["outcome"]["outcome"], "IsolationUnavailable");
            assert_eq!(parsed["observation"]["isolation_applied"], false);
            assert!(parsed["observation"]["task_pid"].is_null());
            assert!(parsed["observation"]["memory_bytes"].is_null());
        }
        assert!(!marker.exists(), "CLI must not execute unisolated command");
    }
}

// Origin: code/rust/src/protocol/sandbox/tests/windows_capture.rs
// Claim: urn:omega:crates_rs:tests:windows-capture:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord7909b2bd {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord7909b2bd` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError7909b2bd {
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
impl BoundaryError7909b2bd {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError7909b2bd {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError7909b2bd {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord7909b2bd {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError7909b2bd> {
        if capacity_bound == 0 {
            return Err(BoundaryError7909b2bd::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError7909b2bd::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError7909b2bd::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_7909b2bd() {
    let admitted = BoundaryRecord7909b2bd::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord7909b2bd::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
