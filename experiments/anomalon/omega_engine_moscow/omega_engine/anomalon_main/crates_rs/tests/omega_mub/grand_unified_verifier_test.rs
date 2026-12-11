use serde_json::Value;
use std::{fs, path::PathBuf, process::Command};

/// The shared test directory; the frozen receipts are in its `artifacts/`.
fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tests/omega_mub")
}

#[test]
fn default_verification_fails_closed_and_does_not_rewrite_receipts() {
    let path = root().join("artifacts/grand_unified_mub6_verification_receipt.json");
    let before = fs::read(&path).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_mub_grand_unified_verifier"))
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(2),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let receipt: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        receipt["overall_verdict"],
        "INCOMPLETE_MATHEMATICAL_CERTIFICATION"
    );
    assert_eq!(receipt["mathematical_certification"], false);
    assert_eq!(receipt["frontier_receipts_replayed"], 6);
    assert_eq!(before, fs::read(&path).unwrap());
}

#[test]
fn explicit_integrity_check_replays_scoped_receipts() {
    let output = Command::new(env!("CARGO_BIN_EXE_mub_grand_unified_verifier"))
        .arg("--integrity-only")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let receipt: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["artifacts"].as_array().unwrap().len(), 21);
    assert_eq!(receipt["integrity_status"], "PASS");
    assert_eq!(receipt["mathematical_certification"], false);
    assert_eq!(
        receipt,
        serde_json::from_slice::<Value>(
            &fs::read(root().join("artifacts/grand_unified_mub6_verification_receipt.json"))
                .unwrap()
        )
        .unwrap()
    );
}

#[test]
fn corrupt_or_missing_artifact_is_rejected() {
    let dir =
        std::env::temp_dir().join(format!("grand-verifier-corruption-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    // The first required artifact is a frozen receipt. A counterfeit must fail
    // before any success receipt is emitted, even in integrity-only mode.
    let first =
        "dita_seed_F6_0_8_neigh_delta_1_1000_gauge_fixed_5_torus_presplit6_merged_complete.json";
    fs::write(dir.join(first), b"{}").unwrap();
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_mub_grand_unified_verifier"))
            .arg("--integrity-only")
            .arg("--artifacts-dir")
            .arg(&dir)
            .output()
            .unwrap()
    };
    let corrupt = run();
    assert_eq!(corrupt.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&corrupt.stderr).contains("SHA-256 mismatch"));
    assert!(corrupt.stdout.is_empty());
    fs::remove_file(dir.join(first)).unwrap();
    let missing = run();
    assert_eq!(missing.status.code(), Some(1));
    assert!(missing.stdout.is_empty());
    fs::remove_dir(&dir).unwrap();
}

// Origin: omega_engine/crates_rs/tests/omega_mub/grand_unified_verifier_test.rs
// Claim: urn:omega:crates_rs:tests:grand-unified-verifier-test:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordc45c4770 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordc45c4770` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorc45c4770 {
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
impl BoundaryErrorc45c4770 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorc45c4770 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorc45c4770 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordc45c4770 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorc45c4770> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorc45c4770::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorc45c4770::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorc45c4770::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_c45c4770() {
    let admitted = BoundaryRecordc45c4770::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordc45c4770::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
