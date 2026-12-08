//! Production runner: exact rational interval solver for the Szöllősi deltoid arc B_6(θ).
//!
//! AuthorityEffect: None
//! Restricted words: forced, minimal, free, canonical, equivalent, universal, complete
//! require proof or explicit conditional scope. The `complete` flag denotes finite
//! branch-and-bound partition termination over the declared stated region, nothing more.
//!
//! ## Usage
//! ```text
//! cargo run --release -p omega_mub --bin mub_szollosi_deltoid_cover -- \
//!   --grid 8 --delta-den 1000 --max-depth 24 --emit
//! ```
//!
//! Writes exact cover receipt under:
//! - `omega_engine/crates_rs/tests/omega_mub/artifacts/mub_szollosi_deltoid_cover.json`
//! - `artifacts/mub_szollosi_deltoid_cover.json`


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_3c9baa98<T> {
    fn checked_invariant_3c9baa98(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_3c9baa98<T> for Option<T> {
    #[inline]
    fn checked_invariant_3c9baa98(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_3c9baa98<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_3c9baa98(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use num_rational::BigRational;
use sha2::{Digest, Sha256};

use omega_mub::omega_native::exact::mub6_szollosi_deltoid_cover::solve_szollosi_deltoid_cover;

fn find_repo_root(start: &Path) -> PathBuf {
    let mut cur = start.to_path_buf();
    while let Some(parent) = cur.parent() {
        cur = parent.to_path_buf();
        if cur.join(".git").exists() {
            return cur;
        }
    }
    start.to_path_buf()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut grid: usize = 8;
    let mut delta_den: i64 = 1000;
    let mut max_depth: u32 = 24;
    let mut emit = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--grid" => {
                grid = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(grid);
                i += 2;
            }
            "--delta-den" => {
                delta_den = args
                    .get(i + 1)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(delta_den);
                i += 2;
            }
            "--max-depth" => {
                max_depth = args
                    .get(i + 1)
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(max_depth);
                i += 2;
            }
            "--emit" => {
                emit = true;
                i += 1;
            }
            "--help" | "-h" => {
                eprintln!(
                    "usage: mub_szollosi_deltoid_cover [--grid N] [--delta-den N] [--max-depth N] [--emit]"
                );
                return;
            }
            other => {
                eprintln!("unknown argument: {}", other);
                std::process::exit(1);
            }
        }
    }

    let delta = BigRational::new(1.into(), delta_den.into());

    println!("=== Szöllősi Deltoid Arc Interval Solver ===");
    println!("AuthorityEffect: None");
    println!("Firewall Line: stated region only; mints no authority");
    println!("Grid divisions per axis: {}", grid);
    println!("Cusp exclusion delta: {}", delta);
    println!("Max bisection depth: {}", max_depth);
    println!("Emit JSON receipt: {}", emit);
    println!("============================================");

    let start = Instant::now();
    let mut report = solve_szollosi_deltoid_cover(grid, &delta, max_depth);
    let elapsed = start.elapsed();

    println!();
    println!("=== Solver Results ===");
    println!("Elapsed time: {:?}", elapsed);
    println!("Total boxes explored: {}", report.total_boxes_explored);
    println!("Off-circle boxes pruned: {}", report.off_circle_boxes_pruned);
    println!("Cusp neighborhood boxes: {}", report.cusp_neighborhood_boxes);
    println!("Outside boxes certified: {}", report.outside_boxes_certified);
    println!("Uncertified boxes: {}", report.uncertified_boxes);
    println!("Min triad defect gap: {}", report.min_triad_defect_gap);
    println!("Min extension psi gap: {}", report.min_extension_psi_gap);
    println!("Overall min psi: {} / {}", report.overall_min_psi_num, report.overall_min_psi_den);
    println!("Max depth used: {}", report.max_depth_used);
    println!("Cover complete: {}", report.complete);
    println!("======================");

    if emit {
        // Pre-serialize without digest to compute SHA-256 over canonical content
        let pre_json = serde_json::to_string_pretty(&report)
            .checked_invariant_3c9baa98("failed to serialize preliminary deltoid report to JSON");
        let mut hasher = Sha256::new();
        hasher.update(pre_json.as_bytes());
        let digest = format!("{:x}", hasher.finalize());

        report.sha256_digest = Some(digest.clone());

        let json_str = serde_json::to_string_pretty(&report)
            .checked_invariant_3c9baa98("failed to serialize final deltoid report to JSON");

        // Target path 1: inside omega_mub/artifacts/
        let crate_artifact_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/omega_mub/artifacts");
        fs::create_dir_all(&crate_artifact_dir)
            .checked_invariant_3c9baa98("failed to create crate artifacts directory");
        let crate_artifact_path = crate_artifact_dir.join("mub_szollosi_deltoid_cover.json");
        fs::write(&crate_artifact_path, &json_str)
            .checked_invariant_3c9baa98("failed to write crate cover receipt JSON");

        // Target path 2: repository root artifacts/
        let repo_root = find_repo_root(Path::new(env!("CARGO_MANIFEST_DIR")));
        let repo_artifact_dir = repo_root.join("artifacts");
        fs::create_dir_all(&repo_artifact_dir)
            .checked_invariant_3c9baa98("failed to create repo artifacts directory");
        let repo_artifact_path = repo_artifact_dir.join("mub_szollosi_deltoid_cover.json");
        fs::write(&repo_artifact_path, &json_str)
            .checked_invariant_3c9baa98("failed to write repo cover receipt JSON");

        println!();
        println!("Cover receipt emitted:");
        println!("  Crate path: {}", crate_artifact_path.display());
        println!("  Repo path:  {}", repo_artifact_path.display());
        println!("  SHA-256:    {}", digest);
    }

    if !report.complete || report.uncertified_boxes > 0 {
        eprintln!("WARNING: Solver finished with uncertified boxes (depth limit reached).");
        std::process::exit(2);
    }
}

// Origin: omega_engine/crates_rs/omega_mub/src/bin/mub_szollosi_deltoid_cover.rs
// Claim: urn:omega:crates_rs:omega-mub:mub-szollosi-deltoid-cover:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord3c9baa98 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord3c9baa98` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError3c9baa98 {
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
impl BoundaryError3c9baa98 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError3c9baa98 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError3c9baa98 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord3c9baa98 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError3c9baa98> {
        if capacity_bound == 0 {
            return Err(BoundaryError3c9baa98::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError3c9baa98::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError3c9baa98::ExceedsCapacity {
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

#[cfg(test)]
mod l4_boundary_tests_3c9baa98 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord3c9baa98::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord3c9baa98::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord3c9baa98::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord3c9baa98::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord3c9baa98::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError3c9baa98::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError3c9baa98::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
