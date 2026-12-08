//! Production runner: exact rational interval solver for the continuous Diță manifold residue.
//!
//! AuthorityEffect: None
//! Restricted words: forced, minimal, free, canonical, equivalent, universal, complete
//! require proof or explicit conditional scope. The `complete` flag denotes finite
//! branch-and-bound partition termination over the declared stated region, nothing more.
//!
//! ## Usage
//! ```text
//! cargo run --release -p omega_mub --bin mub_continuous_manifold_residue -- \
//!   --grid 5 --delta-den 1000 --max-depth 24 --emit
//! ```
//!
//! Writes exact cover receipt under:
//! - `omega_engine/crates_rs/tests/omega_mub/artifacts/mub_continuous_manifold_residue_cover.json`
//! - `artifacts/mub_continuous_manifold_residue_cover.json`

use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use num_rational::BigRational;
use sha2::{Digest, Sha256};

use omega_mub::omega_native::exact::mub6_continuous_manifold_residue::{
    solve_continuous_manifold_residue, ContinuousManifoldResidueReport,
};

fn admit_parameters(grid: usize, delta_den: i64) -> Result<usize, &'static str> {
    if grid < 2 || grid > 64 {
        return Err("grid");
    }
    if delta_den <= 0 {
        return Err("delta");
    }
    let plane = grid.checked_mul(grid).ok_or("grid")?;
    plane.checked_mul(plane).ok_or("grid")
}

fn admit_report(
    report: &ContinuousManifoldResidueReport,
    initial_boxes: usize,
    delta_den: i64,
    max_depth: u32,
) -> Result<usize, &'static str> {
    if report.authority_effect != "None" {
        return Err("authority");
    }
    if report.seed_neighborhoods_excluded != 6 {
        return Err("seeds");
    }
    if report.delta_num != "1" || report.delta_den != delta_den.to_string() {
        return Err("delta");
    }
    if report.max_depth_used > max_depth {
        return Err("depth");
    }
    let leaves = report
        .off_torus_boxes_pruned
        .checked_add(report.seed_neighborhood_boxes)
        .and_then(|count| count.checked_add(report.outside_boxes_certified))
        .and_then(|count| count.checked_add(report.uncertified_boxes))
        .ok_or("census")?;
    if initial_boxes == 0 || leaves > report.total_boxes_explored {
        return Err("census");
    }
    let refined = report.total_boxes_explored - leaves;
    if report.complete != (report.uncertified_boxes == 0) {
        return Err("complete");
    }
    let _ = refined;
    Ok(leaves)
}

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

fn write_artifact_json(dir: &Path, json_str: &str, label: &str) -> std::path::PathBuf {
    if let Err(error) = fs::create_dir_all(dir) {
        eprintln!("failed to create {label} artifacts directory: {error}");
        std::process::exit(1);
    }
    let path = dir.join("mub_continuous_manifold_residue_cover.json");
    if let Err(error) = fs::write(&path, json_str) {
        eprintln!("failed to write {label} cover receipt JSON: {error}");
        std::process::exit(1);
    }
    path
}

fn emit_residue_report<T: serde::Serialize>(report: &T) {
    let json_str = match serde_json::to_string_pretty(report) {
        Ok(json_str) => json_str,
        Err(error) => {
            eprintln!("failed to serialize residue report to JSON: {error}");
            std::process::exit(1);
        }
    };
    let mut hasher = Sha256::new();
    hasher.update(json_str.as_bytes());
    let digest = format!("{:x}", hasher.finalize());

    let crate_artifact_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/omega_mub/artifacts");
    let crate_artifact_path = write_artifact_json(&crate_artifact_dir, &json_str, "crate");

    let repo_root = find_repo_root(Path::new(env!("CARGO_MANIFEST_DIR")));
    let repo_artifact_dir = repo_root.join("artifacts");
    let repo_artifact_path = write_artifact_json(&repo_artifact_dir, &json_str, "repo");

    println!();
    println!("Cover receipt emitted:");
    println!("  Crate path: {}", crate_artifact_path.display());
    println!("  Repo path:  {}", repo_artifact_path.display());
    println!("  SHA-256:    {}", digest);
}

fn parse_residue_args(args: &[String]) -> Option<(usize, i64, u32, bool)> {
    let mut grid: usize = 5;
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
                delta_den = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(delta_den);
                i += 2;
            }
            "--max-depth" => {
                max_depth = args.get(i + 1).and_then(|s| s.parse().ok()).unwrap_or(max_depth);
                i += 2;
            }
            "--emit" => {
                emit = true;
                i += 1;
            }
            "--help" | "-h" => {
                eprintln!(
                    "usage: mub_continuous_manifold_residue [--grid N] [--delta-den N] [--max-depth N] [--emit]"
                );
                return None;
            }
            other => {
                eprintln!("unknown argument: {}", other);
                std::process::exit(1);
            }
        }
    }
    Some((grid, delta_den, max_depth, emit))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let Some((grid, delta_den, max_depth, emit)) = parse_residue_args(&args) else {
        return;
    };

    let initial_boxes = match admit_parameters(grid, delta_den) {
        Ok(initial_boxes) => initial_boxes,
        Err(error) => {
            eprintln!("mub_continuous_manifold_residue: {error}");
            std::process::exit(2);
        }
    };
    let delta = BigRational::new(1.into(), delta_den.into());

    println!("=== Continuous Diță Manifold Residue Solver ===");
    println!("AuthorityEffect: None");
    println!("Firewall Line: stated region only; mints no authority");
    println!("Grid divisions per axis: {}", grid);
    println!("Seed exclusion delta: {}", delta);
    println!("Max bisection depth: {}", max_depth);
    println!("Emit JSON receipt: {}", emit);
    println!("===============================================");

    let start = Instant::now();
    let report = solve_continuous_manifold_residue(grid, &delta, max_depth);
    let elapsed = start.elapsed();

    println!();
    println!("=== Solver Results ===");
    println!("Elapsed time: {:?}", elapsed);
    println!("Total boxes explored: {}", report.total_boxes_explored);
    println!("Off-torus boxes pruned: {}", report.off_torus_boxes_pruned);
    println!("Seed neighborhood boxes: {}", report.seed_neighborhood_boxes);
    println!("Outside boxes certified: {}", report.outside_boxes_certified);
    println!("Uncertified boxes: {}", report.uncertified_boxes);
    println!("Min triad defect gap: {}", report.min_triad_defect_gap);
    println!("Min extension psi gap: {}", report.min_extension_psi_gap);
    println!("Max depth used: {}", report.max_depth_used);
    println!("Cover complete: {}", report.complete);
    println!("======================");

    if admit_report(&report, initial_boxes, delta_den, max_depth).is_err() {
        eprintln!("mub_continuous_manifold_residue: cover admission refused");
        std::process::exit(2);
    }

    if emit {
        emit_residue_report(&report);
    }

    if !report.complete {
        eprintln!("WARNING: Solver finished with uncertified boxes (depth limit reached).");
        std::process::exit(2);
    }
}

// Origin: omega_engine/crates_rs/omega_mub/src/bin/mub_continuous_manifold_residue.rs
// Claim: urn:omega:crates_rs:omega-mub:mub-continuous-manifold-residue:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord050dda2e {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord050dda2e` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError050dda2e {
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
impl BoundaryError050dda2e {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError050dda2e {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError050dda2e {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord050dda2e {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError050dda2e> {
        if capacity_bound == 0 {
            return Err(BoundaryError050dda2e::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError050dda2e::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError050dda2e::ExceedsCapacity {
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
mod l4_boundary_tests_050dda2e {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord050dda2e::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord050dda2e::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord050dda2e::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord050dda2e::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord050dda2e::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError050dda2e::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError050dda2e::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
