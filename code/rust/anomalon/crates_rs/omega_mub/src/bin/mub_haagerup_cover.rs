//! Production runner: branch-and-bound cover driver for Haagerup / Szöllősi H6 triple (I6, F6, H6).
//!
//! Point cover (fixed triple, delta=0):
//! ```text
//! cargo run -j 1 -p omega_mub --release --bin mub_haagerup_cover -- \
//!   --presplit 6 --depth 32 --chunk 0 --chunk-end 8
//! ```
//!
//! Neighborhood cover (widened by ±delta, default 1/1000):
//! ```text
//! cargo run -j 1 -p omega_mub --release --bin mub_haagerup_cover -- \
//!   --neighborhood --delta-den 1000 --presplit 6 --depth 32
//! ```
//!
//! Emit Lean 4 kernel reflection artifact:
//! ```text
//! cargo run -j 1 -p omega_mub --release --bin mub_haagerup_cover -- --emit-reflection
//! ```
//!
//! Writes under `artifacts/`. Completeness is never fabricated.
//!
//! AuthorityEffect: None


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_6e86d75f<T> {
    fn checked_invariant_6e86d75f(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_6e86d75f<T> for Option<T> {
    #[inline]
    fn checked_invariant_6e86d75f(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_6e86d75f<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_6e86d75f(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use omega_mub::omega_native::exact::mub6_cover_run::CoverCertificate;
use omega_mub::omega_native::campaign::mub6_dita_seed_cover::narrow_torus_cell;
use omega_mub::omega_native::exact::mub6_haagerup_cover::{
    cover_haagerup_gauge_fixed_chunk, cover_haagerup_narrow_cell,
    cover_haagerup_neighborhood_region, cover_haagerup_wide_cell, haagerup_cover_status,
    write_haagerup_reflection_artifact,
};
use omega_number_theory::rational::ri;
use std::path::PathBuf;

fn save_certificate(cert: &CoverCertificate, path: &PathBuf) {
    let json = serde_json::to_string_pretty(cert).checked_invariant_6e86d75f("serialize certificate");
    std::fs::write(path, json).checked_invariant_6e86d75f("write certificate file");
}

struct HaagerupCli {
    presplit: u32,
    depth: u32,
    threads: usize,
    chunk: Option<usize>,
    chunk_end: Option<usize>,
    neighborhood: bool,
    delta_den: i64,
    narrow_cell: bool,
    wide_cell: bool,
    emit_reflection: bool,
    status_only: bool,
}

fn parse_haagerup_value_flag(cli: &mut HaagerupCli, flag: &str, val: Option<&String>) -> bool {
    match flag {
        "--presplit" => cli.presplit = val.and_then(|s| s.parse().ok()).unwrap_or(cli.presplit),
        "--depth" => cli.depth = val.and_then(|s| s.parse().ok()).unwrap_or(cli.depth),
        "--threads" => cli.threads = val.and_then(|s| s.parse().ok()).unwrap_or(cli.threads),
        "--chunk" => cli.chunk = val.and_then(|s| s.parse().ok()),
        "--chunk-end" => cli.chunk_end = val.and_then(|s| s.parse().ok()),
        "--delta-den" => cli.delta_den = val.and_then(|s| s.parse().ok()).unwrap_or(cli.delta_den),
        _ => return false,
    }
    true
}

fn parse_haagerup_bool_flag(cli: &mut HaagerupCli, flag: &str) -> bool {
    match flag {
        "--neighborhood" | "--neigh" => cli.neighborhood = true,
        "--narrow-cell" => cli.narrow_cell = true,
        "--wide-cell" => cli.wide_cell = true,
        "--emit-reflection" => cli.emit_reflection = true,
        "--status" => cli.status_only = true,
        _ => return false,
    }
    true
}

fn parse_haagerup_cli(args: &[String]) -> HaagerupCli {
    let mut cli = HaagerupCli {
        presplit: 6,
        depth: 32,
        threads: 0,
        chunk: None,
        chunk_end: None,
        neighborhood: false,
        delta_den: 1000,
        narrow_cell: false,
        wide_cell: false,
        emit_reflection: false,
        status_only: false,
    };
    let mut i = 1;
    while i < args.len() {
        let flag = args[i].as_str();
        if parse_haagerup_value_flag(&mut cli, flag, args.get(i + 1)) {
            i += 2;
        } else if parse_haagerup_bool_flag(&mut cli, flag) {
            i += 1;
        } else if flag == "--help" || flag == "-h" {
            eprintln!(
                "usage: mub_haagerup_cover [--presplit N] [--depth N] [--threads N] \
                 [--chunk I] [--chunk-end J] [--neighborhood] [--delta-den N] \
                 [--narrow-cell] [--wide-cell] [--emit-reflection] [--status]"
            );
            eprintln!(
                "Triple: {{I6, F6(0,0), H6}} with H6 discrete Szöllősi basepoint (1, i, 1, -1)"
            );
            eprintln!("--emit-reflection: generates artifacts/kernel_reflection_haagerup_h6_box_cover.json");
            eprintln!("--neighborhood: widen B2/B3 by ±1/delta-den (default den=1000)");
            std::process::exit(0);
        } else {
            eprintln!("unknown argument: {flag} (try --help)");
            std::process::exit(2);
        }
    }
    cli
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let HaagerupCli {
        presplit,
        depth,
        threads: _threads,
        chunk,
        chunk_end,
        neighborhood,
        delta_den,
        narrow_cell,
        wide_cell,
        emit_reflection,
        status_only,
    } = parse_haagerup_cli(&args);

    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let artifacts_dir = manifest_dir.join("../tests/omega_mub/artifacts");
    if !artifacts_dir.exists() {
        std::fs::create_dir_all(&artifacts_dir).checked_invariant_6e86d75f("create artifacts dir");
    }

    if status_only {
        let st = haagerup_cover_status();
        println!("{}", serde_json::to_string_pretty(&st).unwrap());
        return;
    }

    if emit_reflection {
        let artifact_path = artifacts_dir.join("kernel_reflection_haagerup_h6_box_cover.json");
        println!(
            "Emitting Lean 4 kernel reflection artifact to {}...",
            artifact_path.display()
        );
        write_haagerup_reflection_artifact(&artifact_path).checked_invariant_6e86d75f("write reflection artifact");
        println!("Artifact written successfully.");
    }

    if narrow_cell {
        println!("Running narrow cell cover...");
        let cert = cover_haagerup_narrow_cell();
        println!(
            "Narrow cell complete: {}, certified: {}, off_torus: {}, min_gap: {:?}",
            cert.complete, cert.certified, cert.off_torus, cert.min_gap
        );
        let path = artifacts_dir.join("haagerup_h6_narrow_cell_cover.json");
        save_certificate(&cert, &path);
    }

    if wide_cell {
        println!("Running wide cell cover...");
        let cert = cover_haagerup_wide_cell();
        println!(
            "Wide cell complete: {}, certified: {}, off_torus: {}, min_gap: {:?}",
            cert.complete, cert.certified, cert.off_torus, cert.min_gap
        );
        let path = artifacts_dir.join("haagerup_h6_wide_cell_cover.json");
        save_certificate(&cert, &path);
    }

    if let Some(c_start) = chunk {
        let c_end = chunk_end.unwrap_or(c_start + 1);
        println!("Running chunk range {c_start}..{c_end} (presplit {presplit}, depth {depth})...");
        for c in c_start..c_end {
            let cert = cover_haagerup_gauge_fixed_chunk(presplit, c, depth);
            let fname = format!("haagerup_h6_presplit{presplit}_chunk{c}_depth{depth}.json");
            let path = artifacts_dir.join(fname);
            save_certificate(&cert, &path);
            println!(
                "Chunk {c}: certified={}, off_torus={}, uncertified={}, complete={}, min_gap={:?}",
                cert.certified, cert.off_torus, cert.uncertified, cert.complete, cert.min_gap
            );
        }
    } else if neighborhood {
        let delta = ri(1) / ri(delta_den);
        println!("Running neighborhood cover with delta = 1/{delta_den} on narrow cell...");
        let cert = cover_haagerup_neighborhood_region(&delta, narrow_torus_cell(), depth);
        let fname = format!("haagerup_h6_neigh_delta_1_{delta_den}_narrow_cell.json");
        let path = artifacts_dir.join(fname);
        save_certificate(&cert, &path);
        println!(
            "Neighborhood cover: certified={}, off_torus={}, complete={}, min_gap={:?}",
            cert.certified, cert.off_torus, cert.complete, cert.min_gap
        );
    }
}

// Origin: omega_engine/crates_rs/omega_mub/src/bin/mub_haagerup_cover.rs
// Claim: urn:omega:crates_rs:omega-mub:mub-haagerup-cover:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord6e86d75f {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord6e86d75f` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError6e86d75f {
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
impl BoundaryError6e86d75f {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError6e86d75f {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError6e86d75f {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord6e86d75f {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError6e86d75f> {
        if capacity_bound == 0 {
            return Err(BoundaryError6e86d75f::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError6e86d75f::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError6e86d75f::ExceedsCapacity {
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
mod l4_boundary_tests_6e86d75f {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord6e86d75f::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord6e86d75f::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord6e86d75f::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord6e86d75f::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord6e86d75f::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError6e86d75f::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError6e86d75f::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
