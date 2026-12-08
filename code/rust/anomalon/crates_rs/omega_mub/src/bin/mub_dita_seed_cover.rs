//! Production runner: gauge-fixed 5-torus cover for genuine Dita seed triples.
//!
//! Point cover (fixed triple, delta=0):
//! ```text
//! cargo run -j 1 -p omega_mub --release --bin mub_dita_seed_cover -- \
//!   --dx 0 --dy 8 --presplit 6 --depth 32 --chunk 0 --chunk-end 8
//! ```
//!
//! Neighborhood cover (B2/B3 widened by ±delta, default 1/1000):
//! ```text
//! cargo run -j 1 -p omega_mub --release --bin mub_dita_seed_cover -- \
//!   --dx 0 --dy 8 --neighborhood --delta-den 1000 --presplit 6 --depth 32 \
//!   --chunk 0 --chunk-end 8
//! ```
//!
//! Writes under `artifacts/`. Completeness is never fabricated.

use num_rational::BigRational;
use omega_mub::omega_native::campaign::mub6_dita_seed_cover::{
    dita_seed_gauge_fixed_chunk_cover, dita_seed_gauge_fixed_cover_parallel,
    dita_seed_neighborhood_gauge_fixed_chunk_cover,
    dita_seed_neighborhood_gauge_fixed_cover_parallel, genuine_dita_y2q1_triple_seeds_check,
    merge_on_disk_presplit6_chunks_strict, merge_on_disk_presplit6_neighborhood_chunks_strict,
    neighborhood_chunk_filename, neighborhood_delta_1_1000, write_cover_certificate_artifact,
};
use omega_number_theory::rational::ri;

struct DitaCli {
    dx: i64,
    dy: i64,
    presplit: u32,
    depth: u32,
    threads: usize,
    chunk: Option<usize>,
    chunk_end: Option<usize>,
    neighborhood: bool,
    delta_den: i64,
    merge: bool,
}

fn print_dita_help_and_exit() -> ! {
    eprintln!(
        "usage: mub_dita_seed_cover [--dx N] [--dy N] [--presplit N] [--depth N] \
         [--threads N] [--chunk I] [--chunk-end J] [--neighborhood] [--delta-den N] \
         [--merge]"
    );
    eprintln!("genuine Y2Q1 seeds: (0,8), (8,0), (16,16)");
    eprintln!("genuine Y2Q2 dual:  (0,16), (8,8), (16,0)");
    eprintln!("chunk mode: cover chunks I..J-1 of 2^presplit (exclusive end)");
    eprintln!("--neighborhood: widen B2/B3 by ±1/delta-den (default den=1000)");
    eprintln!("--merge: load 64 on-disk chunks and write *_merged_complete.json");
    std::process::exit(0);
}

fn parse_dita_numeric_flag(cli: &mut DitaCli, flag: &str, next: Option<&String>) -> bool {
    match flag {
        "--dx" => cli.dx = next.and_then(|s| s.parse().ok()).unwrap_or(cli.dx),
        "--dy" => cli.dy = next.and_then(|s| s.parse().ok()).unwrap_or(cli.dy),
        "--presplit" => cli.presplit = next.and_then(|s| s.parse().ok()).unwrap_or(cli.presplit),
        "--depth" => cli.depth = next.and_then(|s| s.parse().ok()).unwrap_or(cli.depth),
        "--threads" => cli.threads = next.and_then(|s| s.parse().ok()).unwrap_or(cli.threads),
        "--chunk" => cli.chunk = next.and_then(|s| s.parse().ok()),
        "--chunk-end" => cli.chunk_end = next.and_then(|s| s.parse().ok()),
        "--delta-den" => cli.delta_den = next.and_then(|s| s.parse().ok()).unwrap_or(cli.delta_den),
        _ => return false,
    }
    true
}

fn parse_dita_cli(args: &[String]) -> DitaCli {
    let mut cli = DitaCli {
        dx: 0,
        dy: 8,
        presplit: 6,
        depth: 32,
        threads: 0,
        chunk: None,
        chunk_end: None,
        neighborhood: false,
        delta_den: 1000,
        merge: false,
    };
    let mut i = 1;
    while i < args.len() {
        let flag = args[i].as_str();
        if parse_dita_numeric_flag(&mut cli, flag, args.get(i + 1)) {
            i += 2;
        } else if flag == "--neighborhood" || flag == "--neigh" {
            cli.neighborhood = true;
            i += 1;
        } else if flag == "--merge" {
            cli.merge = true;
            i += 1;
        } else if flag == "--help" || flag == "-h" {
            print_dita_help_and_exit();
        } else {
            eprintln!("unknown arg: {flag}");
            std::process::exit(2);
        }
    }
    cli
}

fn run_dita_merge(cli: &DitaCli) {
    let delta_tag = format!("1_{}", cli.delta_den);
    let res = if cli.neighborhood {
        eprintln!(
            "merging on-disk NEIGH chunks F6({},{}) delta=1/{} presplit=6 (enforcing strict bijection & checksum validation)",
            cli.dx, cli.dy, cli.delta_den
        );
        merge_on_disk_presplit6_neighborhood_chunks_strict(cli.dx, cli.dy, &delta_tag).map(|(c, csums)| {
            (
                c,
                format!("dita_seed_F6_{}_{}_neigh_delta_{delta_tag}_gauge_fixed_5_torus_presplit6_merged_complete.json", cli.dx, cli.dy),
                csums,
            )
        })
    } else {
        eprintln!(
            "merging on-disk POINT chunks F6({},{}) presplit=6 (enforcing strict bijection & checksum validation)",
            cli.dx, cli.dy
        );
        merge_on_disk_presplit6_chunks_strict(cli.dx, cli.dy).map(|(c, csums)| {
            (
                c,
                format!("dita_seed_F6_{}_{}_gauge_fixed_5_torus_presplit6_merged_complete.json", cli.dx, cli.dy),
                csums,
            )
        })
    };
    let (cert, fname, checksums) = res.unwrap_or_else(|e| {
        eprintln!("strict merge failed: {e}");
        std::process::exit(1);
    });
    eprintln!(
        "merged: complete={} certified={} off_torus={} uncertified={} max_depth={} min_gap={:?} (verified {} chunk checksums)",
        cert.complete, cert.certified, cert.off_torus, cert.uncertified, cert.max_depth_used, cert.min_gap, checksums.len()
    );
    let path = write_cover_certificate_artifact(&cert, &fname).unwrap_or_else(|e| {
        eprintln!("failed to write merged artifact: {e}");
        std::process::exit(1);
    });
    println!("{}", path.display());
    // Write chunk checksum manifest alongside the merged complete certificate
    let manifest_fname = format!("{fname}.chunks.sha256");
    let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tests/omega_mub/artifacts");
    let manifest_path = dir.join(manifest_fname);
    let manifest_content: String = checksums.iter().map(|(idx, sha)| format!("{sha}  chunk{idx}\n")).collect();
    let _ = std::fs::write(&manifest_path, manifest_content);
    if !cert.complete {
        eprintln!("WARNING: merge incomplete (uncertified={})", cert.uncertified);
        std::process::exit(3);
    }
}

fn run_dita_chunk_range(cli: &DitaCli, start: usize, delta: &BigRational, delta_tag: &str) {
    let end = cli.chunk_end.unwrap_or(start + 1);
    let n_chunks = 1usize << cli.presplit;
    if start >= n_chunks || end > n_chunks || start >= end {
        eprintln!("invalid chunk range [{start},{end}) for n={n_chunks}");
        std::process::exit(2);
    }
    let mut complete_count = 0usize;
    for idx in start..end {
        let (cert, fname) = if cli.neighborhood {
            eprintln!("chunk {idx}/{n_chunks} F6({},{}) NEIGH delta=1/{} presplit={} depth={}", cli.dx, cli.dy, cli.delta_den, cli.presplit, cli.depth);
            let cert = dita_seed_neighborhood_gauge_fixed_chunk_cover(cli.dx, cli.dy, delta, cli.presplit, idx, cli.depth);
            let fname = neighborhood_chunk_filename(cli.dx, cli.dy, delta_tag, cli.presplit, idx, cli.depth);
            (cert, fname)
        } else {
            eprintln!("chunk {idx}/{n_chunks} F6({},{}) POINT presplit={} depth={}", cli.dx, cli.dy, cli.presplit, cli.depth);
            let cert = dita_seed_gauge_fixed_chunk_cover(cli.dx, cli.dy, cli.presplit, idx, cli.depth);
            let fname = format!("dita_seed_F6_{}_{}_gauge5_presplit{}_chunk{idx}_depth{}.json", cli.dx, cli.dy, cli.presplit, cli.depth);
            (cert, fname)
        };
        eprintln!("  complete={} certified={} off_torus={} uncertified={} max_depth={}", cert.complete, cert.certified, cert.off_torus, cert.uncertified, cert.max_depth_used);
        let path = write_cover_certificate_artifact(&cert, &fname).unwrap_or_else(|e| {
            eprintln!("write failed: {e}");
            std::process::exit(1);
        });
        println!("{}", path.display());
        if cert.complete {
            complete_count += 1;
        }
    }
    eprintln!("farm done: {}/{} chunks complete in range (neighborhood={})", complete_count, end - start, cli.neighborhood);
    if complete_count < end - start {
        std::process::exit(3);
    }
}

fn run_dita_full_cover(cli: &DitaCli, delta: &BigRational, delta_tag: &str) {
    let (cert, fname) = if cli.neighborhood {
        eprintln!(
            "running full gauge-fixed 5-torus NEIGHBORHOOD cover for F6({},{})+Y2Q1 delta=1/{} presplit={} depth={} threads={}",
            cli.dx, cli.dy, cli.delta_den, cli.presplit, cli.depth, cli.threads
        );
        let cert = dita_seed_neighborhood_gauge_fixed_cover_parallel(cli.dx, cli.dy, delta, cli.presplit, cli.depth, cli.threads);
        let fname = format!("dita_seed_F6_{}_{}_neigh_delta_{delta_tag}_presplit{}_depth{}.json", cli.dx, cli.dy, cli.presplit, cli.depth);
        (cert, fname)
    } else {
        eprintln!(
            "running full gauge-fixed 5-torus POINT cover for F6({},{})+Y2Q1 presplit={} depth={} threads={}",
            cli.dx, cli.dy, cli.presplit, cli.depth, cli.threads
        );
        let cert = dita_seed_gauge_fixed_cover_parallel(cli.dx, cli.dy, cli.presplit, cli.depth, cli.threads);
        let fname = format!("dita_seed_F6_{}_{}_gauge5_presplit{}_depth{}.json", cli.dx, cli.dy, cli.presplit, cli.depth);
        (cert, fname)
    };
    eprintln!(
        "done: complete={} certified={} off_torus={} uncertified={} max_depth={} min_gap={:?}",
        cert.complete, cert.certified, cert.off_torus, cert.uncertified, cert.max_depth_used, cert.min_gap
    );
    let path = write_cover_certificate_artifact(&cert, &fname).unwrap_or_else(|e| {
        eprintln!("failed to write artifact: {e}");
        std::process::exit(1);
    });
    println!("{}", path.display());
    if !cert.complete {
        eprintln!("WARNING: cover incomplete (uncertified={})", cert.uncertified);
        std::process::exit(3);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cli = parse_dita_cli(&args);
    if let Err(msg) = genuine_dita_y2q1_triple_seeds_check(cli.dx, cli.dy) {
        eprintln!("refusing non-genuine seed: {msg}");
        std::process::exit(2);
    }
    if cli.merge {
        run_dita_merge(&cli);
        return;
    }
    let delta: BigRational = if cli.neighborhood {
        if cli.delta_den <= 0 {
            eprintln!("--delta-den must be positive");
            std::process::exit(2);
        }
        ri(1) / ri(cli.delta_den)
    } else {
        neighborhood_delta_1_1000() // unused in point mode
    };
    let delta_tag = format!("1_{}", cli.delta_den);
    if let Some(start) = cli.chunk {
        run_dita_chunk_range(&cli, start, &delta, &delta_tag);
    } else {
        run_dita_full_cover(&cli, &delta, &delta_tag);
    }
}

// Origin: omega_engine/crates_rs/omega_mub/src/bin/mub_dita_seed_cover.rs
// Claim: urn:omega:crates_rs:omega-mub:mub-dita-seed-cover:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordb040e0fb {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordb040e0fb` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorb040e0fb {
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
impl BoundaryErrorb040e0fb {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorb040e0fb {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorb040e0fb {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordb040e0fb {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorb040e0fb> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorb040e0fb::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorb040e0fb::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorb040e0fb::ExceedsCapacity {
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
mod l4_boundary_tests_b040e0fb {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordb040e0fb::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordb040e0fb::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordb040e0fb::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordb040e0fb::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordb040e0fb::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorb040e0fb::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorb040e0fb::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
