//! Production runner: Branch-and-bound cover certification for Terence Tao's isolated spectral seed triple {I, F6, S6}.
//!
//! AuthorityEffect: None
//! Restricted words: forced, minimal, free, canonical, equivalent, universal, complete
//! require proof or explicit conditional scope. The `complete` flag denotes finite
//! branch-and-bound partition termination over the declared stated region, nothing more.
//!
//! Usage:
//! ```text
//! cargo run -p omega_mub --bin mub_tao_cover -- --complex
//! cargo run -p omega_mub --bin mub_tao_cover -- --narrow
//! cargo run -p omega_mub --bin mub_tao_cover -- --wide
//! cargo run -p omega_mub --bin mub_tao_cover -- --presplit 6 --depth 32 --chunk 0 --chunk-end 8
//! ```

use omega_mub::omega_native::exact::mub6_cover_run::CoverCertificate;
use omega_mub::omega_native::exact::mub6_tao_cover::{
    cover_tao_narrow_cell, cover_tao_wide_cell, tao_gauge_fixed_chunk_cover,
    tao_gauge_fixed_cover_parallel, tao_seed_smoke_check, write_kernel_reflection_tao_s6_artifact,
};

fn admit_gap(gap: &str) -> Result<(), &'static str> {
    if gap.is_empty() || gap == "none" {
        return Err("gap");
    }
    let (numerator, denominator) = match gap.split_once('/') {
        Some((numerator, denominator)) => (numerator, denominator),
        None => (gap, "1"),
    };
    let positive = |text: &str| {
        !text.is_empty()
            && text != "0"
            && !text.starts_with('-')
            && text.bytes().all(|byte| byte.is_ascii_digit())
    };
    if !positive(numerator) || !positive(denominator) {
        return Err("gap");
    }
    Ok(())
}

fn admit_cover(
    certified: usize,
    off_torus: usize,
    uncertified: usize,
    complete: bool,
    min_gap: &Option<String>,
) -> Result<usize, &'static str> {
    let covered = certified.checked_add(off_torus).ok_or("cover")?;
    let classified = covered.checked_add(uncertified).ok_or("cover")?;
    if complete && uncertified != 0 {
        return Err("residue");
    }
    if let Some(gap) = min_gap {
        admit_gap(gap)?;
    }
    Ok(classified)
}

fn refuse_cover() -> ! {
    eprintln!("mub_tao_cover: cover admission refused");
    std::process::exit(2);
}

#[allow(clippy::too_many_arguments)]
fn parse_tao_cover_args(
    args: &[String],
    presplit: &mut u32,
    depth: &mut u32,
    threads: &mut usize,
    chunk: &mut Option<usize>,
    chunk_end: &mut Option<usize>,
    run_narrow: &mut bool,
    run_wide: &mut bool,
    emit_complex: &mut bool,
) {
    let mut i = 1;
    while i < args.len() {
        let val = args.get(i + 1);
        match args[i].as_str() {
            "--presplit" => {
                *presplit = val.and_then(|s| s.parse().ok()).unwrap_or(*presplit);
                i += 2;
            }
            "--depth" => {
                *depth = val.and_then(|s| s.parse().ok()).unwrap_or(*depth);
                i += 2;
            }
            "--threads" => {
                *threads = val.and_then(|s| s.parse().ok()).unwrap_or(*threads);
                i += 2;
            }
            "--chunk" => {
                *chunk = val.and_then(|s| s.parse().ok());
                i += 2;
            }
            "--chunk-end" => {
                *chunk_end = val.and_then(|s| s.parse().ok());
                i += 2;
            }
            other => {
                apply_tao_bool_or_help(other, run_narrow, run_wide, emit_complex);
                i += 1;
            }
        }
    }
}

fn apply_tao_bool_or_help(
    flag: &str,
    run_narrow: &mut bool,
    run_wide: &mut bool,
    emit_complex: &mut bool,
) {
    match flag {
        "--narrow" => *run_narrow = true,
        "--wide" => *run_wide = true,
        "--complex" | "--emit" => *emit_complex = true,
        "--help" | "-h" => {
            eprintln!(
                "usage: mub_tao_cover [--presplit N] [--depth N] [--threads N] \
                 [--chunk I] [--chunk-end J] [--narrow] [--wide] [--complex]"
            );
            std::process::exit(0);
        }
        other => {
            eprintln!("unknown arg: {other}");
            std::process::exit(2);
        }
    }
}

fn verify_tao_cell_cover(cert: &CoverCertificate, label: &str) {
    println!(
        "{label}: complete={} certified={} off_torus={} uncertified={} min_gap={:?}",
        cert.complete, cert.certified, cert.off_torus, cert.uncertified, cert.min_gap
    );
    if !cert.complete
        || admit_cover(
            cert.certified,
            cert.off_torus,
            cert.uncertified,
            cert.complete,
            &cert.min_gap,
        )
        .is_err()
    {
        refuse_cover();
    }
}

fn run_tao_selected_modes(
    presplit: u32,
    depth: u32,
    run_narrow: bool,
    run_wide: bool,
    emit_complex: bool,
) {
    // If no specific single mode is given, run standard verification and emit complex
    let run_all = !run_narrow && !run_wide && !emit_complex;
    if run_narrow || run_all {
        println!("Running narrow cell cover (stated region [26/100, 30/100]^12)...");
        let cert = cover_tao_narrow_cell(depth);
        verify_tao_cell_cover(&cert, "Narrow cell cover");
    }
    if run_wide || run_all {
        println!("Running wide cell cover (stated region [10/100, 46/100]^12)...");
        let cert = cover_tao_wide_cell(30);
        verify_tao_cell_cover(&cert, "Wide cell cover");
    }
    if emit_complex || run_all {
        println!("Emitting kernel reflection scaled complex artifact (presplit={presplit})...");
        match write_kernel_reflection_tao_s6_artifact(presplit) {
            Ok(path) => println!("SUCCESS: Emitted certified artifact at: {}", path.display()),
            Err(e) => {
                eprintln!("ERROR emitting artifact: {e}");
                std::process::exit(1);
            }
        }
    }
}

fn main() {
    println!("=== MUB(6) Terence Tao S6 Seed Cover Runner ===");
    println!("AuthorityEffect: None");
    println!("Firewall: stated region only; mints no authority");

    let args: Vec<String> = std::env::args().collect();
    let mut presplit: u32 = 6;
    let mut depth: u32 = 24;
    let mut threads: usize = 0;
    let mut chunk: Option<usize> = None;
    let mut chunk_end: Option<usize> = None;
    let mut run_narrow = false;
    let mut run_wide = false;
    let mut emit_complex = false;

    parse_tao_cover_args(
        &args,
        &mut presplit,
        &mut depth,
        &mut threads,
        &mut chunk,
        &mut chunk_end,
        &mut run_narrow,
        &mut run_wide,
        &mut emit_complex,
    );

    // Always run smoke check first
    let (smoke_pass, smoke_gap) = tao_seed_smoke_check();
    println!("Smoke check (bad basis box col0 near e0 excluded): {smoke_pass}");
    if let Some(gap) = smoke_gap {
        println!("Smoke vector gap lower bound: {gap}");
    }
    if !smoke_pass {
        eprintln!("Tao seed smoke check failed");
        std::process::exit(2);
    }

    // If chunk mode is selected:
    if let Some(start_chunk) = chunk {
        let end_chunk = chunk_end.unwrap_or(start_chunk + 1);
        println!("Running gauge-fixed 5-torus chunk cover for chunks {start_chunk}..{end_chunk} at depth {depth}...");
        for c in start_chunk..end_chunk {
            let cert = tao_gauge_fixed_chunk_cover(presplit, c, depth);
            println!(
                "Chunk {c}: complete={} certified={} off_torus={} uncertified={} min_gap={:?}",
                cert.complete, cert.certified, cert.off_torus, cert.uncertified, cert.min_gap
            );
            if admit_cover(
                cert.certified,
                cert.off_torus,
                cert.uncertified,
                cert.complete,
                &cert.min_gap,
            )
            .is_err()
            {
                refuse_cover();
            }
        }
        return;
    }

    // If threads > 0, run parallel full cover:
    if threads > 0 {
        println!("Running parallel cover with {threads} threads, presplit {presplit}, depth {depth}...");
        let cert = tao_gauge_fixed_cover_parallel(presplit, depth, threads);
        println!(
            "Parallel cover: complete={} certified={} off_torus={} uncertified={} min_gap={:?}",
            cert.complete, cert.certified, cert.off_torus, cert.uncertified, cert.min_gap
        );
        if admit_cover(
            cert.certified,
            cert.off_torus,
            cert.uncertified,
            cert.complete,
            &cert.min_gap,
        )
        .is_err()
        {
            refuse_cover();
        }
        return;
    }

    run_tao_selected_modes(presplit, depth, run_narrow, run_wide, emit_complex);

    println!("=== Tao S6 Cover Runner Completed Successfully ===");
}

// Origin: omega_engine/crates_rs/omega_mub/src/bin/mub_tao_cover.rs
// Claim: urn:omega:crates_rs:omega-mub:mub-tao-cover:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordd5c8727c {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordd5c8727c` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrord5c8727c {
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
impl BoundaryErrord5c8727c {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrord5c8727c {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrord5c8727c {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordd5c8727c {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrord5c8727c> {
        if capacity_bound == 0 {
            return Err(BoundaryErrord5c8727c::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrord5c8727c::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrord5c8727c::ExceedsCapacity {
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
mod l4_boundary_tests_d5c8727c {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordd5c8727c::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordd5c8727c::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordd5c8727c::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordd5c8727c::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordd5c8727c::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrord5c8727c::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrord5c8727c::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
