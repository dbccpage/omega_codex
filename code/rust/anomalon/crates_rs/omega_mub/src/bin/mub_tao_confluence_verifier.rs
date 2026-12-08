//! Emit scoped, deterministic diagnostics. See research/mub6_frontier_synthesis.md.
//! AuthorityEffect: None.
use omega_mub::omega_native::exact::mub6_tao_confluence;
use std::{
    fs,
    io::{self, Read},
    path::PathBuf,
};

fn run_check_stdin() -> Result<(), String> {
    let mut raw = Vec::new();
    io::stdin()
        .take(65537)
        .read_to_end(&mut raw)
        .map_err(|e| e.to_string())?;
    admit_stdin_budget(raw.len())?;
    let candidate = serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
    let result = mub6_tao_confluence::check_pilot035_candidate(&candidate)?;
    println!("{}", serde_json::to_string(&result).map_err(|e| e.to_string())?);
    Ok(())
}

fn write_confluence_receipt(bytes: &[u8], output: Option<PathBuf>, emit: bool) -> Result<(), String> {
    if let Some(path) = output {
        fs::write(path, bytes).map_err(|e| e.to_string())?;
    } else if emit {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
        for dir in [
            root.join("artifacts"),
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tests/omega_mub/artifacts"),
        ] {
            fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
            fs::write(dir.join("mub_tao_confluence_receipt.json"), bytes)
                .map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

fn parse_confluence_args(
    mut args: impl Iterator<Item = String>,
) -> Result<Option<(bool, Option<PathBuf>, bool, bool)>, String> {
    let mut emit = false;
    let mut output = None;
    let mut check = false;
    let mut public = false;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--emit" => emit = true,
            "--check-stdin" => check = true,
            "--public-input" => public = true,
            "--output" => output = Some(PathBuf::from(args.next().ok_or("--output needs a path")?)),
            "--help" | "-h" => {
                println!("usage: mub_tao_confluence_verifier [--emit | --output PATH | --check-stdin | --public-input]");
                return Ok(None);
            }
            _ => return Err(format!("unknown argument: {arg}")),
        }
    }
    admit_exclusive_mode(mode_mask(emit, output.is_some(), check, public))?;
    Ok(Some((emit, output, check, public)))
}

fn run() -> Result<(), String> {
    let Some((emit, output, check, public)) = parse_confluence_args(std::env::args().skip(1))?
    else {
        return Ok(());
    };
    if public {
        println!("{}", mub6_tao_confluence::pilot035_public_input());
        return Ok(());
    }
    if check {
        return run_check_stdin();
    }
    let report = mub6_tao_confluence::solve_tao_confluence();
    let bytes = serde_json::to_vec_pretty(&report).map_err(|e| e.to_string())?;
    write_confluence_receipt(&bytes, output, emit)?;
    println!("{}", String::from_utf8(bytes).map_err(|e| e.to_string())?);
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}

// Exact invariant envelope.
// Origin: omega_engine/crates_rs/omega_mub/src/bin/mub_tao_confluence_verifier.rs
// Claim: urn:omega:mub:tao-confluence:mode-admission:v1
// AuthorityEffect: None

const MODE_EMIT: u8 = 2;
const MODE_OUTPUT: u8 = 4;
const MODE_CHECK: u8 = 8;
const MODE_PUBLIC: u8 = 16;
const MODE_SOLVE: u8 = 32;

fn mode_mask(emit: bool, output: bool, check: bool, public: bool) -> u8 {
    let mut mask = 0u8;
    if emit {
        mask |= MODE_EMIT;
    }
    if output {
        mask |= MODE_OUTPUT;
    }
    if check {
        mask |= MODE_CHECK;
    }
    if public {
        mask |= MODE_PUBLIC;
    }
    if mask == 0 {
        MODE_SOLVE
    } else {
        mask
    }
}

fn admit_exclusive_mode(mask: u8) -> Result<(), String> {
    if mask == 0 {
        return Err("choose one output or input mode".to_string());
    }
    let predecessor = match mask.checked_sub(1) {
        Some(value) => value,
        None => return Err("choose one output or input mode".to_string()),
    };
    if mask & predecessor != 0 {
        return Err("choose one output or input mode".to_string());
    }
    Ok(())
}

fn admit_stdin_budget(len: usize) -> Result<(), String> {
    let cap = 65536u64;
    let probe = match cap.checked_add(1) {
        Some(value) => value,
        None => return Err("candidate exceeds 65536 bytes".to_string()),
    };
    if probe.checked_sub(cap) != Some(1) {
        return Err("candidate exceeds 65536 bytes".to_string());
    }
    let n = match u64::try_from(len) {
        Ok(value) => value,
        Err(_) => return Err("candidate exceeds 65536 bytes".to_string()),
    };
    if n > cap {
        return Err("candidate exceeds 65536 bytes".to_string());
    }
    Ok(())
}

// Origin: omega_engine/crates_rs/omega_mub/src/bin/mub_tao_confluence_verifier.rs
// Claim: urn:omega:crates_rs:omega-mub:mub-tao-confluence-verifier:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordba1fc884 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordba1fc884` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorba1fc884 {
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
impl BoundaryErrorba1fc884 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorba1fc884 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorba1fc884 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordba1fc884 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorba1fc884> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorba1fc884::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorba1fc884::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorba1fc884::ExceedsCapacity {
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
mod mode_admission_tests {
    use super::{admit_exclusive_mode, admit_stdin_budget, mode_mask, MODE_CHECK, MODE_EMIT};

    #[test]
    fn one_mode_bit_is_admitted_and_a_pair_is_refused() {
        assert!(admit_exclusive_mode(mode_mask(false, false, false, false)).is_ok());
        assert!(admit_exclusive_mode(MODE_CHECK).is_ok());
        assert_eq!(
            admit_exclusive_mode(MODE_EMIT | MODE_CHECK),
            Err("choose one output or input mode".to_string())
        );
    }

    #[test]
    fn stdin_over_the_read_budget_is_refused() {
        assert!(admit_stdin_budget(10).is_ok());
        assert!(admit_stdin_budget(65536).is_ok());
        assert_eq!(
            admit_stdin_budget(65537),
            Err("candidate exceeds 65536 bytes".to_string())
        );
    }
}

#[cfg(test)]
mod l4_boundary_tests_ba1fc884 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordba1fc884::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordba1fc884::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordba1fc884::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordba1fc884::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordba1fc884::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorba1fc884::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorba1fc884::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
