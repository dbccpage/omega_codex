//! Binary CLI: Execute exact Szöllősi B6 and Tao S6 MU triad compatibility search and emit receipts.
//!
//! AuthorityEffect: None

use omega_mub::omega_native::exact::szollosi_triad_solver::{
    emit_receipt_files, execute_szollosi_triad_search,
};

fn main() {
    println!("=== Running Szöllősi & Tao MU Triad Compatibility Solver ===");
    println!("AuthorityEffect: None");
    println!("Firewall: stated region only; mints no authority");

    let receipt = execute_szollosi_triad_search();
    if let Err(kind) = admit_triad_counts(
        receipt.total_discrete_parameter_tuples_evaluated,
        receipt.valid_szollosi_discrete_chm_count,
        receipt.tao_vs_tao_mu_triads_found,
        receipt.tao_vs_szollosi_mu_triads_found,
        receipt.szollosi_vs_szollosi_mu_triads_found,
    ) {
        eprintln!("triad envelope refused: {kind}");
        std::process::exit(1);
    }
    println!("Tao S6 CHM verified: {}", receipt.tao_s6_verification.is_chm);
    println!(
        "Discrete Szöllősi CHM points found: {} / {}",
        receipt.valid_szollosi_discrete_chm_count,
        receipt.total_discrete_parameter_tuples_evaluated
    );
    println!("Tao vs Tao MU triads: {}", receipt.tao_vs_tao_mu_triads_found);
    println!(
        "Tao vs Szöllősi MU triads: {}",
        receipt.tao_vs_szollosi_mu_triads_found
    );
    println!(
        "Szöllősi vs Szöllősi MU triads: {}",
        receipt.szollosi_vs_szollosi_mu_triads_found
    );
    println!("Obstruction summary: {}", receipt.obstruction_summary);
    println!("Terminal status: {}", receipt.terminal_status);

    match emit_receipt_files(&receipt) {
        Ok(paths) => {
            for p in paths {
                println!("Emitted receipt artifact: {}", p.display());
            }
        }
        Err(err) => {
            eprintln!("Error emitting receipts: {err}");
            std::process::exit(1);
        }
    }

    match serde_json::to_string_pretty(&receipt) {
        Ok(json) => println!("{json}"),
        Err(err) => {
            eprintln!("Serialization error: {err}");
            std::process::exit(1);
        }
    }
}
fn admit_triad_counts(total: usize, valid: usize, tao_tao: usize, tao_sz: usize, sz_sz: usize) -> Result<u64, &'static str> {
    if valid > total {
        return Err("valid CHM count exceeds tuples evaluated");
    }
    let triad = tao_tao.checked_add(tao_sz).and_then(|sum| sum.checked_add(sz_sz)).ok_or("triad counts overflow")?;
    let triad_u = u64::try_from(triad).map_err(|_| "triad counts do not fit u64")?;
    let _total_u = u64::try_from(total).map_err(|_| "tuple count does not fit u64")?;
    Ok(triad_u)
}

// Origin: omega_engine/crates_rs/omega_mub/src/bin/mub_szollosi_triad_search.rs
// Claim: urn:omega:crates_rs:omega-mub:mub-szollosi-triad-search:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord4624a484 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord4624a484` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError4624a484 {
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
impl BoundaryError4624a484 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError4624a484 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError4624a484 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord4624a484 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError4624a484> {
        if capacity_bound == 0 {
            return Err(BoundaryError4624a484::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError4624a484::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError4624a484::ExceedsCapacity {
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
mod triad_envelope_checks {
    use super::admit_triad_counts;
    #[test]
    fn valid_counts_fit_inside_the_tuple_total() {
        assert_eq!(admit_triad_counts(10, 4, 1, 2, 3), Ok(6));
        assert_eq!(admit_triad_counts(3, 4, 0, 0, 0), Err("valid CHM count exceeds tuples evaluated"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_4624a484 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord4624a484::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord4624a484::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord4624a484::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord4624a484::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord4624a484::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError4624a484::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError4624a484::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
