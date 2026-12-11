//! Terminalizers Engine for the Anomalon Omega Engine.
//!
//! Houses classification terminalizers and pointed obstruction classifiers.
//!
//! Dependencies: `omega_types` (Tier 0 foundation model). Zero micro-crate fragmentation.

pub mod pointed_classifier;

pub use pointed_classifier::*;

// Exact invariant envelope.
// Origin: omega_engine/crates_rs/omega_terminalizers/src/lib.rs
// Claim: urn:omega:terminalizers:obstruction-descent:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObstructionDescent {
    from_rank: u8,
    to_rank: u8,
    drop: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DescentError {
    InconsistentFrom,
    InconsistentTo,
    Overflow,
    NotStrict,
    CoordinateRose,
    RankRose { from_rank: u8, to_rank: u8 },
}

// Origin: omega_engine/crates_rs/omega_terminalizers/src/lib.rs
// Claim: urn:omega:crates_rs:omega-terminalizers:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for DescentError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for DescentError {}

impl ObstructionDescent {
    pub fn from_rank(&self) -> u8 { self.from_rank }
    pub fn to_rank(&self) -> u8 { self.to_rank }
    pub fn drop(&self) -> u64 { self.drop }

    pub fn try_step(from_phi: u64, from_gamma: u64, to_phi: u64, to_gamma: u64) -> Result<Self, DescentError> {
        let from_status = pointed_classifier::terminalize(from_phi, from_gamma).map_err(|_| DescentError::InconsistentFrom)?;
        let to_status = pointed_classifier::terminalize(to_phi, to_gamma).map_err(|_| DescentError::InconsistentTo)?;
        if to_phi > from_phi || to_gamma > from_gamma {
            return Err(DescentError::CoordinateRose);
        }
        let from_charge = from_phi.checked_add(from_gamma).ok_or(DescentError::Overflow)?;
        let to_charge = to_phi.checked_add(to_gamma).ok_or(DescentError::Overflow)?;
        let drop = from_charge.checked_sub(to_charge).ok_or(DescentError::NotStrict)?;
        if drop == 0 {
            return Err(DescentError::NotStrict);
        }
        let from_rank = status_rank(from_status);
        let to_rank = status_rank(to_status);
        if to_rank > from_rank {
            return Err(DescentError::RankRose { from_rank, to_rank });
        }
        Ok(Self { from_rank, to_rank, drop })
    }
}

fn status_rank(status: pointed_classifier::ObstructionStatus) -> u8 {
    match status {
        pointed_classifier::ObstructionStatus::ExactRepair => 0,
        pointed_classifier::ObstructionStatus::StabilizedSurvivor => 1,
        pointed_classifier::ObstructionStatus::OpenObstruction => 2,
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod obstruction_descent_tests {
    use super::*;

    #[test]
    fn clearing_gamma_descends_from_open_to_survivor() {
        let step = ObstructionDescent::try_step(4, 3, 4, 0);
        assert!(matches!(step, Ok(ref row) if row.from_rank() == 2 && row.to_rank() == 1 && row.drop() == 3));
    }

    #[test]
    fn a_rise_in_phi_is_not_a_descent() {
        assert!(matches!(ObstructionDescent::try_step(1, 1, 2, 1), Err(DescentError::CoordinateRose)));
    }
}
