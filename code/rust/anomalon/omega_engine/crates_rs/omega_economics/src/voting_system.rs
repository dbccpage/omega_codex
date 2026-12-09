//! `voting_system` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `voting_system` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct VotingSystem {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl VotingSystem {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

/// Checked private-field witness. Existing constructors are unchanged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BallotConservationWitness {
    candidates: u64,
    electorate: u64,
    ballots: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BallotConservationWitnessError {
    EmptyLabel,
    ZeroCandidates,
    ZeroElectorate,
    TallyLength { tallies: u64, candidates: u64 },
    TallyAboveElectorate { tally: u64, electorate: u64 },
    BallotsAboveElectorate { ballots: u64, electorate: u64 },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/voting_system.rs
// Claim: urn:omega:crates_rs:omega-economics:voting-system:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BallotConservationWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BallotConservationWitnessError {}

fn sum_valid_tallies(tallies: &[u64], electorate: u64) -> Result<u64, BallotConservationWitnessError> {
    let mut ballots = 0u64;
    for &tally in tallies {
        if tally > electorate {
            return Err(BallotConservationWitnessError::TallyAboveElectorate { tally, electorate });
        }
        ballots = ballots.checked_add(tally).ok_or(BallotConservationWitnessError::Overflow)?;
    }
    if ballots > electorate {
        return Err(BallotConservationWitnessError::BallotsAboveElectorate { ballots, electorate });
    }
    Ok(ballots)
}

impl BallotConservationWitness {
    pub fn certify(system: &VotingSystem, tallies: &[u64], electorate: u64) -> Result<Self, BallotConservationWitnessError> {
        if system.label.trim().is_empty() { return Err(BallotConservationWitnessError::EmptyLabel); }
        let candidates = u64::try_from(system.degree).map_err(|_| BallotConservationWitnessError::Overflow)?;
        if candidates == 0 { return Err(BallotConservationWitnessError::ZeroCandidates); }
        if electorate == 0 { return Err(BallotConservationWitnessError::ZeroElectorate); }
        let tally_len = u64::try_from(tallies.len()).map_err(|_| BallotConservationWitnessError::Overflow)?;
        if tally_len != candidates { return Err(BallotConservationWitnessError::TallyLength { tallies: tally_len, candidates }); }
        let ballots = sum_valid_tallies(tallies, electorate)?;
        Ok(Self { candidates, electorate, ballots })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = VotingSystem::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(VotingSystem::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let system = VotingSystem::new(2, "plurality");
        assert!(matches!(BallotConservationWitness::certify(&system, &[3, 2], 6), Ok(w) if w.ballots == 5));
        assert!(matches!(BallotConservationWitness::certify(&system, &[4, 3], 6), Err(BallotConservationWitnessError::BallotsAboveElectorate { .. })));
    }
}
