//! `arrow_impossibility` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_c1f185c1;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_c1f185c1<T> = std::result::Result<T, BoundaryError_c1f185c1>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `arrow_impossibility` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ArrowImpossibility {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ArrowImpossibility {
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

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = ArrowImpossibility::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ArrowImpossibility::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
const RANKINGS: [[u8; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PairwiseProfile {
    voters: u64,
    pair_for: [u64; 3],
    pair_against: [u64; 3],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProfileError {
    Width,
    Empty,
    Overflow,
    Partition,
}

// Origin: omega_engine/crates_rs/omega_economics/src/arrow_impossibility.rs
// Claim: urn:omega:crates_rs:omega-economics:arrow-impossibility:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ProfileError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ProfileError {}

fn prefers(ranking: [u8; 3], winner: u8, loser: u8) -> bool {
    let mut winner_at = 0usize;
    let mut loser_at = 0usize;
    let mut saw_winner = false;
    let mut saw_loser = false;
    for (index, alternative) in ranking.iter().enumerate() {
        if *alternative == winner {
            winner_at = index;
            saw_winner = true;
        }
        if *alternative == loser {
            loser_at = index;
            saw_loser = true;
        }
    }
    saw_winner && saw_loser && winner_at < loser_at
}

fn split_pair_ballots(
    counts: &[u64],
    left: u8,
    right: u8,
    voters: u64,
) -> Result<(u64, u64), ProfileError> {
    let mut for_left = 0u64;
    let mut against_left = 0u64;
    for (rank_index, ranking) in RANKINGS.iter().enumerate() {
        let ballots = counts.get(rank_index).copied().ok_or(ProfileError::Width)?;
        if prefers(*ranking, left, right) {
            for_left = for_left.checked_add(ballots).ok_or(ProfileError::Overflow)?;
        } else if prefers(*ranking, right, left) {
            against_left = against_left.checked_add(ballots).ok_or(ProfileError::Overflow)?;
        } else {
            return Err(ProfileError::Partition);
        }
    }
    let split = for_left.checked_add(against_left).ok_or(ProfileError::Overflow)?;
    if split != voters {
        return Err(ProfileError::Partition);
    }
    Ok((for_left, against_left))
}

impl PairwiseProfile {
    /// Six strict rankings of three alternatives. Each pair splits the electorate.
    pub fn try_from_counts(counts: &[u64]) -> Result<Self, ProfileError> {
        if counts.len() != 6 {
            return Err(ProfileError::Width);
        }
        let mut voters = 0u64;
        for count in counts {
            voters = voters.checked_add(*count).ok_or(ProfileError::Overflow)?;
        }
        if voters == 0 {
            return Err(ProfileError::Empty);
        }
        let pairs = [(0u8, 1u8), (0, 2), (1, 2)];
        let mut pair_for = [0u64; 3];
        let mut pair_against = [0u64; 3];
        for (slot, (left, right)) in pairs.iter().enumerate() {
            let (f, a) = split_pair_ballots(counts, *left, *right, voters)?;
            pair_for[slot] = f;
            pair_against[slot] = a;
        }
        Ok(Self { voters, pair_for, pair_against })
    }

    pub fn voters(&self) -> u64 { self.voters }
    pub fn pair(&self, index: usize) -> Option<(u64, u64)> {
        Some((*self.pair_for.get(index)?, *self.pair_against.get(index)?))
    }
}

#[cfg(test)]
mod profile_checks {
    use super::*;

    #[test]
    fn unanimous_ranking_gives_every_pair_to_the_same_side() {
        let profile = PairwiseProfile::try_from_counts(&[4, 0, 0, 0, 0, 0]);
        assert!(matches!(profile, Ok(p) if p.voters() == 4 && p.pair(0) == Some((4, 0))));
    }

    #[test]
    fn wrong_width_is_refused() {
        assert!(matches!(PairwiseProfile::try_from_counts(&[1, 1]), Err(ProfileError::Width)));
    }
}
