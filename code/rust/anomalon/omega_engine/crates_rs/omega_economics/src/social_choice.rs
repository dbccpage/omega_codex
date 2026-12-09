//! `social_choice` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_2d333c6f;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_2d333c6f<T> = std::result::Result<T, BoundaryError_2d333c6f>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `social_choice` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SocialChoice {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl SocialChoice {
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
        let x = SocialChoice::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(SocialChoice::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Refusal from a finite Copeland count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BallotError {
    /// Candidate count is zero or above 16.
    CandidateCount { n: u32 },
    /// A ballot is not a permutation of `0..n`.
    NotPermutation { ballot: usize },
    /// A pairwise tally overflowed.
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/social_choice.rs
// Claim: urn:omega:crates_rs:omega-economics:social-choice:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BallotError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BallotError {}

/// Copeland scores and the Condorcet winner when one candidate beats every rival.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CopelandCount {
    scores: Vec<u32>,
    condorcet: Option<usize>,
}

fn validate_ballot_permutation(
    ballot: &[u8],
    width: usize,
    ballot_index: usize,
) -> Result<(), BallotError> {
    if ballot.len() != width {
        return Err(BallotError::NotPermutation { ballot: ballot_index });
    }
    let mut seen = vec![false; width];
    for &candidate in ballot {
        let idx = candidate as usize;
        let slot = seen.get_mut(idx).ok_or(BallotError::NotPermutation { ballot: ballot_index })?;
        if *slot {
            return Err(BallotError::NotPermutation { ballot: ballot_index });
        }
        *slot = true;
    }
    Ok(())
}

fn record_ballot_wins(
    ballot: &[u8],
    width: usize,
    ballot_index: usize,
    wins: &mut [Vec<u32>],
) -> Result<(), BallotError> {
    validate_ballot_permutation(ballot, width, ballot_index)?;
    for (earlier, &w_raw) in ballot.iter().enumerate() {
        for &l_raw in ballot.iter().skip(earlier + 1) {
            let cell = wins
                .get_mut(w_raw as usize)
                .and_then(|row| row.get_mut(l_raw as usize))
                .ok_or(BallotError::Overflow)?;
            *cell = cell.checked_add(1).ok_or(BallotError::Overflow)?;
        }
    }
    Ok(())
}

fn candidate_copeland_score(
    i: usize,
    width: usize,
    wins: &[Vec<u32>],
) -> Result<u32, BallotError> {
    let mut score = 0u32;
    for j in 0..width {
        if i == j {
            continue;
        }
        let ij = wins.get(i).and_then(|row| row.get(j)).copied().ok_or(BallotError::Overflow)?;
        let ji = wins.get(j).and_then(|row| row.get(i)).copied().ok_or(BallotError::Overflow)?;
        if ij > ji {
            score = score.checked_add(1).ok_or(BallotError::Overflow)?;
        }
    }
    Ok(score)
}

impl CopelandCount {
    /// `ballots[k]` lists candidates from most preferred to least preferred.
    pub fn try_from_rankings(n: u32, ballots: &[Vec<u8>]) -> Result<Self, BallotError> {
        if n == 0 || n > 16 {
            return Err(BallotError::CandidateCount { n });
        }
        let width = n as usize;
        let mut wins = vec![vec![0u32; width]; width];
        for (ballot_index, ballot) in ballots.iter().enumerate() {
            record_ballot_wins(ballot, width, ballot_index, &mut wins)?;
        }
        let mut scores = Vec::with_capacity(width);
        for i in 0..width {
            scores.push(candidate_copeland_score(i, width, &wins)?);
        }
        let target = n - 1;
        let condorcet = scores.iter().position(|&score| score == target);
        Ok(Self { scores, condorcet })
    }

    /// Number of rivals each candidate strictly beats.
    pub fn scores(&self) -> &[u32] {
        &self.scores
    }

    /// Candidate who beats every other candidate, if one exists.
    pub fn condorcet(&self) -> Option<usize> {
        self.condorcet
    }
}

#[cfg(test)]
mod copeland_tests {
    use super::*;

    #[test]
    fn a_linear_ballot_elects_its_first_candidate() {
        let count = CopelandCount::try_from_rankings(3, &[vec![0, 1, 2]]);
        assert!(matches!(
            count,
            Ok(ref c) if c.scores() == [2, 1, 0] && c.condorcet() == Some(0)
        ));
    }

    #[test]
    fn a_repeated_candidate_is_refused() {
        let err = CopelandCount::try_from_rankings(2, &[vec![0, 0]]);
        assert!(matches!(err, Err(BallotError::NotPermutation { .. })));
    }
}
