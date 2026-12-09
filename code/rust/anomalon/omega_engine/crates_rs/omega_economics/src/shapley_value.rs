//! `shapley_value` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_11cee3bd;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_11cee3bd<T> = std::result::Result<T, BoundaryError_11cee3bd>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `shapley_value` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ShapleyValue {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ShapleyValue {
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

// Origin: omega_engine/crates_rs/omega_economics/src/shapley_value.rs
// Claim: urn:omega:crates_rs:omega-economics:shapley-value:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = ShapleyValue::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ShapleyValue::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Exact integer Shapley weights: `n! φ_i` for a cooperative game on at most ten players.
///
/// `worth[mask]` is the integer worth of the coalition whose bit `i` means player `i`.
/// Efficiency is checked, not assumed: the weights sum to `n! (v(N) - v(∅))`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExactShapleyWeights {
    players: usize,
    factorial: i128,
    scaled_weights: Vec<i128>,
    scaled_gap: i128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ShapleyWeightError {
    NotAPowerOfTwo,
    PlayerBound,
    Overflow,
    Efficiency,
}

impl std::fmt::Display for ShapleyWeightError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotAPowerOfTwo => write!(f, "worth length must be 2^n"),
            Self::PlayerBound => write!(f, "player count must be in 1..=10"),
            Self::Overflow => write!(f, "checked arithmetic overflow"),
            Self::Efficiency => write!(f, "Shapley weights missed n! (v(N)-v(empty))"),
        }
    }
}

impl std::error::Error for ShapleyWeightError {}

fn marginal_shapley_term(
    players: usize,
    mask: usize,
    bit: usize,
    worth: &[i128],
) -> Result<i128, ShapleyWeightError> {
    let coeff = subset_weight(players, mask.count_ones() as usize)?;
    let joined = worth.get(mask | bit).ok_or(ShapleyWeightError::NotAPowerOfTwo)?;
    let alone = worth.get(mask).ok_or(ShapleyWeightError::NotAPowerOfTwo)?;
    let delta = joined.checked_sub(*alone).ok_or(ShapleyWeightError::Overflow)?;
    coeff.checked_mul(delta).ok_or(ShapleyWeightError::Overflow)
}

fn player_shapley_weight(
    player: usize,
    players: usize,
    worth: &[i128],
) -> Result<i128, ShapleyWeightError> {
    let bit = 1usize << player;
    let mut acc = 0i128;
    for mask in 0..(1usize << players) {
        if mask & bit == 0 {
            let term = marginal_shapley_term(players, mask, bit, worth)?;
            acc = acc.checked_add(term).ok_or(ShapleyWeightError::Overflow)?;
        }
    }
    Ok(acc)
}

fn sum_shapley_weights(weights: &[i128]) -> Result<i128, ShapleyWeightError> {
    let mut sum = 0i128;
    for weight in weights {
        sum = sum.checked_add(*weight).ok_or(ShapleyWeightError::Overflow)?;
    }
    Ok(sum)
}

fn validate_worth_players(worth: &[i128]) -> Result<usize, ShapleyWeightError> {
    if worth.is_empty() || !worth.len().is_power_of_two() {
        return Err(ShapleyWeightError::NotAPowerOfTwo);
    }
    let players = worth.len().trailing_zeros() as usize;
    if players == 0 || players > 10 {
        return Err(ShapleyWeightError::PlayerBound);
    }
    Ok(players)
}

fn check_shapley_efficiency(
    worth: &[i128],
    players: usize,
    fact: i128,
    scaled_weights: &[i128],
) -> Result<i128, ShapleyWeightError> {
    let empty_v = *worth.first().ok_or(ShapleyWeightError::NotAPowerOfTwo)?;
    let grand = *worth.get((1usize << players) - 1).ok_or(ShapleyWeightError::NotAPowerOfTwo)?;
    let sum = sum_shapley_weights(scaled_weights)?;
    let gap = grand.checked_sub(empty_v).ok_or(ShapleyWeightError::Overflow)?;
    let scaled_gap = fact.checked_mul(gap).ok_or(ShapleyWeightError::Overflow)?;
    if sum != scaled_gap {
        return Err(ShapleyWeightError::Efficiency);
    }
    Ok(scaled_gap)
}

impl ExactShapleyWeights {
    pub fn from_worth(worth: &[i128]) -> Result<Self, ShapleyWeightError> {
        let players = validate_worth_players(worth)?;
        let fact = factorial_i128(players)?;
        let mut scaled_weights = Vec::with_capacity(players);
        for player in 0..players {
            scaled_weights.push(player_shapley_weight(player, players, worth)?);
        }
        let scaled_gap = check_shapley_efficiency(worth, players, fact, &scaled_weights)?;
        Ok(Self {
            players,
            factorial: fact,
            scaled_weights,
            scaled_gap,
        })
    }

    pub fn players(&self) -> usize {
        self.players
    }

    pub fn factorial(&self) -> i128 {
        self.factorial
    }

    pub fn scaled_weights(&self) -> &[i128] {
        &self.scaled_weights
    }

    pub fn scaled_gap(&self) -> i128 {
        self.scaled_gap
    }
}

fn factorial_i128(n: usize) -> Result<i128, ShapleyWeightError> {
    let mut acc = 1i128;
    for k in 2..=n {
        let factor = i128::try_from(k).map_err(|_| ShapleyWeightError::Overflow)?;
        acc = acc.checked_mul(factor).ok_or(ShapleyWeightError::Overflow)?;
    }
    Ok(acc)
}

fn subset_weight(players: usize, subset_size: usize) -> Result<i128, ShapleyWeightError> {
    if subset_size >= players {
        return Err(ShapleyWeightError::PlayerBound);
    }
    let left = factorial_i128(subset_size)?;
    let right = factorial_i128(players - subset_size - 1)?;
    left.checked_mul(right).ok_or(ShapleyWeightError::Overflow)
}

#[cfg(test)]
mod exact_shapley_tests {
    use super::*;

    #[test]
    fn three_player_majority_is_symmetric_and_efficient() {
        let worth = [0, 0, 0, 1, 0, 1, 1, 1];
        let weights = ExactShapleyWeights::from_worth(&worth).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(weights.players(), 3);
        assert_eq!(weights.factorial(), 6);
        assert_eq!(weights.scaled_weights(), &[2, 2, 2]);
        assert_eq!(weights.scaled_gap(), 6);
    }

    #[test]
    fn glove_game_splits_the_grand_coalition() {
        let weights = ExactShapleyWeights::from_worth(&[0, 0, 0, 1]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(weights.scaled_weights(), &[1, 1]);
        assert_eq!(weights.scaled_gap(), 2);
    }

    #[test]
    fn refuses_a_non_power_of_two_carrier() {
        assert_eq!(
            ExactShapleyWeights::from_worth(&[0, 1, 2]),
            Err(ShapleyWeightError::NotAPowerOfTwo)
        );
    }
}
