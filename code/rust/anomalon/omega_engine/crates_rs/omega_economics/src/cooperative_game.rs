//! `cooperative_game` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_173ce05d;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_173ce05d<T> = std::result::Result<T, BoundaryError_173ce05d>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `cooperative_game` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CooperativeGame {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl CooperativeGame {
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
        let x = CooperativeGame::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(CooperativeGame::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Refusal from an exact Shapley allocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ShapleyError {
    /// Player count is zero or above the exact factorial bound of 8.
    TooManyPlayers { n: u32 },
    /// Characteristic vector length is not `2^n`.
    Length { got: usize, expected: usize },
    /// Checked arithmetic overflowed.
    Overflow,
    /// Sum of unnormalized shares missed `(v(N) - v(∅)) * n!`.
    EfficiencyFailed { got: i128, expected: i128 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/cooperative_game.rs
// Claim: urn:omega:crates_rs:omega-economics:cooperative-game:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ShapleyError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ShapleyError {}

/// Shapley shares as integer numerators over the common denominator `n!`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShapleyValue {
    numerators: Vec<i128>,
    denominator: i128,
}

fn factorial_i128(n: u32) -> Result<i128, ShapleyError> {
    let mut acc = 1i128;
    for k in 1..=n {
        acc = acc.checked_mul(i128::from(k)).ok_or(ShapleyError::Overflow)?;
    }
    Ok(acc)
}

fn worth_at(v: &[i64], index: usize, states: usize) -> Result<i128, ShapleyError> {
    v.get(index)
        .copied()
        .map(i128::from)
        .ok_or(ShapleyError::Length {
            got: v.len(),
            expected: states,
        })
}

fn marginal_coalition_term(
    n: u32,
    states: usize,
    coalition: u32,
    bit: u32,
    v: &[i64],
) -> Result<i128, ShapleyError> {
    let size = coalition.count_ones();
    let weight = factorial_i128(size)?
        .checked_mul(factorial_i128(n - size - 1)?)
        .ok_or(ShapleyError::Overflow)?;
    let without = worth_at(v, coalition as usize, states)?;
    let with = worth_at(v, (coalition | bit) as usize, states)?;
    let marginal = with.checked_sub(without).ok_or(ShapleyError::Overflow)?;
    weight.checked_mul(marginal).ok_or(ShapleyError::Overflow)
}

fn compute_player_numerator(
    n: u32,
    states: usize,
    player: u32,
    v: &[i64],
) -> Result<i128, ShapleyError> {
    let bit = 1u32 << player;
    let mut acc = 0i128;
    for mask in 0..states {
        let coalition = mask as u32;
        if coalition & bit == 0 {
            let term = marginal_coalition_term(n, states, coalition, bit, v)?;
            acc = acc.checked_add(term).ok_or(ShapleyError::Overflow)?;
        }
    }
    Ok(acc)
}

fn verify_shapley_efficiency(
    numerators: &[i128],
    v: &[i64],
    states: usize,
    denominator: i128,
) -> Result<(), ShapleyError> {
    let mut sum = 0i128;
    for numerator in numerators {
        sum = sum.checked_add(*numerator).ok_or(ShapleyError::Overflow)?;
    }
    let empty = worth_at(v, 0, states)?;
    let grand = worth_at(v, states - 1, states)?;
    let span = grand.checked_sub(empty).ok_or(ShapleyError::Overflow)?;
    let expected = span.checked_mul(denominator).ok_or(ShapleyError::Overflow)?;
    if sum != expected {
        return Err(ShapleyError::EfficiencyFailed { got: sum, expected });
    }
    Ok(())
}

impl ShapleyValue {
    /// Exact Shapley value of an `n`-player game, `n <= 8`.
    ///
    /// `v[mask]` is the worth of the coalition whose bitset is `mask`.
    pub fn try_from_characteristic(n: u32, v: &[i64]) -> Result<Self, ShapleyError> {
        if n == 0 || n > 8 {
            return Err(ShapleyError::TooManyPlayers { n });
        }
        let states = 1usize << n;
        if v.len() != states {
            return Err(ShapleyError::Length {
                got: v.len(),
                expected: states,
            });
        }
        let denominator = factorial_i128(n)?;
        let mut numerators = Vec::with_capacity(n as usize);
        for player in 0..n {
            numerators.push(compute_player_numerator(n, states, player, v)?);
        }
        verify_shapley_efficiency(&numerators, v, states, denominator)?;
        Ok(Self {
            numerators,
            denominator,
        })
    }

    /// Unnormalized Shapley numerator of `player`, if that player exists.
    pub fn numerator(&self, player: usize) -> Option<i128> {
        self.numerators.get(player).copied()
    }

    /// Common denominator `n!`.
    pub fn denominator(&self) -> i128 {
        self.denominator
    }
}

#[cfg(test)]
mod shapley_tests {
    use super::*;

    #[test]
    fn two_player_shares_sum_to_the_grand_coalition() {
        let value = ShapleyValue::try_from_characteristic(2, &[0, 1, 2, 4]);
        assert!(matches!(
            value,
            Ok(ref shares)
                if shares.numerator(0) == Some(3)
                    && shares.numerator(1) == Some(5)
                    && shares.denominator() == 2
        ));
    }

    #[test]
    fn a_short_characteristic_vector_is_refused() {
        let err = ShapleyValue::try_from_characteristic(2, &[0]);
        assert!(matches!(err, Err(ShapleyError::Length { .. })));
    }
}
