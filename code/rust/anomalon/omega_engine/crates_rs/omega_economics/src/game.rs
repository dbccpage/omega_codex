//! `game` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_62df0349;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_62df0349<T> = std::result::Result<T, BoundaryError_62df0349>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `game` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Game {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Game {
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
        let x = Game::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Game::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MinimaxError {
    Shape,
    Weight,
    NotValue,
    RowInsecure { row: usize },
    ColumnInsecure { column: usize },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/game.rs
// Claim: urn:omega:crates_rs:omega-economics:game:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for MinimaxError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for MinimaxError {}

/// Exact mixed-strategy value certificate for a finite zero-sum integer game.
/// Carrier degree is the number of rows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ZeroSumValue {
    rows: usize,
    columns: usize,
    value_numer: i64,
    value_denom: u64,
}

fn validate_minimax_shape(
    rows: usize,
    columns: usize,
    payoff_len: usize,
    row_weights: &[u32],
    column_weights: &[u32],
    value_denom: u64,
) -> Result<(), MinimaxError> {
    if rows == 0 || columns == 0 || value_denom == 0 {
        return Err(MinimaxError::Shape);
    }
    if row_weights.len() != rows || column_weights.len() != columns {
        return Err(MinimaxError::Shape);
    }
    let cells = rows.checked_mul(columns).ok_or(MinimaxError::Overflow)?;
    if payoff_len != cells {
        return Err(MinimaxError::Shape);
    }
    Ok(())
}

fn sum_positive_weights(weights: &[u32]) -> Result<u64, MinimaxError> {
    let mut sum = 0u64;
    for &weight in weights {
        if weight == 0 {
            return Err(MinimaxError::Weight);
        }
        sum = sum.checked_add(u64::from(weight)).ok_or(MinimaxError::Overflow)?;
    }
    Ok(sum)
}

fn cell_weighted_payoff(
    payoff: &[i64],
    columns: usize,
    row: usize,
    column: usize,
    row_weights: &[u32],
    column_weights: &[u32],
) -> Result<i128, MinimaxError> {
    let entry = i128::from(*payoff.get(row * columns + column).ok_or(MinimaxError::Shape)?);
    let rw = i128::from(*row_weights.get(row).ok_or(MinimaxError::Shape)?);
    let cw = i128::from(*column_weights.get(column).ok_or(MinimaxError::Shape)?);
    let weight = rw.checked_mul(cw).ok_or(MinimaxError::Overflow)?;
    entry.checked_mul(weight).ok_or(MinimaxError::Overflow)
}

fn check_expected_value(
    rows: usize,
    columns: usize,
    payoff: &[i64],
    row_weights: &[u32],
    column_weights: &[u32],
    row_mass: u64,
    column_mass: u64,
    value_numer: i64,
    value_denom: u64,
) -> Result<(), MinimaxError> {
    let mut expected = 0i128;
    for row in 0..rows {
        for column in 0..columns {
            let term = cell_weighted_payoff(payoff, columns, row, column, row_weights, column_weights)?;
            expected = expected.checked_add(term).ok_or(MinimaxError::Overflow)?;
        }
    }
    let mass = i128::from(row_mass).checked_mul(i128::from(column_mass)).ok_or(MinimaxError::Overflow)?;
    let left = expected.checked_mul(i128::from(value_denom)).ok_or(MinimaxError::Overflow)?;
    let right = i128::from(value_numer).checked_mul(mass).ok_or(MinimaxError::Overflow)?;
    if left != right {
        return Err(MinimaxError::NotValue);
    }
    Ok(())
}

fn column_weighted_sum(
    rows: usize,
    columns: usize,
    column: usize,
    payoff: &[i64],
    row_weights: &[u32],
) -> Result<i128, MinimaxError> {
    let mut acc = 0i128;
    for row in 0..rows {
        let entry = i128::from(*payoff.get(row * columns + column).ok_or(MinimaxError::Shape)?);
        let rw = i128::from(*row_weights.get(row).ok_or(MinimaxError::Shape)?);
        let term = entry.checked_mul(rw).ok_or(MinimaxError::Overflow)?;
        acc = acc.checked_add(term).ok_or(MinimaxError::Overflow)?;
    }
    Ok(acc)
}

fn check_columns_secure(
    rows: usize,
    columns: usize,
    payoff: &[i64],
    row_weights: &[u32],
    row_mass: u64,
    value_numer: i64,
    value_denom: u64,
) -> Result<(), MinimaxError> {
    let floor = i128::from(value_numer).checked_mul(i128::from(row_mass)).ok_or(MinimaxError::Overflow)?;
    for column in 0..columns {
        let acc = column_weighted_sum(rows, columns, column, payoff, row_weights)?;
        let secured = acc.checked_mul(i128::from(value_denom)).ok_or(MinimaxError::Overflow)?;
        if secured < floor {
            return Err(MinimaxError::ColumnInsecure { column });
        }
    }
    Ok(())
}

fn row_weighted_sum(
    columns: usize,
    row: usize,
    payoff: &[i64],
    column_weights: &[u32],
) -> Result<i128, MinimaxError> {
    let mut acc = 0i128;
    for column in 0..columns {
        let entry = i128::from(*payoff.get(row * columns + column).ok_or(MinimaxError::Shape)?);
        let cw = i128::from(*column_weights.get(column).ok_or(MinimaxError::Shape)?);
        let term = entry.checked_mul(cw).ok_or(MinimaxError::Overflow)?;
        acc = acc.checked_add(term).ok_or(MinimaxError::Overflow)?;
    }
    Ok(acc)
}

fn check_rows_secure(
    rows: usize,
    columns: usize,
    payoff: &[i64],
    column_weights: &[u32],
    column_mass: u64,
    value_numer: i64,
    value_denom: u64,
) -> Result<(), MinimaxError> {
    let ceiling = i128::from(value_numer).checked_mul(i128::from(column_mass)).ok_or(MinimaxError::Overflow)?;
    for row in 0..rows {
        let acc = row_weighted_sum(columns, row, payoff, column_weights)?;
        let exposed = acc.checked_mul(i128::from(value_denom)).ok_or(MinimaxError::Overflow)?;
        if exposed > ceiling {
            return Err(MinimaxError::RowInsecure { row });
        }
    }
    Ok(())
}

impl ZeroSumValue {
    pub fn try_certify(
        carrier: &Game,
        columns: usize,
        payoff: &[i64],
        row_weights: &[u32],
        column_weights: &[u32],
        value_numer: i64,
        value_denom: u64,
    ) -> Result<Self, MinimaxError> {
        let rows = carrier.degree;
        validate_minimax_shape(rows, columns, payoff.len(), row_weights, column_weights, value_denom)?;
        let row_mass = sum_positive_weights(row_weights)?;
        let column_mass = sum_positive_weights(column_weights)?;
        check_expected_value(rows, columns, payoff, row_weights, column_weights, row_mass, column_mass, value_numer, value_denom)?;
        check_columns_secure(rows, columns, payoff, row_weights, row_mass, value_numer, value_denom)?;
        check_rows_secure(rows, columns, payoff, column_weights, column_mass, value_numer, value_denom)?;
        Ok(Self { rows, columns, value_numer, value_denom })
    }

    pub fn rows(&self) -> usize { self.rows }
    pub fn columns(&self) -> usize { self.columns }
    pub fn value_numer(&self) -> i64 { self.value_numer }
    pub fn value_denom(&self) -> u64 { self.value_denom }
}

#[cfg(test)]
mod minimax_tests {
    use super::*;

    #[test]
    fn matching_pennies_has_value_zero() {
        let carrier = Game::new(2, "pennies");
        let value = ZeroSumValue::try_certify(&carrier, 2, &[1, -1, -1, 1], &[1, 1], &[1, 1], 0, 1);
        assert!(matches!(value, Ok(ref value) if value.value_numer() == 0 && value.columns() == 2));
    }

    #[test]
    fn a_false_value_is_refused() {
        let carrier = Game::new(2, "pennies");
        let value = ZeroSumValue::try_certify(&carrier, 2, &[1, -1, -1, 1], &[1, 1], &[1, 1], 1, 1);
        assert!(matches!(value, Err(MinimaxError::NotValue)));
    }
}
