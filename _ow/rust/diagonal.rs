// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l253__diagonal.rs bytes=3137 sha256=55794d17f7cffe5ae588b49601142372a80a4b75dc8ddfe53bdb89ec3c288666
//! # L253 — Cantor's Diagonal Argument
//!
//! The diagonal argument proves that |P(ℕ)| > |ℕ|:
//! Given any enumeration f: ℕ → P(ℕ), construct D = {n : n ∉ f(n)}.
//! Then D ≠ f(n) for all n: if n ∈ D then n ∉ f(n) then n ∈ D.
//!
//! This is the foundational method of Cantor's theorem, Gödel's
//! incompleteness, Turing's halting problem, and Tarski's undefinability.
//!
//! ## Tower bridges
//! ```text
//! down → L251 (ordinals: diagonal produces higher cardinalities)
//! up   → L264 (Gödel fixed point), L272 (halting problem), L267 (undefinability)
//! ```

/// The Cantor diagonal operator on bit sequences.
///
/// Given a function f: ℕ → {0,1}^ℕ (rows of a matrix),
/// produce D where D(n) = 1 - f(n)(n) (flip the diagonal).
pub fn diagonal(matrix: &[Vec<u8>]) -> Vec<u8> {
    matrix
        .iter()
        .enumerate()
        .map(|(i, row)| if i < row.len() { 1 - row[i] } else { 0 })
        .collect()
}

/// Verify that the diagonal differs from every row.
pub fn verify_diagonal(matrix: &[Vec<u8>], d: &[u8]) -> bool {
    matrix
        .iter()
        .enumerate()
        .all(|(i, row)| i >= d.len() || i >= row.len() || d[i] != row[i])
}

/// The diagonal argument as a proof of uncountability.
///
/// Returns the index where each row differs from the diagonal.
pub fn diagonal_witnesses(matrix: &[Vec<u8>]) -> Vec<usize> {
    let _d = diagonal(matrix);
    matrix.iter().enumerate().map(|(i, _row)| i).collect()
}

/// Apply the diagonal method to strings: given a list of strings,
/// construct a string that differs from each at position i.
pub fn diagonal_string(strings: &[&str]) -> String {
    strings
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let ch = s.chars().nth(i).unwrap_or('a');
            // Shift the character
            if ch == 'z' {
                'a'
            } else {
                (ch as u8 + 1) as char
            }
        })
        .collect()
}

/// The power set cardinality gap: |P(S)| = 2^|S| > |S|.
pub fn power_set_size(n: usize) -> u128 {
    if n >= 128 {
        return u128::MAX;
    }
    1u128 << n
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_diagonal_flips() {
        let matrix = vec![vec![0, 1, 0], vec![1, 1, 0], vec![0, 0, 1]];
        let d = diagonal(&matrix);
        assert_eq!(d, vec![1, 0, 0]); // Flipped diagonal
        assert!(verify_diagonal(&matrix, &d));
    }

    #[test]
    fn test_diagonal_differs_from_all_rows() {
        let matrix = vec![
            vec![1, 0, 0, 0],
            vec![0, 0, 1, 0],
            vec![0, 1, 1, 0],
            vec![1, 1, 0, 0],
        ];
        let d = diagonal(&matrix);
        for (i, row) in matrix.iter().enumerate() {
            assert_ne!(d[i], row[i], "Diagonal should differ at position {}", i);
        }
    }

    #[test]
    fn test_power_set_size() {
        assert_eq!(power_set_size(0), 1);
        assert_eq!(power_set_size(3), 8);
        assert_eq!(power_set_size(10), 1024);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l253__diagonal.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__diagonal.rs bytes=1941 sha256=ddb930e904b186482f915cf42480194034c894256435bf6942d4ddc2408a5284

pub fn diagonal(matrix: &[Vec<u8>]) -> Vec<u8> {
    matrix
        .iter()
        .enumerate()
        .map(|(i, row)| if i < row.len() { 1 - row[i] } else { 0 })
        .collect()
}

pub fn verify_diagonal(matrix: &[Vec<u8>], d: &[u8]) -> bool {
    matrix
        .iter()
        .enumerate()
        .all(|(i, row)| i >= d.len() || i >= row.len() || d[i] != row[i])
}

pub fn diagonal_witnesses(matrix: &[Vec<u8>]) -> Vec<usize> {
    let _d = diagonal(matrix);
    matrix.iter().enumerate().map(|(i, _row)| i).collect()
}

pub fn diagonal_string(strings: &[&str]) -> String {
    strings
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let ch = s.chars().nth(i).unwrap_or('a');
            if ch == 'z' {
                'a'
            } else {
                (ch as u8 + 1) as char
            }
        })
        .collect()
}

pub fn power_set_size(n: usize) -> u128 {
    if n >= 128 {
        return u128::MAX;
    }
    1u128 << n
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_diagonal_flips() {
        let matrix = vec![vec![0, 1, 0], vec![1, 1, 0], vec![0, 0, 1]];
        let d = diagonal(&matrix);
        assert_eq!(d, vec![1, 0, 0]); // Flipped diagonal
        assert!(verify_diagonal(&matrix, &d));
    }

    #[test]
    fn test_diagonal_differs_from_all_rows() {
        let matrix = vec![
            vec![1, 0, 0, 0],
            vec![0, 0, 1, 0],
            vec![0, 1, 1, 0],
            vec![1, 1, 0, 0],
        ];
        let d = diagonal(&matrix);
        for (i, row) in matrix.iter().enumerate() {
            assert_ne!(d[i], row[i], "Diagonal should differ at position {}", i);
        }
    }

    #[test]
    fn test_power_set_size() {
        assert_eq!(power_set_size(0), 1);
        assert_eq!(power_set_size(3), 8);
        assert_eq!(power_set_size(10), 1024);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__diagonal.rs
