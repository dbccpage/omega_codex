// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l261__goedel_numbering.rs bytes=3869 sha256=30dcfaa7d3a7522c8eec1c1be1b3877a62be3b234e543b35f45be689caf01d93
//! # L261 — Gödel Numbering
//!
//! Encoding formulas of arithmetic as natural numbers.
//! Each symbol gets a code, and sequences are encoded via
//! prime factorization: ⌜s₁s₂...sₙ⌝ = p₁^c(s₁) · p₂^c(s₂) · ... · pₙ^c(sₙ)
//!
//! ## Tower bridges
//! ```text
//! down → L005 (arithmetic: primes), L253 (diagonal: self-reference via encoding)
//! up   → L264 (fixed point lemma uses Gödel numbering), L265 (first incompleteness)
//! ```

use serde::{Deserialize, Serialize};

/// A symbol in the formal language.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Symbol {
    Zero,     // 0
    Succ,     // S
    Plus,     // +
    Times,    // ×
    Equals,   // =
    Not,      // ¬
    And,      // ∧
    Or,       // ∨
    Implies,  // →
    ForAll,   // ∀
    Exists,   // ∃
    LParen,   // (
    RParen,   // )
    Var(u32), // x₁, x₂, ...
}

impl Symbol {
    /// Gödel code for a symbol.
    pub fn code(&self) -> u64 {
        match self {
            Symbol::Zero => 1,
            Symbol::Succ => 3,
            Symbol::Plus => 5,
            Symbol::Times => 7,
            Symbol::Equals => 9,
            Symbol::Not => 11,
            Symbol::And => 13,
            Symbol::Or => 15,
            Symbol::Implies => 17,
            Symbol::ForAll => 19,
            Symbol::Exists => 21,
            Symbol::LParen => 23,
            Symbol::RParen => 25,
            Symbol::Var(n) => 27 + 2 * (*n as u64),
        }
    }
}

/// The first n primes (sufficient for encoding).
fn primes(n: usize) -> Vec<u64> {
    let mut ps = Vec::new();
    let mut candidate = 2u64;
    while ps.len() < n {
        if ps.iter().all(|&p| candidate % p != 0) {
            ps.push(candidate);
        }
        candidate += 1;
    }
    ps
}

/// Compute the Gödel number of a sequence of symbols.
///
/// ⌜s₁s₂...sₙ⌝ = p₁^c(s₁) · p₂^c(s₂) · ... · pₙ^c(sₙ)
///
/// Returns None if the number would overflow.
pub fn goedel_number(symbols: &[Symbol]) -> Option<u128> {
    let ps = primes(symbols.len());
    let mut result = 1u128;
    for (i, sym) in symbols.iter().enumerate() {
        let code = sym.code() as u128;
        // p_i^code — check for overflow
        let base = ps[i] as u128;
        let power = base.checked_pow(code as u32)?;
        result = result.checked_mul(power)?;
    }
    Some(result)
}

/// Compute ⌜⌜n⌝⌝ — the numeral for n in the formal language.
/// The numeral for n is S(S(...S(0)...)) with n applications of S.
pub fn numeral(n: u32) -> Vec<Symbol> {
    let mut result = vec![Symbol::Zero];
    for _ in 0..n {
        result.insert(0, Symbol::Succ);
        result.insert(1, Symbol::LParen);
        result.push(Symbol::RParen);
    }
    result
}

/// The length of the Gödel number (number of prime factors).
pub fn goedel_length(symbols: &[Symbol]) -> usize {
    symbols.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_symbol_codes_are_odd() {
        // All codes should be odd (so prime factorization is unique)
        let syms = [Symbol::Zero, Symbol::Succ, Symbol::Plus, Symbol::ForAll];
        for s in &syms {
            assert!(s.code() % 2 == 1);
        }
    }

    #[test]
    fn test_numeral() {
        let n0 = numeral(0);
        assert_eq!(n0, vec![Symbol::Zero]);
        let n1 = numeral(1);
        assert!(n1.contains(&Symbol::Succ));
    }

    #[test]
    fn test_goedel_number_exists() {
        // "0 = 0" → [Zero, Equals, Zero]
        let formula = vec![Symbol::Zero, Symbol::Equals, Symbol::Zero];
        let gn = goedel_number(&formula);
        assert!(gn.is_some());
        assert!(gn.unwrap() > 0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l261__goedel_numbering.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__goedel_numbering.rs bytes=2701 sha256=dc420a5eb9bb74bde19ebb6ffb444c0f9c1607c70fd545253c0ad9051d500871

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Symbol {
    Zero,     // 0
    Succ,     // S
    Plus,     // +
    Times,    // ×
    Equals,   // =
    Not,      // ¬
    And,      // ∧
    Or,       // ∨
    Implies,  // →
    ForAll,   // ∀
    Exists,   // ∃
    LParen,   // (
    RParen,   // )
    Var(u32), // x₁, x₂, ...
}

impl Symbol {
    pub fn code(&self) -> u64 {
        match self {
            Symbol::Zero => 1,
            Symbol::Succ => 3,
            Symbol::Plus => 5,
            Symbol::Times => 7,
            Symbol::Equals => 9,
            Symbol::Not => 11,
            Symbol::And => 13,
            Symbol::Or => 15,
            Symbol::Implies => 17,
            Symbol::ForAll => 19,
            Symbol::Exists => 21,
            Symbol::LParen => 23,
            Symbol::RParen => 25,
            Symbol::Var(n) => 27 + 2 * (*n as u64),
        }
    }
}

fn primes(n: usize) -> Vec<u64> {
    let mut ps = Vec::new();
    let mut candidate = 2u64;
    while ps.len() < n {
        if ps.iter().all(|&p| candidate % p != 0) {
            ps.push(candidate);
        }
        candidate += 1;
    }
    ps
}

pub fn goedel_number(symbols: &[Symbol]) -> Option<u128> {
    let ps = primes(symbols.len());
    let mut result = 1u128;
    for (i, sym) in symbols.iter().enumerate() {
        let code = sym.code() as u128;
        let base = ps[i] as u128;
        let power = base.checked_pow(code as u32)?;
        result = result.checked_mul(power)?;
    }
    Some(result)
}

pub fn numeral(n: u32) -> Vec<Symbol> {
    let mut result = vec![Symbol::Zero];
    for _ in 0..n {
        result.insert(0, Symbol::Succ);
        result.insert(1, Symbol::LParen);
        result.push(Symbol::RParen);
    }
    result
}

pub fn goedel_length(symbols: &[Symbol]) -> usize {
    symbols.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_symbol_codes_are_odd() {
        let syms = [Symbol::Zero, Symbol::Succ, Symbol::Plus, Symbol::ForAll];
        for s in &syms {
            assert!(s.code() % 2 == 1);
        }
    }

    #[test]
    fn test_numeral() {
        let n0 = numeral(0);
        assert_eq!(n0, vec![Symbol::Zero]);
        let n1 = numeral(1);
        assert!(n1.contains(&Symbol::Succ));
    }

    #[test]
    fn test_goedel_number_exists() {
        let formula = vec![Symbol::Zero, Symbol::Equals, Symbol::Zero];
        let gn = goedel_number(&formula);
        assert!(gn.is_some());
        assert!(gn.unwrap() > 0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__goedel_numbering.rs
