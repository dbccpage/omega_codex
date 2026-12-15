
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
