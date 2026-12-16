// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l272__halting.rs bytes=2962 sha256=ca584ff4c402f72fdb9aa537942274da8b5cafc9ec0050b29dbddbbbd9a089de
//! # L272 — The Halting Problem
//!
//! The halting problem is undecidable (Turing, 1936):
//! There is no Turing machine H that, given ⟨M, x⟩, correctly decides
//! whether M halts on input x for all M and x.
//!
//! Proof: By Cantor's diagonal argument (L253).
//! Assume H exists. Construct D: on input ⟨M⟩,
//! run H(⟨M⟩, ⟨M⟩); if H says "halts", loop; if "doesn't halt", halt.
//! Then D(⟨D⟩) halts ⟺ D(⟨D⟩) doesn't halt. Contradiction.
//!
//! ## Tower bridges
//! ```text
//! down → L253 (Cantor diagonal: the proof method)
//! down → L271 (Turing machines: the computational model)
//! up   → L274 (Rice's theorem), L275 (Kolmogorov complexity)
//! ```

use serde::{Deserialize, Serialize};

/// The result of a halting oracle query.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum HaltingResult {
    Halts { steps: usize },
    Loops,
    Undecidable,
}

/// A bounded halting checker: run for at most max_steps.
///
/// This is the only decidable approximation of the halting problem:
/// we can detect halting within a bound, but never prove non-halting.
pub fn bounded_halt_check(
    run_fn: impl Fn(usize) -> bool, // returns true if halted by step n
    max_steps: usize,
) -> HaltingResult {
    for step in 0..max_steps {
        if run_fn(step) {
            return HaltingResult::Halts { steps: step };
        }
    }
    HaltingResult::Undecidable // We can't say "loops" — only timeout
}

/// The diagonal argument applied to the halting problem.
///
/// Given a list of programs (as functions ℕ → bool indicating halting),
/// construct the diagonal program that differs from each.
pub fn halting_diagonal(programs: &[Vec<bool>]) -> Vec<bool> {
    programs
        .iter()
        .enumerate()
        .map(|(i, prog)| if i < prog.len() { !prog[i] } else { true })
        .collect()
}

/// Kolmogorov's criterion: a lower bound on when undecidability kicks in.
///
/// For a theory T of complexity c(T), the halting problem is decidable
/// for programs of length ≤ c(T) but undecidable in general.
pub fn decidability_threshold(theory_complexity: usize) -> usize {
    theory_complexity
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bounded_halt_yes() {
        let result = bounded_halt_check(|step| step >= 5, 100);
        assert_eq!(result, HaltingResult::Halts { steps: 5 });
    }

    #[test]
    fn test_bounded_halt_timeout() {
        let result = bounded_halt_check(|_| false, 100);
        assert_eq!(result, HaltingResult::Undecidable);
    }

    #[test]
    fn test_halting_diagonal() {
        let programs = vec![
            vec![true, false, true],
            vec![false, true, false],
            vec![true, true, false],
        ];
        let d = halting_diagonal(&programs);
        assert_eq!(d, vec![false, false, true]);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l272__halting.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__halting.rs bytes=1579 sha256=4bac3692f7a4915f50a850433667511a2c99e660fb31473ddb0a891bfa436b30

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum HaltingResult {
    Halts { steps: usize },
    Loops,
    Undecidable,
}

pub fn bounded_halt_check(
    run_fn: impl Fn(usize) -> bool, // returns true if halted by step n
    max_steps: usize,
) -> HaltingResult {
    for step in 0..max_steps {
        if run_fn(step) {
            return HaltingResult::Halts { steps: step };
        }
    }
    HaltingResult::Undecidable // We can't say "loops" — only timeout
}

pub fn halting_diagonal(programs: &[Vec<bool>]) -> Vec<bool> {
    programs
        .iter()
        .enumerate()
        .map(|(i, prog)| if i < prog.len() { !prog[i] } else { true })
        .collect()
}

pub fn decidability_threshold(theory_complexity: usize) -> usize {
    theory_complexity
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bounded_halt_yes() {
        let result = bounded_halt_check(|step| step >= 5, 100);
        assert_eq!(result, HaltingResult::Halts { steps: 5 });
    }

    #[test]
    fn test_bounded_halt_timeout() {
        let result = bounded_halt_check(|_| false, 100);
        assert_eq!(result, HaltingResult::Undecidable);
    }

    #[test]
    fn test_halting_diagonal() {
        let programs = vec![
            vec![true, false, true],
            vec![false, true, false],
            vec![true, true, false],
        ];
        let d = halting_diagonal(&programs);
        assert_eq!(d, vec![false, false, true]);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__halting.rs
