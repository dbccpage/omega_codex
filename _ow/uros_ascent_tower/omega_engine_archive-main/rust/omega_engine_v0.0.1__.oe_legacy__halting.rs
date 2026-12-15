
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
