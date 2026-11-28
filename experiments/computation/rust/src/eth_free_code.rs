// Valid-word replay of the width-independent ETH encoding. The suffix belongs to the caller.
#[cfg(test)]
mod tests {
    type Formula = Vec<Vec<usize>>; // Literal slots are numbered 1 through 2n.

    fn width(n: usize) -> usize {
        (2 * n).checked_ilog2().unwrap_or(0) as usize + 1
    }

    fn encode(n: usize, formula: &Formula) -> Vec<bool> {
        let mut word = vec![true; n];
        word.push(false);
        for clause in formula {
            word.push(true);
            for &slot in clause {
                assert!((1..=2 * n).contains(&slot));
                word.push(true);
                word.extend((0..width(n)).map(|j| (slot >> j) & 1 != 0));
            }
            word.push(false);
        }
        word.push(false);
        word
    }

    fn decode(mut word: &[bool]) -> Option<(usize, Formula, &[bool])> {
        let n = word.iter().position(|&bit| !bit)?;
        word = &word[n + 1..];
        let mut formula = Vec::new();
        loop {
            let (&clause_mark, rest) = word.split_first()?;
            word = rest;
            if !clause_mark {
                return Some((n, formula, rest));
            }
            let mut clause = Vec::new();
            loop {
                let (&literal_mark, rest) = word.split_first()?;
                word = rest;
                if !literal_mark {
                    break;
                }
                let digits = word.get(..width(n))?;
                let slot = digits
                    .iter()
                    .enumerate()
                    .fold(0, |v, (j, &bit)| v | (usize::from(bit) << j));
                if !(1..=2 * n).contains(&slot) {
                    return None;
                }
                clause.push(slot);
                word = &word[digits.len()..];
            }
            formula.push(clause);
        }
    }

    fn satisfiable(n: usize, formula: &Formula) -> bool {
        (0..1_usize << n).any(|assignment| {
            formula.iter().all(|clause| {
                clause.iter().any(|&slot| {
                    let variable = (slot - 1) / 2;
                    (assignment >> variable & 1 == 1) == (slot % 2 == 0)
                })
            })
        })
    }

    #[test]
    fn every_small_valid_code_ends_before_its_random_suffix() {
        let mut checked = 0;
        for n in 0..=2 {
            let mut clauses = vec![vec![]];
            for a in 1..=2 * n {
                clauses.push(vec![a]);
                for b in 1..=2 * n {
                    clauses.push(vec![a, b]);
                }
            }
            let mut formulas = vec![vec![]];
            for first in &clauses {
                formulas.push(vec![first.clone()]);
                for second in &clauses {
                    if first != second {
                        formulas.push(vec![first.clone(), second.clone()]);
                    }
                }
            }
            for formula in formulas {
                let encoded = encode(n, &formula);
                for len in 0..=3 {
                    for value in 0..1_usize << len {
                        let suffix: Vec<_> = (0..len).map(|j| value >> j & 1 == 1).collect();
                        let mut input = encoded.clone();
                        input.extend(&suffix);
                        let (n_read, read, leftover) = decode(&input).unwrap();
                        assert_eq!((n_read, &read, leftover), (n, &formula, suffix.as_slice()));
                        checked += 1;
                    }
                }
            }
        }
        assert_eq!(checked, (2 + 50 + 442) * 15);
    }

    #[test]
    fn width_zero_formulas_have_distinct_words_and_answers() {
        let no_clauses = vec![];
        let empty_clause = vec![vec![]];
        assert_eq!(encode(0, &no_clauses), vec![false, false]);
        assert_eq!(encode(0, &empty_clause), vec![false, true, false, false]);
        assert!(satisfiable(0, &no_clauses));
        assert!(!satisfiable(0, &empty_clause));
    }
}
