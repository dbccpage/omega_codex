//! Finite controls on the repository's TM0 and word-rewriting implementation.
use crate::genesis_tm::{decode, encode, right_runner, rules_of, run_both, Config, Machine, Stmt};
use std::collections::BTreeMap;

// Symbols 0, 1, 2 stand for blank, false and true. State 1 has no transitions.
fn writer(symbol: u32) -> Machine {
    let delta = (0..3).map(|head| ((0, head), (1, Stmt::Write(symbol)))).collect();
    Machine { n_states: 2, n_symbols: 3, delta }
}

#[test]
fn halting_domain_and_clock_do_not_determine_output() {
    for len in 0..=4 {
        for digits in 0..(1 << len) {
            let input: Vec<u32> = (0..len).map(|j| 1 + ((digits >> j) & 1)).collect();
            let start = Config { state: 0, left: vec![], head: 0, right: input.clone() };
            for symbol in [1, 2] {
                let machine = writer(symbol);
                assert_eq!(run_both(&machine, &start, 0).unwrap(), None);
                let (end, steps) = run_both(&machine, &start, 1).unwrap().unwrap();
                assert_eq!(steps, 1);
                assert_eq!(end.state, 1);
                let mut expected = vec![symbol];
                expected.extend_from_slice(&input);
                assert_eq!(end.tape(), expected);
                assert_eq!(run_both(&machine, &end, 0).unwrap(), Some((end, 0)));
            }
        }
    }
}

#[test]
fn irreducible_word_must_represent_the_start() {
    let machine = right_runner();
    let start = Config::init(&[]);
    let rules = rules_of(&machine);
    assert!(rules.is_irreducible(&[]));
    assert_eq!(decode(&machine, &[]), None);
    assert!(!rules.is_irreducible(&encode(&machine, &start)));
    for budget in [0, 1, 8] {
        assert_eq!(run_both(&machine, &start, budget).unwrap(), None);
    }
}

#[test]
fn empty_output_and_timeout_have_different_results() {
    let machine = Machine { n_states: 1, n_symbols: 2, delta: BTreeMap::new() };
    let start = Config::init(&[]);
    let (end, steps) = run_both(&machine, &start, 0).unwrap().unwrap();
    assert_eq!(steps, 0);
    assert!(end.tape().is_empty());
    assert_eq!(run_both(&right_runner(), &start, 0).unwrap(), None);
}
