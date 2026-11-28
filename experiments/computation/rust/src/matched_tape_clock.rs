use std::collections::BTreeMap;

#[derive(Clone, Copy)]
enum Channel {
    Left,
    Right,
    Input,
}

type Letter = (Channel, bool);
type MatchedWords = (Vec<bool>, Vec<bool>);

fn matched(trace: &[Option<Letter>]) -> Option<MatchedWords> {
    let mut left = Vec::new();
    let mut right = Vec::new();
    let mut input = Vec::new();
    let mut idle = false;
    for letter in trace {
        match letter {
            None => idle = true,
            Some(_) if idle => return None,
            Some((Channel::Left, x)) => left.push(*x),
            Some((Channel::Right, x)) => right.push(*x),
            Some((Channel::Input, x)) => input.push(*x),
        }
    }
    (left == right).then_some((left, input))
}

fn traces(
    ticks: usize,
    trace: &mut Vec<Option<Letter>>,
    visit: &mut impl FnMut(&[Option<Letter>]),
) {
    if trace.len() == ticks {
        visit(trace);
        return;
    }
    trace.push(None);
    traces(ticks, trace, visit);
    trace.pop();
    for channel in [Channel::Left, Channel::Right, Channel::Input] {
        for bit in [false, true] {
            trace.push(Some((channel, bit)));
            traces(ticks, trace, visit);
            trace.pop();
        }
    }
}

fn binary_words(max_len: usize) -> Vec<Vec<bool>> {
    let mut words = vec![Vec::new()];
    for n in 1..=max_len {
        for code in 0..(1 << n) {
            words.push((0..n).map(|bit| (code >> bit) & 1 == 1).collect());
        }
    }
    words
}

#[test]
fn matched_words_first_appear_at_their_emission_cost() {
    let mut earliest = BTreeMap::new();
    let mut multiplicities = BTreeMap::new();
    for ticks in 0..=6 {
        let mut counts = BTreeMap::new();
        traces(ticks, &mut Vec::new(), &mut |trace| {
            if let Some(pair) = matched(trace) {
                *counts.entry(pair).or_insert(0usize) += 1;
            }
        });
        for (pair, count) in counts {
            earliest.entry(pair.clone()).or_insert(ticks);
            let first = multiplicities.entry(pair).or_insert(count);
            assert_eq!(
                *first, count,
                "canonical idle suffix changed a multiplicity"
            );
        }
    }
    for tape in binary_words(2) {
        for input in binary_words(2) {
            let ticks = 2 * tape.len() + input.len();
            assert_eq!(earliest.get(&(tape.clone(), input)), Some(&ticks));
        }
    }
    // The three distinguishable channel letters can be ordered in six ways.
    assert_eq!(multiplicities[&(vec![false], vec![true])], 6);
}

#[test]
fn opposite_tape_values_can_hide_long_matched_runs() {
    let mut totals = [0i32; 5];
    let mut positive_only = [0i32; 5];
    for ticks in 0..totals.len() {
        traces(ticks, &mut Vec::new(), &mut |trace| {
            let Some((tape, input)) = matched(trace) else {
                return;
            };
            if tape.len() == 1 && input.is_empty() {
                totals[ticks] += if tape[0] { 1 } else { -1 };
                if tape[0] {
                    positive_only[ticks] += 1;
                }
            }
        });
    }
    assert_eq!(totals, [0; 5]);
    assert_eq!(positive_only, [0, 0, 2, 2, 2]);
}
