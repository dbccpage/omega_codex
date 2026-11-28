//! Finite comparisons for CMP-006 and CMP-007. AuthorityEffect None.
use std::collections::BTreeSet;

// Bit i is the result on the input pair with binary encoding i.
fn closure(seeds: &[u8], gate: fn(u8, u8) -> u8) -> BTreeSet<u8> {
    let mut tables: BTreeSet<_> = seeds.iter().copied().collect();
    loop {
        let previous = tables.clone();
        for &left in &previous {
            for &right in &previous {
                tables.insert(gate(left, right));
            }
        }
        if tables.len() == previous.len() {
            return tables;
        }
    }
}

#[test]
fn two_input_gate_libraries() {
    let (first, second) = (0b1100, 0b1010);
    let mask = 0b1111;
    let xor = closure(&[0, mask, first, second], |a, b| a ^ b);
    let even: BTreeSet<_> = (0u8..=mask).filter(|x| x.count_ones() % 2 == 0).collect();
    assert_eq!(xor, even);
    assert_eq!(xor.len(), 8);
    assert!(!xor.contains(&(first & second)));

    let nand = closure(&[mask, first, second], |a, b| !(a & b) & 0b1111);
    assert_eq!(nand, (0..=mask).collect());
}

// A finite word and one position of an explicit rule witness supply a step.
// The returned set records possible resulting words, including the input when
// a matching rule rewrites its left side to itself.
fn successors(word: &[bool], rules: &[(&[bool], &[bool])]) -> BTreeSet<Vec<bool>> {
    let mut out = BTreeSet::new();
    for &(left, right) in rules {
        for i in 0..=word.len() {
            if let Some(suffix) = word[i..].strip_prefix(left) {
                let mut result = word[..i].to_vec();
                result.extend_from_slice(right);
                result.extend_from_slice(suffix);
                out.insert(result);
            }
        }
    }
    out
}

#[test]
fn same_marks_different_rules() {
    let bit = [false];
    assert!(successors(&bit, &[]).is_empty());
    assert_eq!(successors(&bit, &[(&bit, &bit)]), BTreeSet::from([bit.to_vec()]));
    let choices: &[(&[bool], &[bool])] = &[(&bit, &[true]), (&bit, &[])];
    assert_eq!(successors(&bit, choices), BTreeSet::from([vec![true], vec![]]));
    assert_eq!(successors(&bit, &[(&[], &[true])]),
               BTreeSet::from([vec![true, false], vec![false, true]]));
}

#[test]
fn split_inputs_and_public_leaves() {
    // A one-query protocol first chooses a party, then sends a unary
    // function of their input. Its leaf label is another unary function.
    let unary = |table: u8, bit: u8| (table >> bit) & 1;
    let mut public_one = BTreeSet::new();
    let mut private_zero = BTreeSet::new();
    for sender_is_alice in [false, true] {
        for query in 0u8..4 {
            for leaf in 0u8..4 {
                let mut table = 0;
                for x in 0..2 {
                    for y in 0..2 {
                        let bit = unary(query, if sender_is_alice { x } else { y });
                        table |= unary(leaf, bit) << (2 * x + y);
                    }
                }
                public_one.insert(table);
                if !sender_is_alice {
                    private_zero.insert(table);
                }
            }
        }
    }
    assert_eq!(private_zero, BTreeSet::from([0b0000, 0b1010, 0b0101, 0b1111]));
    assert_eq!(public_one.len(), 6);
    let nand = 0b0111;
    assert!(!public_one.contains(&nand));
    for table in 0u8..16 {
        for x in 0..2 {
            for y in 0..2 {
                let expected = (table >> (2 * x + y)) & 1;
                let alice_message = x;
                let bob_answer = unary(table >> (2 * alice_message), y);
                assert_eq!(bob_answer, expected);
                let common_leaf_label = [0, 1][bob_answer as usize];
                assert_eq!(common_leaf_label, expected);
            }
        }
    }
}
