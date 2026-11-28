use omega_reach::certificate_verifier::{cubic_budget, enc_input, enc_instance, has_short_witness, verify};
use omega_reach::local_tableau::{formula, gate, models, run, Machine, Var};
use omega_reach::own_language::{Move, Rules, Word};
use std::collections::{BTreeMap, VecDeque};

fn words(limit: usize) -> Vec<Word> {
    (0..=limit).flat_map(|len| (0..1u32 << len).map(move |n|
        (0..len).map(|i| (n >> i) & 1).collect())).collect()
}

// Slice matching is independent of the archived move and prefix implementations.
fn moves(rules: &Rules, word: &[u32]) -> Vec<(Word, Move)> {
    let mut result = Vec::new();
    for (i, (lhs, rhs)) in rules.iter().enumerate() {
        for k in 0..=word.len() {
            if word[k..].starts_with(lhs) {
                let next = [&word[..k], rhs.as_slice(), &word[k + lhs.len()..]].concat();
                result.push((next, (i as u32, k as u32)));
            }
        }
    }
    result
}

#[test]
fn shortening_witnesses_replay() {
    let alphabet = words(2);
    let mut candidates = Rules::new();
    for left in &alphabet {
        for right in &alphabet {
            if right.len() < left.len() {
                candidates.push((left.clone(), right.clone()));
            }
        }
    }
    let mut systems = vec![Rules::new()];
    for first in &candidates {
        systems.push(vec![first.clone()]);
        for second in &candidates {
            systems.push(vec![first.clone(), second.clone()]);
        }
    }
    assert_eq!((candidates.len(), systems.len()), (14, 211));
    let starts = words(4);
    let mut covered = 0;
    for rules in systems {
        for start in &starts {
            let mut queue = VecDeque::from([(start.clone(), Vec::<Move>::new())]);
            let mut seen = BTreeMap::from([(start.clone(), ())]);
            while let Some((target, witness)) = queue.pop_front() {
                let prefix = enc_instance(&rules, start, &target);
                let input = enc_input(&rules, start, &target, &witness);
                let suffix = input.strip_prefix(prefix.as_slice()).unwrap();
                assert!(suffix.len() <= (prefix.len() + 2).pow(2));
                assert!(has_short_witness(&prefix, suffix));
                let (ok, cost) = verify(&input);
                assert!(ok && cost <= cubic_budget(input.len() as u64));
                let mut trailing = input.clone();
                trailing.push(true);
                assert!(!verify(&trailing).0);
                covered += 1;
                for (next, step) in moves(&rules, &target) {
                    if seen.insert(next.clone(), ()).is_none() {
                        let mut path = witness.clone();
                        path.push(step);
                        queue.push_back((next, path));
                    }
                }
            }
        }
    }
    println!("reachable triples {covered}");
    assert!(has_short_witness(&[], &[true]));
    assert!(!enc_instance(&vec![], &[], &[]).is_empty());
}

#[test]
fn unary_index_minimum() {
    for n in 0..=12 {
        let mut rules = vec![(vec![1], vec![]); n];
        rules.push((vec![0], vec![]));
        let mut minimum = vec![1usize];
        for m in 0..=12 {
            let word = vec![0; m];
            if m > 0 {
                let best = moves(&rules, &word).into_iter().map(|(next,(idx,off))|
                    minimum[next.len()] + idx as usize + off as usize + 3).min().unwrap();
                minimum.push(best);
            }
            let prefix = enc_instance(&rules, &word, &[]);
            let input = enc_input(&rules, &word, &[], &vec![(n as u32,0);m]);
            assert_eq!(prefix.len(), 6*n + 2*m + 8);
            assert_eq!(minimum[m], 1 + m*(n+3));
            assert_eq!(input.len() - prefix.len(), minimum[m]);
            assert!(verify(&input).0);
        }
    }
}

fn tableau_models(machine: &Machine) -> usize {
    let cnf = formula(machine, &[false;3], 2);
    (0..2048usize).filter(|mask| models(|var| {
        let index = match var {
            Var::Cell {time,site} => 3*time + site,
            Var::Branch {time} => 9 + time,
        };
        (mask >> index) & 1 != 0
    }, &cnf)).count()
}

#[test]
fn shared_branch_versus_independent_choices() {
    let xor = vec![false,false,true,true,true,true,false,false];
    let mut machine = Machine {
        taps: vec![vec![],vec![],vec![0,1]],
        table: vec![vec![false,true],vec![false,true],xor],
        accept: 2,
    };
    for first in [false,true] {
        for second in [false,true] {
            assert_eq!(run(&machine, &[false;3], &[first,second], 2),
                       vec![second,second,false]);
        }
    }
    assert_eq!(tableau_models(&machine),0);
    // Deliberately allow the two first-step copies to use different branch bits.
    // Old row is fixed to zero, next row (0,1,0), last row (0,0,1).
    let rows = [[false;3],[false,true,false],[false,false,true]];
    for t in 0..2 {
        for site in 0..3 {
            let branch = t == 0 && site == 1;
            let mut values = vec![rows[t+1][site], branch];
            values.extend(machine.taps[site].iter().map(|&i| rows[t][i as usize]));
            let inputs: Vec<_> = (1..values.len()).collect();
            assert!(models(|i| values[i], &gate(0,&inputs,&machine.table[site])));
        }
    }
    assert!(rows[2][machine.accept as usize]);
    // Equivalent runs with XNOR accept for every shared branch word.
    for b in &mut machine.table[2] { *b = !*b; }
    assert_eq!(tableau_models(&machine),4);
}
