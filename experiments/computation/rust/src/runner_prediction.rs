use crate::genesis_tm::{decode, encode, right_runner, rules_of, tm_step, Config};

#[test]
fn runner_words_grow_while_their_decodings_agree() {
    let machine = right_runner();
    let rules = rules_of(&machine);
    let blank = Config::init(&[]);
    let mut raw = blank.clone();
    for t in 0..=256 {
        let word = encode(&machine, &raw);
        assert_eq!(word.len(), t + 4);
        assert_eq!(decode(&machine, &word), Some(blank.clone()));
        let next = tm_step(&machine, &raw).unwrap();
        let successors: Vec<_> = rules.successors(&word).into_iter().collect();
        assert_eq!(successors, [encode(&machine, &next)]);
        raw = next;
    }
    let marked = Config { head: 1, ..blank };
    assert_ne!(decode(&machine, &encode(&machine, &marked)), Some(Config::init(&[])));
}
