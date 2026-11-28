fn words(limit: usize) -> Vec<Vec<bool>> {
    (0..=limit).flat_map(|len| (0..1 << len).map(move |n: usize| {
        (0..len).map(|i| n >> i & 1 == 1).collect()
    })).collect()
}

fn frame(witness: &[bool], payload: &[bool]) -> Vec<bool> {
    let mut word = vec![true; witness.len()];
    word.push(false);
    word.extend_from_slice(witness);
    word.extend_from_slice(payload);
    word
}

// The caller supplies a well-formed frame, as in stripW_withWitness.
fn payload(word: &[bool]) -> &[bool] {
    let separator = word.iter().position(|bit| !bit).expect("missing separator");
    &word[2*separator + 1..]
}

#[test]
fn framed_words() {
    let samples = words(4);
    for w in &samples {
        for x in &samples {
            let word = frame(w,x);
            assert_eq!(payload(&word), x);
            assert_eq!(word.len(), 2*w.len()+1+x.len());
        }
    }
    assert_eq!(payload(&frame(&[], &[])), payload(&frame(&[true], &[])));
    assert_ne!(frame(&[], &[]).len(), frame(&[true], &[]).len());
}

#[test]
fn same_literals_different_readers() {
    // All ordered formulas of up to two terms, each of length at most two,
    // over the four signed literals on two variables. Empty cases included.
    let mut terms = vec![vec![]];
    for a in 0..4 {
        terms.push(vec![a]);
        for b in 0..4 { terms.push(vec![a,b]); }
    }
    let literal = |lit: usize, assignment: usize| assignment >> (lit/2) & 1 == lit%2;
    let check = |formula: &[&Vec<usize>]| {
        let mut tautology = true;
        let mut satisfiable = false;
        for assignment in 0..4 {
            let dnf = formula.iter().any(|t| t.iter().all(|&l| literal(l,assignment)));
            let cnf = formula.iter().all(|t| t.iter().any(|&l| literal(l,assignment^3)));
            assert_ne!(dnf,cnf);
            tautology &= dnf;
            satisfiable |= cnf;
        }
        assert_ne!(tautology,satisfiable);
    };
    check(&[]);
    for a in &terms {
        check(&[a]);
        for b in &terms { check(&[a,b]); }
    }
}
