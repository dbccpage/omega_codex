// Exact finite controls for the width reduction described in Eight.Cor.WidthDefs.
type Literal = (usize, bool);
type Formula = Vec<Vec<Literal>>;

fn holds(clauses: &Formula, word: usize) -> bool {
    clauses.iter().all(|clause| {
        clause.iter().any(|&(index, sign)| ((word >> index) & 1 == 1) == sign)
    })
}

fn split_clause(original: &[Literal], next: &mut usize) -> Formula {
    let mut clause = original.to_vec();
    let mut out = Vec::new();
    while clause.len() > 3 {
        let a = clause[0];
        let b = clause[1];
        let fresh = *next;
        *next += 1;
        out.push(vec![(fresh, false), a, b]);
        out.push(vec![(fresh, true), (a.0, !a.1)]);
        out.push(vec![(fresh, true), (b.0, !b.1)]);
        clause = std::iter::once((fresh, true)).chain(clause[2..].iter().copied()).collect();
    }
    out.push(clause);
    out
}

#[test]
fn every_original_assignment_has_its_predicted_extensions() {
    // Include a negated literal, a repeatedly named variable, and empty and short clauses.
    for width in 0..=7 {
        for signs in 0..(1 << width) {
            let distinct = width.min(3);
            let original: Vec<_> = (0..width).map(|i| (i % 3, (signs >> i) & 1 == 1)).collect();
            let mut next = distinct;
            let split = split_clause(&original, &mut next);
            let fresh = width.saturating_sub(3);
            assert_eq!(next, distinct + fresh);
            assert_eq!(split.len(), 1 + 3 * fresh);
            assert!(split.iter().all(|c| c.len() <= 3));
            for word in 0..(1 << distinct) {
                let values: Vec<_> = original.iter()
                    .map(|&(i, s)| ((word >> i) & 1 == 1) == s).collect();
                let mut expected = 0;
                for j in 0..fresh {
                    if values[..j + 2].contains(&true) {
                        expected |= 1 << j;
                    }
                }
                let candidates: Vec<_> = (0..(1 << fresh))
                    .filter(|&ext| holds(&split, word | (ext << distinct))).collect();
                if values.contains(&true) {
                    assert_eq!(candidates, vec![expected]);
                } else {
                    assert!(candidates.is_empty());
                }
            }
        }
    }
}

#[test]
fn a_triangle_excludes_every_expanded_assignment_of_weight_three() {
    let mut clauses = Vec::new();
    for v in 0..3 {
        clauses.push((0..4).map(|c| (4 * v + c, true)).collect());
        for a in 0..4 {
            for b in a + 1..4 {
                clauses.push(vec![(4 * v + a, false), (4 * v + b, false)]);
            }
        }
        for u in 0..v {
            for c in 0..4 {
                clauses.push(vec![(4 * u + c, false), (4 * v + c, false)]);
            }
        }
    }
    let mut next = 12;
    let mut split = Vec::new();
    for clause in &clauses {
        split.extend(split_clause(clause, &mut next));
    }
    assert_eq!(next, 15);
    let mut bins = [0; 16];
    let mut extensions = [0; 1 << 12];
    for word in 0usize..(1 << next) {
        if holds(&split, word) {
            let old = word & ((1 << 12) - 1);
            assert_eq!(old.count_ones(), 3);
            bins[word.count_ones() as usize] += 1;
            extensions[old] += 1;
        }
    }
    for (word, ways) in extensions.into_iter().enumerate() {
        assert_eq!(ways, usize::from(holds(&clauses, word)));
    }
    assert_eq!(bins.iter().sum::<usize>(), 24);
    assert_eq!((bins[3], bins[4], bins[5]), (0, 12, 12));
}
