//! Bounded reconstruction of the symmetry-floor glyph action for OWE-3698..3700.
use std::collections::HashMap;

type Moves = Vec<[usize; 4]>;

/// Flat words preserve empty regions, including leading, trailing and adjacent dividers.
fn words(prefix: &mut Vec<u8>, dividers: usize, data: usize, out: &mut Vec<Vec<u8>>) {
    out.push(prefix.clone());
    if dividers > 0 {
        prefix.push(b'|');
        words(prefix, dividers - 1, data, out);
        prefix.pop();
    }
    if data > 0 {
        for letter in [b'a', b'b'] {
            prefix.push(letter);
            words(prefix, dividers, data - 1, out);
            prefix.pop();
        }
    }
}

fn rename(word: &[u8], g: usize) -> Vec<u8> {
    let mut result = word.to_vec();
    if g & 1 != 0 {
        for letter in &mut result {
            *letter = match *letter { b'a' => b'b', b'b' => b'a', divider => divider };
        }
    }
    if g & 2 != 0 {
        result.reverse();
    }
    result
}

fn carrier(dividers: usize, data: usize) -> Moves {
    let mut all = Vec::new();
    words(&mut Vec::new(), dividers, data, &mut all);
    let index: HashMap<_, _> = all.iter().enumerate().map(|(i, w)| (w.as_slice(), i)).collect();
    assert_eq!(all.len(), index.len());
    all.iter().map(|w| std::array::from_fn(|g| index[rename(w, g).as_slice()])).collect()
}

fn held(row: &[usize; 4]) -> u8 {
    (0..4).filter(|&g| row[g] == row[0]).fold(0, |mask, g| mask | (1 << g))
}

fn equivariant(moves: &Moves, f: impl Fn(usize) -> usize) -> bool {
    moves.iter().enumerate().all(|(x, row)| {
        (1..4).all(|g| f(row[g]) == moves[f(x)][g])
    })
}

/// Install all four prescribed images and use the identity on other orbits.
/// A collision on the source orbit can invalidate the prescription.
fn constructs(moves: &Moves, s: usize, t: usize) -> bool {
    let mut rule: Vec<_> = (0..moves.len()).collect();
    for g in 0..4 {
        rule[moves[s][g]] = moves[t][g];
    }
    rule[s] == t && equivariant(moves, |x| rule[x])
}

fn representatives(moves: &Moves) -> impl Iterator<Item = usize> + '_ {
    moves.iter().enumerate().filter_map(|(x, row)| {
        (row.iter().min() == Some(&x)).then_some(x)
    })
}

/// A choice of target for each orbit representative extends to its orbit.
/// Distinct choices give distinct rules.
fn predicted_count(moves: &Moves) -> usize {
    representatives(moves).map(|s| {
        let required = held(&moves[s]);
        moves.iter().filter(|row| required & !held(row) == 0).count()
    }).product()
}

/// Each three-bit digit is the image of one of the eight carrier elements.
/// Test commutation directly without using held sets or orbit representatives.
fn exhaust_eight(moves: &Moves) -> (usize, usize) {
    assert_eq!(moves.len(), 8);
    let total = 8usize.pow(8);
    let mut count = 0;
    for code in 0..total {
        if equivariant(moves, |x| (code >> (3 * x)) & 7) {
            count += 1;
        }
    }
    (total, count)
}

/// The mask records renamings that move at least one offered member. Invariance
/// at a fully held source permits exactly unions of complete orbits. Once an
/// orbit is considered, retain the cheapest union for each exact mask.
fn prices(moves: &Moves) -> [Option<usize>; 8] {
    let mut best = [None; 8];
    best[0] = Some(0);
    for s in representatives(moves) {
        let mut orbit = moves[s].to_vec();
        orbit.sort_unstable();
        orbit.dedup();
        let mut broken = 0;
        for x in &orbit {
            for g in 1..4 {
                if moves[*x][g] != *x {
                    broken |= 1 << (g - 1);
                }
            }
        }
        let previous = best;
        for (mask, old) in previous.into_iter().enumerate() {
            if let Some(cost) = old {
                let slot = &mut best[mask | broken];
                let candidate = cost + orbit.len();
                *slot = Some(slot.map_or(candidate, |n| candidate.min(n)));
            }
        }
    }
    best
}

fn minimum_covering(best: &[Option<usize>; 8], required: usize) -> Option<usize> {
    best.iter().enumerate().filter(|(mask, _)| mask & required == required)
        .filter_map(|(_, cost)| *cost).min()
}

fn main() {
    // These witnesses distinguish label exchange, reflection and their composite.
    assert_eq!(std::array::from_fn::<_, 4, _>(|g| rename(b"a|b", g)),
               [b"a|b".to_vec(), b"b|a".to_vec(), b"b|a".to_vec(), b"a|b".to_vec()]);
    assert_eq!(rename(b"|aa", 2), b"aa|");
    let big = carrier(2, 3);
    assert_eq!(big.len(), 175);
    for (x, row) in big.iter().enumerate() {
        assert_eq!(row[0], x);
        for g in 0..4 {
            for h in 0..4 {
                assert_eq!(big[row[g]][h], row[g ^ h]);
            }
        }
    }
    let mut admissible = 0;
    for s in 0..big.len() {
        for t in 0..big.len() {
            let contains = held(&big[s]) & !held(&big[t]) == 0;
            assert_eq!(constructs(&big, s, t), contains, "source {s}, target {t}");
            admissible += usize::from(contains);
        }
    }
    assert_eq!(admissible, 25_245);
    let small = carrier(1, 1);
    let (total, counted) = exhaust_eight(&small);
    assert_eq!((total, counted, predicted_count(&small)), (16_777_216, 128, 128));
    let best = prices(&big);
    let minima = [1, 2, 4, 7].map(|mask| minimum_covering(&best, mask));
    assert_eq!(minima, [Some(2), Some(2), Some(2), Some(4)]);
    println!("175 inscriptions, {} pairs, {admissible} constructible, 0 disagreements", big.len().pow(2));
    println!("8 inscriptions, {counted} equivariant maps out of {total}, predicted {}", predicted_count(&small));
    println!("Minimum offer sizes for relabel, reflect, composite and all three: {minima:?}");
}
