use std::collections::BTreeSet;

type P5 = [usize; 5];
type P4 = [i32; 4];

const I5: P5 = [0, 1, 2, 3, 4];
const P: P5 = [0, 2, 1, 3, 4];
const S: P5 = [1, 0, 2, 3, 4];
const I4: P4 = [1, 2, 3, 4];

fn add(a: usize, b: usize) -> usize {
    a.checked_add(b).expect("count overflow")
}

fn neg(a: i32) -> i32 {
    a.checked_neg().expect("sign overflow")
}

fn permutations() -> Vec<P5> {
    fn visit(i: usize, p: &mut P5, used: &mut [bool; 5], out: &mut Vec<P5>) {
        if i == p.len() {
            out.push(*p);
            return;
        }
        for j in 0..used.len() {
            if !used[j] {
                used[j] = true;
                p[i] = j;
                visit(add(i, 1), p, used, out);
                used[j] = false;
            }
        }
    }
    let mut out = Vec::new();
    visit(0, &mut [0; 5], &mut [false; 5], &mut out);
    out
}

fn then5(a: P5, b: P5) -> P5 {
    a.map(|v| b[v])
}

fn inv5(a: P5) -> P5 {
    let mut b = [0; 5];
    for (i, v) in a.into_iter().enumerate() {
        b[v] = i;
    }
    b
}

fn comm5(a: P5, b: P5) -> P5 {
    then5(then5(then5(a, b), inv5(a)), inv5(b))
}

fn odd(p: P5) -> bool {
    let mut parity = false;
    for i in 0..p.len() {
        for j in add(i, 1)..p.len() {
            if p[i] > p[j] {
                parity = !parity;
            }
        }
    }
    parity
}

#[test]
fn checked_s5_census() {
    let all = permutations();
    let unique: BTreeSet<_> = all.iter().copied().collect();
    assert_eq!(all.len(), 120);
    assert_eq!(unique.len(), 120);
    let even: BTreeSet<_> = all.iter().copied().filter(|&p| !odd(p)).collect();
    assert_eq!(even.len(), 60);
    assert!(odd(S) && odd(P));
    assert_eq!(comm5(S, P), [1, 2, 0, 3, 4]);
    assert_eq!(comm5(P, P), I5);
    let mut values = BTreeSet::new();
    let (mut total, mut commuting, mut noncommuting) = (0, 0, 0);
    for &a in &all {
        for &b in &all {
            total = add(total, 1);
            let c = comm5(a, b);
            assert!(!odd(c));
            assert_eq!(c == I5, then5(a, b) == then5(b, a));
            values.insert(c);
            if c == I5 {
                commuting = add(commuting, 1);
            } else {
                noncommuting = add(noncommuting, 1);
            }
        }
    }
    assert_eq!((total, commuting, noncommuting), (14_400, 840, 13_560));
    assert_ne!(noncommuting, 13_200);
    assert_eq!(values, even);
}

fn axis(v: i32) -> usize {
    let a = v.checked_abs().expect("axis magnitude overflow");
    usize::try_from(a).expect("axis conversion failed")
        .checked_sub(1).expect("zero axis")
}

fn apply4(p: P4, v: i32) -> i32 {
    let image = p[axis(v)];
    if v < 0 { neg(image) } else { image }
}

fn fold(a: i32, b: i32) -> P4 {
    let mut p = I4;
    assert!(a > 0 && axis(a) != axis(b));
    p[axis(a)] = b;
    p[axis(b)] = if b > 0 { neg(a) } else { a };
    p
}

fn then4(a: P4, b: P4) -> P4 {
    a.map(|v| apply4(b, v))
}

fn inv4(a: P4) -> P4 {
    let mut b = [0; 4];
    for (i, v) in a.into_iter().enumerate() {
        let basis = I4[i];
        b[axis(v)] = if v > 0 { basis } else { neg(basis) };
    }
    b
}

fn comm4(a: P4, b: P4) -> P4 {
    then4(then4(then4(a, b), inv4(a)), inv4(b))
}

fn signed_tally(walk: &[(usize, i32)]) -> [i32; 2] {
    let mut tally = [0_i32; 2];
    for &(link, direction) in walk {
        assert!(direction == 1 || direction == neg(1));
        tally[link] = tally[link].checked_add(direction).expect("tally overflow");
    }
    tally
}

#[test]
fn checked_fold_census() {
    let mut turns = Vec::new();
    for a in I4 {
        for b in I4 {
            if a != b {
                let plane = (a.min(b), a.max(b));
                turns.push((plane, fold(a, b)));
                turns.push((plane, fold(a, neg(b))));
            }
        }
    }
    let distinct: BTreeSet<_> = turns.iter().map(|&(_, t)| t).collect();
    assert_eq!(turns.len(), 24);
    assert_eq!(distinct.len(), 12);
    for t in distinct {
        assert_eq!(turns.iter().filter(|entry| entry.1 == t).count(), 2);
    }
    let (mut total, mut commuting, mut noncommuting) = (0, 0, 0);
    for &(ab, a) in &turns {
        assert_eq!(then4(a, inv4(a)), I4);
        for &(cd, b) in &turns {
            total = add(total, 1);
            let disjoint =
                ab.0 != cd.0 && ab.0 != cd.1 && ab.1 != cd.0 && ab.1 != cd.1;
            let c = comm4(a, b);
            assert_eq!(c == I4, ab == cd || disjoint);
            if c == I4 {
                commuting = add(commuting, 1);
            } else {
                noncommuting = add(noncommuting, 1);
            }
        }
    }
    assert_eq!((total, commuting, noncommuting), (576, 192, 384));
    assert_eq!(apply4(comm4(fold(1, 2), fold(1, 3)), 2), neg(1));
    assert_eq!(comm4(fold(1, 2), fold(3, 4)), I4);
    let w = [(0, 1), (1, 1), (0, neg(1)), (1, neg(1))];
    assert_eq!(signed_tally(&w), [0, 0]);
    assert_eq!(signed_tally(&w[..3]), [0, 1]);
}

fn mod5(a: usize) -> usize {
    a.checked_rem(5).expect("invalid modulus")
}
fn add5(a: usize, b: usize) -> usize {
    mod5(add(a, b))
}
fn sub5(a: usize, b: usize) -> usize {
    mod5(add(a, 5).checked_sub(b).expect("subtraction underflow"))
}
fn mul5(a: usize, b: usize) -> usize {
    mod5(a.checked_mul(b).expect("multiplication overflow"))
}

fn affine(p: P5) -> bool {
    let b = p[0];
    let a = sub5(p[1], b);
    a != 0 && (0..5).all(|x| p[x] == add5(mul5(a, x), b))
}

fn cost_eq(k: usize, q: usize, p: P5, s: P5, t: P5, anchored: bool) -> bool {
    (0..5).all(|x| (0..5).all(|u| {
        let (mut left, mut right) = (s[x], p[t[u]]);
        if anchored {
            left = sub5(left, s[0]);
            right = sub5(right, p[t[0]]);
        }
        mul5(k, mul5(left, right)) == mul5(q, mul5(x, u))
    }))
}

#[test]
fn checked_z5_relabelling_and_double_cosets() {
    let all = permutations();
    let a: BTreeSet<_> = all.iter().copied().filter(|&r| affine(r)).collect();
    assert_eq!(a.len(), 20);
    assert!(a.contains(&I5));
    assert!(!a.contains(&P) && !a.contains(&S));

    let mut apa = BTreeSet::new();
    let mut aia = BTreeSet::new();
    let mut conjugate = BTreeSet::new();
    for &s in &a {
        conjugate.insert(then5(then5(inv5(P), s), P));
        for &t in &a {
            apa.insert(then5(then5(s, P), t));
            aia.insert(then5(then5(s, I5), t));
        }
    }
    assert_eq!(aia, a);
    assert_eq!(a.intersection(&conjugate).count(), 4);
    assert_eq!(apa.len(), 100);
    assert!(apa.is_disjoint(&a));
    assert_eq!(a.union(&apa).count(), all.len());

    assert_eq!(inv5(P), P);
    assert!(cost_eq(1, 1, P, I5, P, false));
    assert!(!cost_eq(1, 1, P, I5, I5, true));
    assert!(cost_eq(0, 0, P, I5, I5, true));
    assert!(cost_eq(1, 1, I5, I5, I5, true));

    let (mut literal, mut anchored, mut any_unit) = (0, 0, 0);
    for &s in &all {
        assert!(!(1..5).any(|q| cost_eq(1, q, P, s, s, true)));
        for &t in &all {
            if cost_eq(1, 1, P, s, t, false) {
                literal = add(literal, 1);
            }
            if cost_eq(1, 1, P, s, t, true) {
                anchored = add(anchored, 1);
            }
            if (1..5).any(|q| cost_eq(1, q, P, s, t, true)) {
                any_unit = add(any_unit, 1);
            }
        }
    }
    assert_eq!((literal, anchored, any_unit), (4, 100, 400));
}
