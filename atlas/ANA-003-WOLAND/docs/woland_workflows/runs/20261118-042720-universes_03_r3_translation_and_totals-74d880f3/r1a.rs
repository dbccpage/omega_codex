fn add(x: usize, y: usize) -> usize {
    x.checked_add(y).expect("addition overflow")
}
fn sub(x: usize, y: usize) -> usize {
    x.checked_sub(y).expect("subtraction underflow")
}
fn mul(x: usize, y: usize) -> usize {
    x.checked_mul(y).expect("multiplication overflow")
}
fn next(x: usize, y: usize) -> bool {
    add(x, 1) == y
}

fn words<T: Copy>(alphabet: &[T], bound: u8) -> Vec<Vec<T>> {
    let bound = usize::try_from(bound).expect("bound does not fit");
    let mut all = vec![Vec::new()];
    let mut level = vec![Vec::new()];
    for _ in 0..bound {
        let mut layer = Vec::with_capacity(mul(level.len(), alphabet.len()));
        for w in &level {
            for &a in alphabet {
                let mut v = w.clone();
                v.push(a);
                layer.push(v);
            }
        }
        all.extend(layer.iter().cloned());
        level = layer;
    }
    all
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Point { Start, Left, Right, Extra, Finish, Off, OffA, OffB }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Event { A, B, T }

fn host(x: Point, e: Event) -> Point {
    use Event::*;
    use Point::*;
    match (x, e) {
        (Start, A) => Left,
        (Start, B) => Right,
        (Off, A) => OffA,
        (Off, B) => OffB,
        (Left, T) => Finish,
        (Right, T) => Extra,
        (Extra, T) => Finish,
        _ => x,
    }
}
fn height(x: Point) -> usize {
    use Point::*;
    match x {
        Start | Off => 0,
        Left | Right | OffA | OffB => 1,
        Extra => 2,
        Finish => 3,
    }
}
fn core(x: Point) -> usize {
    use Point::*;
    match x {
        Start | Off => 0,
        Left => 1,
        Right => 2,
        Extra => 3,
        Finish => 4,
        OffA => 5,
        OffB => 6,
    }
}
fn enc(s: bool) -> Point {
    if s { Point::Finish } else { Point::Start }
}
fn tr(second: bool, s: bool) -> &'static [Event] {
    if s { &[] }
    else if second { &[Event::B, Event::T, Event::T] }
    else { &[Event::A, Event::T] }
}
fn replay(x: Point, w: &[Event]) -> Point {
    w.iter().copied().fold(x, host)
}
fn tr_hist(second: bool, s: bool, history: &[()]) -> Vec<Event> {
    let mut w = Vec::new();
    let mut state = s;
    for _ in history {
        w.extend_from_slice(tr(second, state));
        state = true;
    }
    w
}
fn occ_replay(x: &[u8], w: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(add(x.len(), w.len()));
    out.extend_from_slice(x);
    for &e in w { out.push(e); }
    out
}

#[test]
fn checked_translation_and_occurrence() {
    use Event::*;
    use Point::*;
    let points = [Start, Left, Right, Extra, Finish, Off, OffA, OffB];
    let mut host_cases = 0;
    for x in points {
        for e in [A, B, T] {
            let y = host(x, e);
            assert!(height(x) <= height(y));
            if height(x) == height(y) { assert_eq!(core(x), core(y)); }
            host_cases = add(host_cases, 1);
        }
    }
    assert_eq!(host_cases, 24);
    assert_eq!(tr(false, false), &[A, T]);
    assert_eq!(tr(true, false), &[B, T, T]);
    assert_eq!((tr(false, false).len(), tr(true, false).len()), (2, 3));
    assert_eq!((core(replay(Start, &[A])), core(replay(Start, &[B]))), (1, 2));
    assert_eq!(core(Off), core(Start));
    assert_ne!(Off, enc(false));
    assert_ne!(Off, enc(true));
    assert_eq!(
        (core(replay(Off, tr(false, false))), core(replay(Off, tr(true, false)))),
        (5, 6)
    );
    let histories = words(&[()], 4);
    assert_eq!(histories.len(), 5);
    let mut endpoint_cases = 0;
    for s in [false, true] {
        for h in &histories {
            let expected = enc(s || !h.is_empty());
            for second in [false, true] {
                assert_eq!(replay(enc(s), &tr_hist(second, s, h)), expected);
                endpoint_cases = add(endpoint_cases, 1);
            }
        }
    }
    assert_eq!(endpoint_cases, 20);

    let binary = words(&[0u8, 1u8], 4);
    assert_eq!(binary.len(), 31);
    let mut comparisons = 0;
    let mut equal = 0;
    for x in &binary {
        for a in &binary {
            let xa = occ_replay(x, a);
            for b in &binary {
                let eq = xa == occ_replay(x, b);
                assert_eq!(eq, a == b);
                comparisons = add(comparisons, 1);
                if eq { equal = add(equal, 1); }
            }
        }
    }
    assert_eq!(comparisons, 29_791);
    assert_eq!(equal, 961);

    let mut one = Vec::new();
    let mut two = Vec::new();
    for h in &histories {
        assert_eq!(one, vec![0u8; h.len()]);
        assert_eq!(two, vec![0u8; mul(2, h.len())]);
        if h.len() == 1 { assert_ne!(one, two); }
        one = occ_replay(&one, &[0]);
        two = occ_replay(&two, &[0, 0]);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rel { R, S }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Atom { q: Rel, x: usize, y: usize }
type Pair = (usize, usize);
const DUMMY: Atom = Atom { q: Rel::R, x: 0, y: 0 };

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Totals { n: usize, r: usize, s: usize, l: usize }

fn measured(n: usize, a: &[Atom], l: &[Pair]) -> Totals {
    let mut t = Totals { n, r: 0, s: 0, l: l.len() };
    for atom in a {
        match atom.q {
            Rel::R => t.r = add(t.r, 1),
            Rel::S => t.s = add(t.s, 1),
        }
    }
    assert_eq!(add(add(t.n, add(t.r, t.s)), mul(2, t.l)),
               add(add(n, a.len()), mul(2, l.len())));
    assert_eq!(add(add(t.r, t.s), t.l), add(a.len(), l.len()));
    t
}

fn count_step(x: Totals, y: Totals) -> bool {
    let same_rs = x.r == y.r && x.s == y.s;
    if x.n != y.n {
        return same_rs && x.l == y.l && (next(x.n, y.n) || next(y.n, x.n));
    }
    let up = (next(x.r, y.r) && x.s == y.s) || (next(x.s, y.s) && x.r == y.r);
    let down = (next(y.r, x.r) && x.s == y.s) || (next(y.s, x.s) && x.r == y.r);
    (up && x.l == y.l) || (down && next(x.l, y.l)) || (up && next(y.l, x.l))
}

fn check_transition(x: Totals, n: usize, a: &[Atom], l: &[Pair], seen: &mut usize) {
    let y = measured(n, a, l);
    assert!(count_step(x, y), "{x:?} -> {y:?}");
    let mutant = Totals { n: add(y.n, 3), ..y };
    assert!(!count_step(x, mutant), "{x:?} -> {mutant:?}");
    *seen = add(*seen, 1);
}

fn prepend<T: Copy>(x: T, xs: &[T], out: &mut [T]) -> usize {
    let len = add(xs.len(), 1);
    out[0] = x;
    out[1..len].copy_from_slice(xs);
    len
}
fn delete<T: Copy + Eq>(x: T, xs: &[T], out: &mut [T]) -> usize {
    let i = xs.iter().position(|&y| x == y).expect("first hit required");
    let len = sub(xs.len(), 1);
    out[..i].copy_from_slice(&xs[..i]);
    out[i..len].copy_from_slice(&xs[add(i, 1)..]);
    len
}
fn glue(n: usize, u: usize, v: usize, w: usize) -> usize {
    assert!(u < n && v < n && u != v);
    let z = if w == v { u } else { w };
    if z > v { sub(z, 1) } else { z }
}

#[test]
fn checked_record_census() {
    let mut pairs = Vec::new();
    let mut atoms = Vec::new();
    for x in 0..=2 {
        for y in 0..=2 {
            pairs.push((x, y));
            for q in [Rel::R, Rel::S] { atoms.push(Atom { q, x, y }); }
        }
    }
    let atom_lists = words(&atoms, 3);
    let pair_lists = words(&pairs, 2);
    assert_eq!((atom_lists.len(), pair_lists.len()), (6175, 91));
    let mut states = 0;
    let mut seen = [0; 5];
    for n in 0..=3 {
        for a in &atom_lists {
            for l in &pair_lists {
                states = add(states, 1);
                let x = measured(n, a, l);
                let mut aa = [DUMMY; 4];
                let mut ll = [(0, 0); 3];
                check_transition(x, add(n, 1), a, l, &mut seen[0]);
                for &atom in &atoms {
                    if atom.x < n && atom.y < n {
                        let na = prepend(atom, a, &mut aa);
                        check_transition(x, n, &aa[..na], l, &mut seen[1]);
                    }
                }
                for (i, &atom) in a.iter().enumerate() {
                    if a[..i].contains(&atom) { continue; }
                    let na = delete(atom, a, &mut aa);
                    let nl = prepend((atom.x, atom.y), l, &mut ll);
                    check_transition(x, n, &aa[..na], &ll[..nl], &mut seen[2]);
                }
                for (i, &p) in l.iter().enumerate() {
                    if l[..i].contains(&p) { continue; }
                    let nl = delete(p, l, &mut ll);
                    for q in [Rel::R, Rel::S] {
                        let na = prepend(Atom { q, x: p.0, y: p.1 }, a, &mut aa);
                        check_transition(x, n, &aa[..na], &ll[..nl], &mut seen[3]);
                    }
                }
                for u in 0..n {
                    for v in 0..n {
                        if u == v { continue; }
                        for (out, atom) in aa.iter_mut().zip(a) {
                            *out = Atom { q: atom.q,
                                x: glue(n, u, v, atom.x), y: glue(n, u, v, atom.y) };
                        }
                        for (out, &(p, q)) in ll.iter_mut().zip(l) {
                            *out = (glue(n, u, v, p), glue(n, u, v, q));
                        }
                        check_transition(x, sub(n, 1), &aa[..a.len()],
                                         &ll[..l.len()], &mut seen[4]);
                    }
                }
            }
        }
    }
    assert_eq!(states, 2_247_700);
    assert_eq!(seen, [2_247_700, 15_733_900, 6_257_160, 8_002_800, 4_495_400]);
    assert_eq!(seen.into_iter().fold(0, add), 36_736_960);
}

#[test]
fn checked_first_hit_and_mutations() {
    let mut out = [(0, 0); 3];
    let k = delete((0, 0), &[(0, 0), (1, 1), (0, 0)], &mut out);
    assert_eq!(&out[..k], &[(1, 1), (0, 0)]);

    let x = Totals { n: 2, r: 0, s: 0, l: 2 };
    let y = Totals { n: 2, r: 1, s: 0, l: 1 };
    assert!(count_step(x, y));
    assert!(!count_step(x, Totals { l: 0, ..y }));
    assert!(!count_step(x, Totals { s: 1, ..y }));
    assert!(!count_step(x, Totals { n: 1, ..y }));
    assert!(!count_step(x, x));
}
