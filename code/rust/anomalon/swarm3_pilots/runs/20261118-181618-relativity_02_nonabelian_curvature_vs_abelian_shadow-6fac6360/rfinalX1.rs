use std::collections::BTreeSet;

type P = [usize; 5];
const I: P = [0, 1, 2, 3, 4];
const S: P = [1, 0, 2, 3, 4];
const W: P = [0, 2, 1, 3, 4];

fn inc(v: &mut usize) {
    *v = v.checked_add(1).expect("count overflow");
}
fn m5(x: usize) -> usize {
    x.checked_rem(5).expect("modulus")
}
fn add5(x: usize, y: usize) -> usize {
    m5(x.checked_add(y).expect("sum overflow"))
}
fn sub5(x: usize, y: usize) -> usize {
    m5(x.checked_add(5).expect("sum overflow")
        .checked_sub(y).expect("not a residue"))
}
fn mul5(x: usize, y: usize) -> usize {
    m5(x.checked_mul(y).expect("product overflow"))
}
fn perms() -> Vec<P> {
    fn visit(p: &mut P, i: usize, out: &mut Vec<P>) {
        if i == p.len() {
            out.push(*p);
            return;
        }
        for j in i..p.len() {
            p.swap(i, j);
            visit(p, i.checked_add(1).expect("index overflow"), out);
            p.swap(i, j);
        }
    }
    let mut out = Vec::new();
    let mut p = I;
    visit(&mut p, 0, &mut out);
    out
}
fn then(p: P, q: P) -> P {
    p.map(|v| q[v])
}
fn inv(p: P) -> P {
    let mut q = I;
    for (i, v) in p.into_iter().enumerate() {
        q[v] = i;
    }
    q
}
fn comm(p: P, q: P) -> P {
    then(then(p, q), then(inv(p), inv(q)))
}
fn even(p: P) -> bool {
    let mut b = true;
    for i in I {
        for j in I {
            if i < j && p[i] > p[j] {
                b = !b;
            }
        }
    }
    b
}

#[test]
fn checked_affine_obstruction() {
    let mut fits = Vec::new();
    for a in I {
        for b in I {
            let f = |x| add5(mul5(a, x), b);
            if f(0) == S[0] && f(1) == S[1] {
                fits.push((a, b));
                assert_eq!(f(2), 4);
                assert_ne!(f(2), S[2]);
            }
        }
    }
    assert_eq!(fits, vec![(4, 1)]);
}

#[test]
fn checked_s5_census() {
    let ps = perms();
    assert_eq!(ps.len(), 120);
    assert_eq!(ps.iter().copied().collect::<BTreeSet<_>>().len(), 120);
    let a5: BTreeSet<_> = ps.iter().copied().filter(|p| even(*p)).collect();
    assert_eq!(a5.len(), 60);
    let mut image = BTreeSet::new();
    let (mut total, mut trivial, mut nontrivial) = (0, 0, 0);
    for &p in &ps {
        for &q in &ps {
            let c = comm(p, q);
            inc(&mut total);
            assert_eq!(c == I, then(p, q) == then(q, p));
            assert!(even(c));
            image.insert(c);
            if c == I { inc(&mut trivial); } else { inc(&mut nontrivial); }
        }
    }
    assert_eq!((total, trivial, nontrivial), (14_400, 840, 13_560));
    assert_ne!(nontrivial, 13_200);
    assert_eq!(image, a5);
    assert_eq!(comm(S, W), [1, 2, 0, 3, 4]);
    assert_eq!(comm(W, W), I);
    assert!(!even(S));
}

type R = [i8; 4];
const AX: R = [1, 2, 3, 4];

fn neg(x: i8) -> i8 {
    x.checked_neg().expect("sign overflow")
}
fn coord(x: i8) -> usize {
    usize::try_from(x.checked_abs().expect("magnitude overflow"))
        .expect("conversion").checked_sub(1).expect("zero axis")
}
fn act(r: R, x: i8) -> i8 {
    let v = r[coord(x)];
    if x < 0 { neg(v) } else { v }
}
fn follow(r: R, s: R) -> R {
    r.map(|x| act(s, x))
}
// Linear map defined by a -> b, b -> -a, identity off the plane.
fn turn(a: i8, b: i8) -> R {
    let i = coord(a);
    let j = coord(b);
    assert_ne!(i, j);
    let mut r = AX;
    r[i] = if a > 0 { b } else { neg(b) };
    r[j] = if b > 0 { neg(a) } else { a };
    r
}

#[test]
fn checked_turn_census() {
    let mut labels = Vec::new();
    for i in AX {
        for j in AX {
            if i < j {
                for a in [i, neg(i)] {
                    for b in [j, neg(j)] {
                        let r = turn(a, b);
                        let ri = turn(b, a);
                        assert_eq!(act(r, a), b);
                        assert_eq!(act(r, b), neg(a));
                        for k in AX {
                            if k != i && k != j { assert_eq!(act(r, k), k); }
                        }
                        assert_eq!(follow(r, ri), AX);
                        labels.push((r, ri));
                    }
                }
            }
        }
    }
    assert_eq!(labels.len(), 24);
    let distinct: BTreeSet<_> = labels.iter().map(|v| v.0).collect();
    assert_eq!(distinct.len(), 12);
    for r in distinct {
        assert_eq!(labels.iter().filter(|v| v.0 == r).count(), 2);
    }
    let (mut total, mut trivial, mut nontrivial) = (0, 0, 0);
    for &(r, ri) in &labels {
        for &(s, si) in &labels {
            let c = follow(follow(r, s), follow(ri, si));
            inc(&mut total);
            assert_eq!(c == AX, follow(r, s) == follow(s, r));
            if c == AX { inc(&mut trivial); } else { inc(&mut nontrivial); }
        }
    }
    assert_eq!((total, trivial, nontrivial), (576, 192, 384));
    let c = follow(follow(turn(1, 2), turn(1, 3)),
                   follow(turn(2, 1), turn(3, 1)));
    assert_eq!(act(c, 2), neg(1));
}

// Returns None unless the signed steps compose and close at the start.
fn loop_tally(src: [usize; 2], tgt: [usize; 2], start: usize,
              w: &[(usize, bool)]) -> Option<[i32; 2]> {
    let mut u = start;
    let mut t = [0_i32; 2];
    for &(e, forward) in w {
        let (s, v) = if forward { (src[e], tgt[e]) } else { (tgt[e], src[e]) };
        if u != s { return None; }
        u = v;
        t[e] = if forward { t[e].checked_add(1) } else { t[e].checked_sub(1) }
            .expect("tally overflow");
    }
    if u == start { Some(t) } else { None }
}

#[test]
fn checked_word() {
    let w = [(0, true), (1, true), (0, false), (1, false)];
    assert_eq!(loop_tally([0, 0], [0, 0], 0, &w), Some([0, 0]));
    assert_eq!(loop_tally([0, 0], [0, 0], 0, &w[..3]), Some([0, 1]));
    assert_eq!(loop_tally([0, 0], [1, 1], 0, &w), None);
}

fn cost(s: P, t: P, q: usize, mixed: bool) -> bool {
    I.iter().all(|&x| I.iter().all(|&u| {
        let (a, b) = if mixed {
            (sub5(s[x], s[0]), sub5(W[t[u]], W[t[0]]))
        } else {
            (s[x], W[t[u]])
        };
        mul5(a, b) == mul5(q, mul5(x, u))
    }))
}

#[test]
fn checked_double_coset_and_costs() {
    let ps = perms();
    let mut aff = BTreeSet::new();
    for a in 1..5 {
        for b in I { aff.insert(I.map(|x| add5(mul5(a, x), b))); }
    }
    assert_eq!(aff.len(), 20);
    assert!(aff.contains(&I) && !aff.contains(&W) && !aff.contains(&S));
    let mut awa = BTreeSet::new();
    for &a in &aff {
        for &b in &aff { awa.insert(then(then(a, W), b)); }
    }
    assert_eq!(awa.len(), 100);
    assert!(awa.is_disjoint(&aff));
    assert_eq!(aff.union(&awa).count(), 120);

    assert!(cost(I, inv(W), 1, false));
    assert!(!cost(I, I, 1, true));
    let (mut exact, mut mixed, mut any_unit) = (0, 0, 0);
    for &s in &ps {
        assert!(!(1..5).any(|q| cost(s, s, q, true)));
        for &t in &ps {
            if cost(s, t, 1, false) { inc(&mut exact); }
            if cost(s, t, 1, true) { inc(&mut mixed); }
            if (1..5).any(|q| cost(s, t, q, true)) { inc(&mut any_unit); }
        }
    }
    assert_eq!((exact, mixed, any_unit), (4, 100, 400));
}
