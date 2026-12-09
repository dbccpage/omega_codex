use std::collections::BTreeSet;

type P = [usize; 5];
const ID: P = [0, 1, 2, 3, 4];
const S: P = [1, 0, 2, 3, 4];
const W: P = [0, 2, 1, 3, 4];

fn inc(n: &mut usize) {
    *n = (*n).checked_add(1).expect("count overflow");
}

fn plus(x: usize, y: usize) -> usize {
    x.checked_add(y).unwrap().checked_rem(5).unwrap()
}
fn minus(x: usize, y: usize) -> usize {
    x.checked_add(5).unwrap().checked_sub(y).unwrap().checked_rem(5).unwrap()
}
fn times(x: usize, y: usize) -> usize {
    x.checked_mul(y).unwrap().checked_rem(5).unwrap()
}

fn perms() -> Vec<P> {
    fn rec(i: usize, p: &mut P, out: &mut Vec<P>) {
        if i == p.len() {
            out.push(*p);
            return;
        }
        for j in i..p.len() {
            p.swap(i, j);
            rec(i.checked_add(1).unwrap(), p, out);
            p.swap(i, j);
        }
    }
    let mut out = Vec::new();
    let mut p = ID;
    rec(0, &mut p, &mut out);
    out
}

fn then(p: P, q: P) -> P {
    p.map(|x| q[x])
}
fn inv(p: P) -> P {
    let mut q = ID;
    for (i, x) in p.into_iter().enumerate() {
        q[x] = i;
    }
    q
}
fn comm(p: P, q: P) -> P {
    then(then(p, q), then(inv(p), inv(q)))
}
fn even(p: P) -> bool {
    let mut ans = true;
    for i in ID {
        for j in ID {
            if i < j && p[i] > p[j] {
                ans = !ans;
            }
        }
    }
    ans
}

#[test]
fn three_inputs() {
    let mut fits_two = Vec::new();
    for a in ID {
        for b in ID {
            let f = |x| plus(times(a, x), b);
            if f(0) == S[0] && f(1) == S[1] {
                fits_two.push((a, b));
                assert_eq!(f(2), 4);
                assert_ne!(f(2), S[2]);
            }
        }
    }
    assert_eq!(fits_two, vec![(4, 1)]);
}

#[test]
fn s5_census() {
    let ps = perms();
    assert_eq!(ps.len(), 120);
    assert_eq!(ps.iter().copied().collect::<BTreeSet<_>>().len(), 120);
    let a5: BTreeSet<_> = ps.iter().copied().filter(|p| even(*p)).collect();
    assert_eq!(a5.len(), 60);
    let mut image = BTreeSet::new();
    let (mut total, mut trivial, mut nontrivial) = (0, 0, 0);
    for &p in &ps {
        for &q in &ps {
            inc(&mut total);
            let c = comm(p, q);
            assert_eq!(c == ID, then(p, q) == then(q, p));
            assert!(even(c));
            image.insert(c);
            if c == ID {
                inc(&mut trivial);
            } else {
                inc(&mut nontrivial);
            }
        }
    }
    assert_eq!((total, trivial, nontrivial), (14400, 840, 13560));
    assert_eq!(image, a5);
    assert_eq!(comm(S, W), [1, 2, 0, 3, 4]);
    assert!(!even(S));
}

#[test]
fn relabellings() {
    let ps = perms();
    let mut aff = BTreeSet::new();
    for a in 1..5 {
        for b in ID {
            aff.insert(ID.map(|x| plus(times(a, x), b)));
        }
    }
    assert_eq!(aff.len(), 20);
    assert!(aff.contains(&ID));
    assert!(!aff.contains(&S));
    assert!(!aff.contains(&W));
    let mut coset = BTreeSet::new();
    for &a in &aff {
        for &b in &aff {
            coset.insert(then(then(a, W), b));
        }
    }
    assert_eq!(coset.len(), 100);
    assert!(coset.is_disjoint(&aff));

    let (mut exact, mut shared, mut mixed, mut shared_mixed) = (0, 0, 0, 0);
    for &s in &ps {
        for &t in &ps {
            let v = then(t, W);
            let eq = ID.iter().all(|&x| ID.iter().all(|&u|
                times(s[x], v[u]) == times(x, u)));
            let eq_mixed = ID.iter().all(|&x| ID.iter().all(|&u|
                times(minus(s[x], s[0]), minus(v[u], v[0])) == times(x, u)));
            if eq {
                inc(&mut exact);
                if s == t { inc(&mut shared); }
            }
            if eq_mixed {
                inc(&mut mixed);
                if s == t { inc(&mut shared_mixed); }
            }
            if s == ID && t == W { assert!(eq); }
        }
    }
    assert_eq!((exact, shared, mixed, shared_mixed), (4, 0, 100, 0));
}

// A signed coordinate map is stored by its images of the positive axes.
type R = [i8; 4];
const AX: R = [1, 2, 3, 4];

fn turn(i: usize, j: usize, sign: i8) -> R {
    assert!(i != j && (sign == 1 || sign == -1));
    let mut r = AX;
    r[i] = AX[j].checked_mul(sign).unwrap();
    r[j] = AX[i].checked_mul(sign).unwrap().checked_neg().unwrap();
    r
}
fn follow(r: R, s: R) -> R {
    r.map(|v| {
        let k = usize::try_from(v.checked_abs().unwrap()).unwrap()
            .checked_sub(1).unwrap();
        if v < 0 { s[k].checked_neg().unwrap() } else { s[k] }
    })
}

#[test]
fn turn_labels() {
    let mut labels = Vec::new();
    for i in 0..4 {
        for j in 0..4 {
            if i != j {
                for sign in [1i8, -1i8] {
                    let r = turn(i, j, sign);
                    let back = turn(i, j, sign.checked_neg().unwrap());
                    assert_eq!(follow(r, back), AX);
                    labels.push((r, back));
                }
            }
        }
    }
    assert_eq!(labels.len(), 24);
    let (mut total, mut trivial, mut nontrivial) = (0, 0, 0);
    for &(r, ri) in &labels {
        for &(s, si) in &labels {
            inc(&mut total);
            let c = follow(follow(r, s), follow(ri, si));
            assert_eq!(c == AX, follow(r, s) == follow(s, r));
            if c == AX { inc(&mut trivial); } else { inc(&mut nontrivial); }
        }
    }
    assert_eq!((total, trivial, nontrivial), (576, 192, 384));
    let c = follow(follow(turn(0, 1, 1), turn(0, 2, 1)),
                   follow(turn(0, 1, -1), turn(0, 2, -1)));
    assert_eq!(c[1], -1);
    assert_ne!(c[1], AX[1]);
}
