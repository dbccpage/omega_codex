type Z = i64;
type Pair = (Z, Z);

fn add(a: Z, b: Z) -> Z { a.checked_add(b).expect("add overflow") }
fn sub(a: Z, b: Z) -> Z { a.checked_sub(b).expect("sub overflow") }
fn mul(a: Z, b: Z) -> Z { a.checked_mul(b).expect("mul overflow") }
fn neg(a: Z) -> Z { a.checked_neg().expect("neg overflow") }
fn mag(a: Z) -> Z { a.checked_abs().expect("abs overflow") }
fn sq(a: Z) -> Z { mul(a, a) }

fn gcd(x: Z, y: Z) -> Z {
    let (mut a, mut b) = (mag(x), mag(y));
    while b != 0 {
        let r = a.checked_rem(b).expect("remainder refused");
        a = b;
        b = r;
    }
    a
}

fn form(a: Z, d: Z, c: Z, (m, n): Pair) -> Z {
    add(add(mul(a, sq(m)), mul(d, mul(m, n))), mul(c, sq(n)))
}

fn flags(a: Z, d: Z, c: Z) -> [bool; 10] {
    let h = sub(mul(4, mul(a, c)), sq(d));
    let psd = a >= 0 && c >= 0 && h >= 0;
    let pd = a > 0 && c > 0 && h > 0;
    let mix = c == sub(a, d);
    let cop = gcd(gcd(a, c), d) == 1;
    let split = d == 0;
    [true, psd, pd, mix, cop, split, psd && mix, pd && mix,
     pd && mix && cop, pd && mix && cop && split]
}

fn census(r: Z) -> [Z; 10] {
    let mut counts = [0; 10];
    for a in neg(r)..=r {
        for d in neg(r)..=r {
            for c in neg(r)..=r {
                for (v, yes) in counts.iter_mut().zip(flags(a, d, c)) {
                    if yes { *v = add(*v, 1); }
                }
            }
        }
    }
    counts
}

#[test]
fn checked_census() {
    assert_eq!(census(0), [1,1,0,1,0,1,1,0,0,0]);
    assert_eq!(census(4), [729,137,120,61,578,81,17,16,11,1]);
    assert_eq!(flags(1,neg(1),2),
               [true,true,true,true,true,false,true,true,true,false]);
    assert!(!flags(1,3,1)[1]);
    assert!(flags(1,2,1)[1]);
    assert!(!flags(1,2,1)[2]);
    assert!(!flags(2,0,2)[4]);
    assert!(!flags(0,1,1)[1]);
}

fn mixed((m, n): Pair) -> Pair { (add(m,n), sub(m,n)) }
fn qc(z: Pair) -> Z { form(1,neg(1),2,z) }
fn reports(z: Pair) -> Vec<Z> { (0..qc(z)).rev().collect() }
fn count(ids: &[Z]) -> Z {
    let origins: std::collections::BTreeSet<Z> = ids.iter().copied().collect();
    Z::try_from(origins.len()).expect("count overflow")
}

#[test]
fn checked_count_once() {
    assert_eq!(count(&reports((0,0))), 0);
    assert_eq!(reports((1,0)), vec![0]);
    assert_eq!(reports((1,1)), vec![1,0]);
    assert_eq!(count(&[0,0]), 1);
    assert_eq!(add(qc((1,0)), qc((0,1))), 3);
    for m in neg(4)..=4 {
        for n in neg(4)..=4 {
            let z = (m,n);
            let ids = reports(z);
            let w = count(&ids);
            assert_eq!(w, qc(z));
            assert_eq!(w == 0, z == (0,0));
            assert_eq!(mul(4,w), add(sq(sub(mul(2,m),n)), mul(7,sq(n))));
            if let Some(&r) = ids.first() {
                let mut dup = vec![r];
                dup.extend_from_slice(&ids);
                assert_eq!(count(&dup), w);
            }
            assert_eq!(count(&reports(mixed(z))), mul(2,w));
        }
    }
}

fn plus(u: Pair, v: Pair) -> Pair { (add(u.0,v.0), add(u.1,v.1)) }
fn scale(k: Z, u: Pair) -> Pair { (mul(k,u.0), mul(k,u.1)) }
fn norm(u: Pair) -> Z { sq(add(mag(u.0), mag(u.1))) }
fn probe(u: Pair, v: Pair, p: Z, q: Z) -> (Z,Z) {
    (norm(plus(scale(q,u), scale(p,v))), mul(sq(q), norm(u)))
}

#[test]
fn checked_pair_cost() {
    let u = (1,0);
    let w = (0,1);
    let v = (1,neg(1));
    assert_eq!(add(norm(plus(u,w)), norm(plus(u,scale(neg(1),w)))), 8);
    assert_eq!(mul(2,add(norm(u),norm(w))), 4);
    let mut fails = 0;
    for q in 1..=8 {
        for p in neg(8)..=8 {
            let (x,y) = probe(u,v,p,q);
            assert!(x >= y);
            let (x,y) = probe(v,u,p,q);
            assert_eq!(x < y, neg(mul(2,q)) < p && p < 0);
            if x < y { fails = add(fails,1); }
        }
    }
    assert_eq!(fails, 48);
    assert_eq!(probe(v,u,neg(1),1), (1,4));
    assert_eq!(probe(v,u,neg(2),1), (4,4));
    assert_eq!(probe(v,u,0,1), (4,4));
}
