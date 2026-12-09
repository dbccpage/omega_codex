type Z = i64;

fn add(x: Z, y: Z) -> Z { x.checked_add(y).expect("add overflow") }
fn sub(x: Z, y: Z) -> Z { x.checked_sub(y).expect("sub overflow") }
fn mul(x: Z, y: Z) -> Z { x.checked_mul(y).expect("mul overflow") }
fn neg(x: Z) -> Z { x.checked_neg().expect("neg overflow") }
fn mag(x: Z) -> Z { x.checked_abs().expect("abs overflow") }
fn sq(x: Z) -> Z { mul(x, x) }

fn gcd(x: Z, y: Z) -> Z {
    let (mut a, mut b) = (mag(x), mag(y));
    while b != 0 {
        let r = a.checked_rem(b).expect("remainder refused");
        a = b;
        b = r;
    }
    a
}

fn form(a: Z, d: Z, c: Z, m: Z, n: Z) -> Z {
    add(add(mul(a, sq(m)), mul(d, mul(m, n))), mul(c, sq(n)))
}

fn flags(a: Z, d: Z, c: Z) -> [bool; 10] {
    let det4 = sub(mul(4, mul(a, c)), sq(d));
    let psd = a >= 0 && c >= 0 && det4 >= 0;
    let pd = a > 0 && det4 > 0;
    let mix = c == sub(a, d);
    let cop = gcd(gcd(a, c), d) == 1;
    let split = d == 0;
    assert_eq!(mix, form(a, d, c, 1, 1) == mul(2, form(a, d, c, 1, 0)));
    assert_eq!(cop, gcd(gcd(a, c), form(a, d, c, 1, 1)) == 1);
    [true, psd, pd, mix, cop, split, psd && mix, pd && mix,
     pd && mix && cop, pd && mix && cop && split]
}

fn census(r: Z) -> [Z; 10] {
    let mut out = [0; 10];
    for a in neg(r)..=r {
        for d in neg(r)..=r {
            for c in neg(r)..=r {
                for (v, flag) in out.iter_mut().zip(flags(a, d, c)) {
                    if flag { *v = add(*v, 1); }
                }
            }
        }
    }
    out
}

#[test]
fn census_exact() {
    assert_eq!(census(0), [1,1,0,1,0,1,1,0,0,0]);
    assert_eq!(census(4), [729,137,120,61,578,81,17,16,11,1]);
    assert_eq!(flags(1,-1,2),
               [true,true,true,true,true,false,true,true,true,false]);
    assert!(!flags(1,3,1)[1]);
    assert!(flags(1,2,1)[1]);
    assert!(!flags(1,2,1)[2]);
    assert!(!flags(2,0,2)[4]);
}

fn count(ids: &[Z]) -> Z {
    let seen: std::collections::BTreeSet<Z> = ids.iter().copied().collect();
    Z::try_from(seen.len()).expect("count overflow")
}
fn reports(m: Z, n: Z) -> Vec<Z> {
    (0..add(sq(m), sq(n))).rev().collect()
}

#[test]
fn count_and_mix() {
    assert_eq!(count(&[]), 0);
    assert_eq!(count(&[0,0]), 1);
    assert_eq!(reports(1,0), vec![0]);
    assert_eq!(reports(1,1), vec![1,0]);
    for m in -4..=4 {
        for n in -4..=4 {
            let ids = reports(m,n);
            let w = count(&ids);
            if let Some(&r) = ids.first() {
                let mut dup = vec![r];
                dup.extend_from_slice(&ids);
                assert_eq!(count(&dup), w);
            }
            assert_eq!(count(&reports(add(m,n),sub(m,n))), mul(2,w));
            let v = form(1,-1,2,m,n);
            assert_eq!(mul(4,v), add(sq(sub(mul(2,m),n)),mul(7,sq(n))));
            assert_eq!(form(1,-1,2,add(m,n),sub(m,n)),mul(2,v));
        }
    }
    assert_eq!(form(1,-1,2,1,1),2);
    assert_eq!(add(form(1,-1,2,1,0),form(1,-1,2,0,1)),3);
}

fn norm(x: Z, y: Z) -> Z { sq(add(mag(x),mag(y))) }

#[test]
fn pair_probes() {
    let lhs = add(norm(1,1),norm(1,-1));
    let rhs = mul(2,add(norm(1,0),norm(0,1)));
    assert_eq!((lhs,rhs),(8,4));
    let mut forward_fail = 0;
    let mut reverse_fail = 0;
    for q in 1..=4 {
        for p in -4..=4 {
            if norm(add(q,p),neg(p)) < mul(sq(q),norm(1,0)) {
                forward_fail = add(forward_fail,1);
            }
            if norm(add(q,p),neg(q)) < mul(sq(q),norm(1,-1)) {
                reverse_fail = add(reverse_fail,1);
            }
        }
    }
    assert_eq!((forward_fail,reverse_fail),(0,12));
    assert_eq!((norm(add(1,-1),neg(1)),mul(sq(1),norm(1,-1))),(1,4));
}
