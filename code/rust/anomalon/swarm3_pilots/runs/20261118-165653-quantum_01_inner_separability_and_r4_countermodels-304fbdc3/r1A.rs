fn add(x: i64, y: i64) -> i64 { x.checked_add(y).expect("add overflow") }
fn sub(x: i64, y: i64) -> i64 { x.checked_sub(y).expect("sub overflow") }
fn mul(x: i64, y: i64) -> i64 { x.checked_mul(y).expect("mul overflow") }
fn neg(x: i64) -> i64 { x.checked_neg().expect("neg overflow") }
fn abs(x: i64) -> i64 { x.checked_abs().expect("abs overflow") }
fn sq(x: i64) -> i64 { mul(x, x) }

fn gcd(x: i64, y: i64) -> i64 {
    let (mut a, mut b) = (abs(x), abs(y));
    while b != 0 {
        let r = a.checked_rem(b).expect("remainder refused");
        a = b;
        b = r;
    }
    a
}

fn form(a: i64, d: i64, c: i64, m: i64, n: i64) -> i64 {
    add(add(mul(a, sq(m)), mul(d, mul(m, n))), mul(c, sq(n)))
}

#[test]
fn checked_census() {
    // Total, PSD, PD, keeps, coprime, split, PSD keeps, PD keeps,
    // PSD coprime, PD coprime, keeps coprime, PD keeps coprime,
    // PD keeps coprime nonsplit, keeps coprime split, PD keeps coprime split.
    let mut counts = [0_i64; 15];
    for a in neg(4)..=4 {
        for d in neg(4)..=4 {
            for c in neg(4)..=4 {
                let disc = sub(mul(4, mul(a, c)), sq(d));
                let psd = a >= 0 && c >= 0 && disc >= 0;
                let pd = a > 0 && c > 0 && disc > 0;
                let keep = c == sub(a, d);
                let coprime = gcd(gcd(a, c), d) == 1;
                let split = d == 0;
                let flags = [
                    true, psd, pd, keep, coprime, split, psd && keep,
                    pd && keep, psd && coprime, pd && coprime,
                    keep && coprime, pd && keep && coprime,
                    pd && keep && coprime && !split,
                    keep && coprime && split,
                    pd && keep && coprime && split,
                ];
                for (count, yes) in counts.iter_mut().zip(flags) {
                    if yes { *count = add(*count, 1); }
                }
                let mut grid_keep = true;
                for m in neg(2)..=2 {
                    for n in neg(2)..=2 {
                        let value = form(a, d, c, m, n);
                        if psd { assert!(value >= 0); }
                        if pd && (m, n) != (0, 0) { assert!(value > 0); }
                        grid_keep &= form(a, d, c, add(m, n), sub(m, n))
                            == mul(2, value);
                    }
                }
                assert_eq!(grid_keep, keep);
            }
        }
    }
    assert_eq!(
        counts,
        [729, 137, 120, 61, 578, 81, 17, 16, 109, 99, 36, 11, 10, 2, 1]
    );
    assert_eq!(sub(mul(4, mul(1, 2)), sq(neg(1))), 7);
    assert_eq!(sub(1, neg(1)), 2);
    assert_eq!(gcd(gcd(1, neg(1)), 2), 1);
    assert_eq!(form(1, neg(1), 2, 1, 1), 2);
    assert_eq!(add(form(1, neg(1), 2, 1, 0), form(1, neg(1), 2, 0, 1)), 3);
    assert!(sub(mul(4, mul(1, 1)), sq(3)) < 0);
    assert_eq!(sub(mul(4, mul(1, 1)), sq(2)), 0);
    assert_eq!(gcd(gcd(2, 0), 2), 2);
}

fn count_once(origins: &[i64]) -> i64 {
    let mut seen = Vec::new();
    for &origin in origins {
        if !seen.contains(&origin) { seen.push(origin); }
    }
    i64::try_from(seen.len()).expect("count does not fit i64")
}

#[test]
fn checked_duplicate_identity_does_not_break_mix() {
    let axis: Vec<i64> = (0..form(1, neg(1), 2, 1, 0)).collect();
    let mixed: Vec<i64> = (0..form(1, neg(1), 2, 1, 1)).collect();
    assert_eq!(count_once(&axis), 1);
    assert_eq!(count_once(&mixed), 2);
    assert_eq!(count_once(&[0, 0]), count_once(&axis));
    assert_eq!(count_once(&[0, 0, 1]), count_once(&mixed));
    assert_eq!(count_once(&mixed), mul(2, count_once(&axis)));
}

type Pair = (i64, i64);
fn pair_add(u: Pair, v: Pair) -> Pair { (add(u.0, v.0), add(u.1, v.1)) }
fn pair_neg(u: Pair) -> Pair { (neg(u.0), neg(u.1)) }
fn smul(k: i64, u: Pair) -> Pair { (mul(k, u.0), mul(k, u.1)) }
fn norm(u: Pair) -> i64 { sq(add(abs(u.0), abs(u.1))) }
fn probe(u: Pair, v: Pair, p: i64, q: i64) -> (i64, i64) {
    (norm(pair_add(smul(q, u), smul(p, v))), mul(sq(q), norm(u)))
}

#[test]
fn checked_l1_comparison() {
    let u = (1, 0);
    let w = (0, 1);
    let v = (1, neg(1));
    assert_eq!(add(norm(pair_add(u, w)), norm(pair_add(u, pair_neg(w)))), 8);
    assert_eq!(mul(2, add(norm(u), norm(w))), 4);
    let mut reverse_failures = 0;
    for q in 1..=8 {
        for p in neg(8)..=8 {
            let (lhs, rhs) = probe(u, v, p, q);
            assert!(lhs >= rhs);
            let (lhs, rhs) = probe(v, u, p, q);
            if lhs < rhs { reverse_failures = add(reverse_failures, 1); }
        }
    }
    assert_eq!(reverse_failures, 36);
    assert_eq!(probe(v, u, neg(1), 1), (1, 4));
}
