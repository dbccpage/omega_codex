fn add(a: usize, b: usize) -> usize {
    a.checked_add(b).expect("addition overflow")
}

fn mul(a: usize, b: usize) -> usize {
    a.checked_mul(b).expect("multiplication overflow")
}

fn pow(a: usize, b: usize) -> usize {
    a.checked_pow(u32::try_from(b).expect("exponent out of range"))
        .expect("power overflow")
}

fn digits(mut code: usize, base: usize, len: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        out.push(code.checked_rem(base).expect("invalid remainder"));
        code = code.checked_div(base).expect("invalid division");
    }
    assert_eq!(code, 0);
    out
}

fn involutions(n: usize) -> Vec<Vec<usize>> {
    (0..pow(n, n))
        .map(|c| digits(c, n, n))
        .filter(|p| (0..n).all(|x| p[p[x]] == x))
        .collect()
}

fn cell(r: usize, n: usize, x: usize, y: usize) -> bool {
    let shift = u32::try_from(add(mul(n, x), y)).expect("shift out of range");
    r.checked_shr(shift).expect("invalid shift") & 1 == 1
}

fn invariant(r: usize, a: &[usize], b: &[usize]) -> bool {
    let n = b.len();
    (0..a.len()).all(|x| (0..n).all(|y| cell(r, n, x, y) == cell(r, n, a[x], b[y])))
}

fn selectors(r: usize, a: &[usize], b: &[usize]) -> usize {
    let n = b.len();
    let mut count = 0;
    for code in 0..pow(n, a.len()) {
        let f = digits(code, n, a.len());
        if (0..a.len()).all(|x| cell(r, n, x, f[x]) && f[a[x]] == b[f[x]]) {
            count = add(count, 1);
        }
    }
    count
}

#[derive(Debug, Default, PartialEq, Eq)]
struct Census {
    relations: usize,
    single: usize,
    single_fail: usize,
    pairs: usize,
    blocked: usize,
}

fn census(n: usize) -> Census {
    let mut c = Census::default();
    let targets = involutions(n);
    for i in 1..=2 {
        for a in involutions(i) {
            for b in &targets {
                for r in 0..pow(2, mul(i, n)) {
                    if !invariant(r, &a, b) {
                        continue;
                    }
                    c.relations = add(c.relations, 1);
                    let mut single = true;
                    let mut pair = true;
                    for x in 0..i {
                        let mut row = 0;
                        for y in 0..n {
                            if cell(r, n, x, y) {
                                row = add(row, 1);
                            }
                        }
                        single &= row == 1;
                        pair &= row == 2;
                    }
                    if single {
                        c.single = add(c.single, 1);
                        if selectors(r, &a, b) != 1 {
                            c.single_fail = add(c.single_fail, 1);
                        }
                    }
                    if pair {
                        c.pairs = add(c.pairs, 1);
                        if selectors(r, &a, b) == 0 {
                            c.blocked = add(c.blocked, 1);
                        }
                    }
                }
            }
        }
    }
    c
}

#[test]
fn smallest_exhaustive() {
    let a = [0];
    let id = [0, 1];
    let flip = [1, 0];
    let id_expected = [0, 1, 1, 2];
    let flip_invariant = [true, false, false, true];
    for r in 0..4 {
        assert!(invariant(r, &a, &id));
        assert_eq!(selectors(r, &a, &id), id_expected[r]);
        assert_eq!(invariant(r, &a, &flip), flip_invariant[r]);
        assert_eq!(selectors(r, &a, &flip), 0);
    }
    assert_eq!(census(2), Census {
        relations: 34, single: 10, single_fail: 0, pairs: 6, blocked: 2,
    });
}

#[test]
fn larger_census_and_transport_control() {
    assert_eq!(involutions(3).len(), 4);
    assert_eq!(involutions(4).len(), 10);
    assert_eq!(census(3), Census {
        relations: 164, single: 30, single_fail: 0, pairs: 30, blocked: 6,
    });
    assert_eq!(census(4), Census {
        relations: 924, single: 96, single_fail: 0, pairs: 156, blocked: 42,
    });
    let flip = [1, 0];
    assert!(invariant(0b1001, &flip, &flip));
    assert_eq!(selectors(0b1001, &flip, &flip), 1);
    assert!(invariant(0b1111, &flip, &flip));
    assert_eq!(selectors(0b1111, &flip, &flip), 2);
    assert!(!invariant(0b0101, &flip, &flip));
    assert_eq!(selectors(0b0101, &flip, &flip), 0);
}
