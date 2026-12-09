// rustc --edition 2021 --test stage8_problem2.rs
fn add(a: usize, b: usize) -> usize {
    a.checked_add(b).expect("addition overflow")
}
fn mul(a: usize, b: usize) -> usize {
    a.checked_mul(b).expect("multiplication overflow")
}
fn sub(a: usize, b: usize) -> usize {
    a.checked_sub(b).expect("subtraction underflow")
}
fn div(a: usize, b: usize) -> usize {
    a.checked_div(b).expect("division refused")
}
fn rem(a: usize, b: usize) -> usize {
    a.checked_rem(b).expect("remainder refused")
}
fn pow(a: usize, n: usize) -> usize {
    (0..n).fold(1, |p, _| mul(p, a))
}
fn bit(mask: usize, k: usize) -> bool {
    let s = u32::try_from(k).expect("shift conversion refused");
    let b = 1usize.checked_shl(s).expect("shift refused");
    mask & b != 0
}
fn bump(x: &mut usize) {
    *x = add(*x, 1);
}
fn pairs(n: usize) -> Vec<(usize, usize)> {
    (0..n).flat_map(|i| (add(i, 1)..n).map(move |j| (i, j))).collect()
}

type Probe = (usize, usize, bool);

fn cls(t: &[Probe], x: usize) -> usize {
    match t.split_first() {
        None => x,
        Some((&(u, v, yes), tail)) => {
            let a = cls(tail, x);
            if yes && a == cls(tail, v) { cls(tail, u) } else { a }
        }
    }
}
fn closure(t: &[Probe], x: usize, y: usize) -> bool {
    cls(t, x) == cls(t, y)
}
fn lookup(t: &[Probe], x: usize, y: usize) -> bool {
    x == y || t.iter().any(|&(u, v, yes)| {
        yes && ((x == u && y == v) || (x == v && y == u))
    })
}
fn partitions(n: usize) -> Vec<Vec<usize>> {
    let mut ps = vec![Vec::new()];
    for _ in 0..n {
        let mut next = Vec::new();
        for p in ps {
            let fresh = p.iter().copied().max().map_or(0, |m| add(m, 1));
            for k in 0..=fresh {
                let mut q = p.clone();
                q.push(k);
                next.push(q);
            }
        }
        ps = next;
    }
    ps
}
fn consistent(t: &[Probe], p: &[usize]) -> bool {
    t.iter().all(|&(u, v, yes)| (p[u] == p[v]) == yes)
}
fn all_pairs(n: usize, f: impl Fn(usize, usize) -> bool) -> bool {
    (0..n).all(|i| (0..n).all(|j| f(i, j)))
}
fn probe_census_row(t: &[Probe], ps: &[Vec<usize>], n: usize)
    -> (usize, bool, bool, bool)
{
    let ok: Vec<_> = ps.iter().filter(|p| consistent(t, p)).collect();
    let fixes = ok.first().map_or(true, |p| {
        ok.iter().all(|q| all_pairs(n, |i, j| (p[i] == p[j]) == (q[i] == q[j])))
    });
    let sharp = ok.iter().all(|p| all_pairs(n, |i, j| closure(t, i, j) == (p[i] == p[j])));
    let lookup_sharp = ok.iter().all(|p| all_pairs(n, |i, j| lookup(t, i, j) == (p[i] == p[j])));
    (ok.len(), fixes, sharp, lookup_sharp)
}
fn nontransitive(t: &[Probe], n: usize) -> bool {
    (0..n).any(|x| (0..n).any(|y| (0..n).any(|z| {
        lookup(t, x, y) && lookup(t, y, z) && !lookup(t, x, z)
    })))
}

#[test]
fn checked_probe_census() {
    let ps = partitions(3);
    assert_eq!(ps.len(), 5);
    let mut satisfiable = 0;
    let mut literal_fixes = 0;
    let mut literal_sharp = 0;
    let mut unique = 0;
    let mut lookup_failures = 0;
    let mut raw_nontransitive = 0;
    let mut consistent_nontransitive = 0;
    for mut code in 0..pow(3, 3) {
        let mut t = Vec::new();
        for (u, v) in pairs(3) {
            match rem(code, 3) {
                0 => (),
                1 => t.push((u, v, true)),
                2 => t.push((u, v, false)),
                _ => unreachable!(),
            }
            code = div(code, 3);
        }
        let (m, fixes, sharp, lookup_sharp) = probe_census_row(&t, &ps, 3);
        assert_eq!(fixes, sharp);
        assert_eq!(fixes, m <= 1);
        if m != 0 { bump(&mut satisfiable); }
        if fixes { bump(&mut literal_fixes); }
        if sharp { bump(&mut literal_sharp); }
        if m == 1 {
            bump(&mut unique);
            if !lookup_sharp {
                assert_eq!(t.len(), 2);
                assert!(t.iter().all(|e| e.2));
                bump(&mut lookup_failures);
            }
        }
        if nontransitive(&t, 3) {
            bump(&mut raw_nontransitive);
            if m != 0 { bump(&mut consistent_nontransitive); }
        }
    }
    assert_eq!((satisfiable, literal_fixes, literal_sharp, unique), (24, 17, 17, 14));
    assert_eq!((lookup_failures, raw_nontransitive, consistent_nontransitive), (3, 6, 3));

    let chain = [(0, 1, true), (1, 2, true)];
    assert!(chain.len() < 3);
    assert_eq!(probe_census_row(&chain, &ps, 3), (1, true, true, false));
    assert!(!lookup(&chain, 0, 2));
    let bridge = [(0, 2, true), (1, 2, true)];
    assert_eq!(probe_census_row(&bridge, &ps, 2), (1, true, true, false));
    let restricted: Vec<_> = bridge.iter().copied().filter(|e| e.0 < 2 && e.1 < 2).collect();
    assert!(closure(&bridge, 0, 1));
    assert!(!closure(&restricted, 0, 1));

    let ps = partitions(4);
    assert_eq!(ps.len(), 15);
    let pp = pairs(4);
    let mut triples = 0;
    let mut trees = 0;
    for mask in 0..pow(2, pp.len()) {
        let t: Vec<_> = pp.iter().enumerate().filter(|(k, _)| bit(mask, *k))
            .map(|(_, &(u, v))| (u, v, true)).collect();
        if t.len() != 3 { continue; }
        bump(&mut triples);
        let tree = (0..4).all(|x| t.iter().any(|e| e.0 == x || e.1 == x));
        let (m, fixes, sharp, lookup_sharp) = probe_census_row(&t, &ps, 4);
        assert_eq!((fixes, sharp, lookup_sharp), (tree, tree, false));
        assert_eq!(m, if tree { 1 } else { 2 });
        if tree { bump(&mut trees); }
    }
    assert_eq!((triples, trees), (20, 16));
}

struct Regime {
    data: usize,
    forms: Vec<usize>,
    insts: Vec<(usize, Vec<usize>)>,
    rules: Vec<usize>,
}
fn wf(r: &Regime) -> bool {
    r.forms.iter().all(|&a| a >= 1)
        && r.rules.iter().all(|&f| f < r.forms.len())
        && r.insts.iter().all(|(f, xs)| {
            r.forms.get(*f) == Some(&xs.len()) && xs.iter().all(|&x| x < r.data)
        })
}
fn derives(r: &Regime, f: usize, xs: &[usize]) -> bool {
    r.rules.contains(&f) || r.insts.iter().any(|(g, ys)| *g == f && ys.as_slice() == xs)
}
fn unary(r: &Regime, i: usize, j: usize) -> bool {
    (0..r.forms.len()).any(|f| derives(r, f, &[i]) != derives(r, f, &[j]))
}
fn dec_slots(mut code: usize, radix: usize, len: usize) -> Vec<Option<usize>> {
    (0..len).map(|_| {
        let digit = rem(code, radix);
        code = div(code, radix);
        if digit == 0 { None } else { Some(sub(digit, 1)) }
    }).collect()
}
fn separable(r: &Regime, i: usize, j: usize) -> bool {
    let radix = add(r.data, 1);
    r.forms.iter().enumerate().any(|(f, &a)| {
        (0..pow(radix, a)).any(|code| {
            let slots = dec_slots(code, radix, a);
            if !slots.contains(&None) { return false; }
            let x: Vec<_> = slots.iter().map(|s| s.unwrap_or(i)).collect();
            let y: Vec<_> = slots.iter().map(|s| s.unwrap_or(j)).collect();
            derives(r, f, &x) != derives(r, f, &y)
        })
    })
}
fn subset(xs: &[(usize, Vec<usize>)], mask: usize) -> Vec<(usize, Vec<usize>)> {
    xs.iter().enumerate().filter(|(k, _)| bit(mask, *k))
        .map(|(_, x)| (*x).clone()).collect()
}

#[test]
fn checked_rung_census() {
    let reqs = pairs(3);
    for (forms, expected) in [(1, 16), (2, 128)] {
        let universe: Vec<_> = (0..forms)
            .flat_map(|f| (0..3).map(move |d| (f, vec![d]))).collect();
        let mut regimes = 0;
        let mut discrepancy = 0;
        let mut aggregate_discrepancy = 0;
        for mask in 0..pow(2, universe.len()) {
            for uniform in [false, true] {
                let r = Regime {
                    data: 3, forms: vec![1; forms], insts: subset(&universe, mask),
                    rules: if uniform { (0..forms).collect() } else { vec![] },
                };
                assert!(wf(&r));
                bump(&mut regimes);
                for i in 0..3 {
                    for j in 0..3 {
                        if unary(&r, i, j) != separable(&r, i, j) { bump(&mut discrepancy); }
                    }
                }
                let u: Vec<_> = reqs.iter().map(|&(i, j)| unary(&r, i, j)).collect();
                let s: Vec<_> = reqs.iter().map(|&(i, j)| separable(&r, i, j)).collect();
                for rm in 0..pow(2, reqs.len()) {
                    for wanted in [false, true] {
                        let aggregate = |v: &[bool]| {
                            v.iter().enumerate().any(|(k, &b)| bit(rm, k) && b == wanted)
                        };
                        if aggregate(&u) != aggregate(&s) { bump(&mut aggregate_discrepancy); }
                    }
                }
            }
        }
        assert_eq!((regimes, discrepancy, aggregate_discrepancy), (expected, 0, 0));
    }

    let universe: Vec<_> = (0..3)
        .flat_map(|i| (0..3).map(move |j| (0, vec![i, j]))).collect();
    assert_eq!(pow(2, universe.len()), 512);
    let mut unordered = 0;
    let mut ordered = 0;
    let mut by_pair = vec![0; reqs.len()];
    for mask in 0..pow(2, universe.len()) {
        let r = Regime { data: 3, forms: vec![2], insts: subset(&universe, mask), rules: vec![] };
        assert!(wf(&r));
        for i in 0..3 {
            for j in 0..3 {
                assert!(!unary(&r, i, j));
                if separable(&r, i, j) { bump(&mut ordered); }
            }
        }
        for (k, &(i, j)) in reqs.iter().enumerate() {
            if separable(&r, i, j) {
                bump(&mut unordered);
                bump(&mut by_pair[k]);
            }
        }
    }
    assert_eq!(by_pair, [496, 496, 496]);
    assert_eq!((unordered, ordered), (1488, 2976));

    let binary = Regime { data: 2, forms: vec![2], insts: vec![(0, vec![0, 0])], rules: vec![] };
    assert!(wf(&binary) && separable(&binary, 0, 1) && !unary(&binary, 0, 1));
    let malformed = Regime { data: 2, forms: vec![2], insts: vec![(0, vec![0])], rules: vec![] };
    assert!(!wf(&malformed) && unary(&malformed, 0, 1) && !separable(&malformed, 0, 1));
}
