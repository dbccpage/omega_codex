use std::collections::{BTreeMap, HashSet};

fn add(a: usize, b: usize) -> usize {
    a.checked_add(b).expect("addition overflow")
}
fn mul(a: usize, b: usize) -> usize {
    a.checked_mul(b).expect("multiplication overflow")
}
fn div(a: usize, b: usize) -> usize {
    a.checked_div(b).expect("invalid division")
}
fn rem(a: usize, b: usize) -> usize {
    a.checked_rem(b).expect("invalid remainder")
}
fn pow(a: usize, n: usize) -> usize {
    (0..n).fold(1, |v, _| mul(v, a))
}
fn fact(n: usize) -> usize {
    (1..=n).fold(1, mul)
}
fn slot(n: usize, i: usize, j: usize) -> usize {
    add(mul(n, i), j)
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Obj {
    zero: Vec<bool>,
    table: Vec<usize>,
    observe: Vec<usize>,
}

fn words<T: Copy, F: FnMut(&[T])>(alph: &[Vec<T>], v: &mut Vec<T>, f: &mut F) {
    if v.len() == alph.len() {
        f(v);
        return;
    }
    for &r in &alph[v.len()] {
        v.push(r);
        words(alph, v, f);
        v.pop().expect("word stack");
    }
}

fn partitions<F: FnMut(&[usize])>(
    n: usize, labels: &mut Vec<usize>, blocks: usize, f: &mut F,
) {
    if labels.len() == n {
        f(labels);
        return;
    }
    for b in 0..=blocks {
        labels.push(b);
        partitions(n, labels, blocks.max(add(b, 1)), f);
        labels.pop().expect("partition stack");
    }
}

fn diff_objects(n: usize, m: usize, proper: bool) -> Vec<Obj> {
    assert!(n > 0 && m > 0);
    let mut ans = Vec::new();
    words(&vec![vec![false, true]; m], &mut Vec::new(), &mut |zero| {
        let yes: Vec<_> = (0..m).filter(|&r| zero[r]).collect();
        let no: Vec<_> = (0..m).filter(|&r| !zero[r]).collect();
        if yes.is_empty() || (proper && no.is_empty()) {
            return;
        }
        partitions(n, &mut Vec::new(), 0, &mut |s| {
            let mut alph = Vec::new();
            for i in 0..n {
                for j in 0..n {
                    alph.push(if s[i] == s[j] { yes.clone() } else { no.clone() });
                }
            }
            words(&alph, &mut Vec::new(), &mut |table| {
                ans.push(Obj { zero: zero.to_vec(), table: table.to_vec(), observe: vec![] });
            });
        });
    });
    ans
}

fn lawful(x: &Obj, n: usize, m: usize) -> bool {
    if x.zero.len() != m || x.table.len() != mul(n, n) ||
        !x.observe.is_empty() || x.table.iter().any(|&r| r >= m)
    {
        return false;
    }
    let z = |i, j| x.zero[x.table[slot(n, i, j)]];
    (0..n).all(|i| z(i, i)
        && (0..n).all(|j| z(i, j) == z(j, i)
            && (0..n).all(|k| !z(i, j) || !z(j, k) || z(i, k))))
}

fn diff_brute(n: usize, m: usize) -> HashSet<Obj> {
    let alph = vec![(0..m).collect::<Vec<_>>(); mul(n, n)];
    let mut ans = HashSet::new();
    words(&vec![vec![false, true]; m], &mut Vec::new(), &mut |zero| {
        words(&alph, &mut Vec::new(), &mut |table| {
            let x = Obj { zero: zero.to_vec(), table: table.to_vec(), observe: vec![] };
            if lawful(&x, n, m) {
                assert!(ans.insert(x));
            }
        });
    });
    ans
}

fn unary_objects(n: usize, m: usize) -> Vec<Obj> {
    let mut ans = Vec::new();
    let aa = vec![(0..n).collect::<Vec<_>>(); n];
    let oa = vec![(0..m).collect::<Vec<_>>(); n];
    words(&aa, &mut Vec::new(), &mut |a| {
        words(&oa, &mut Vec::new(), &mut |o| {
            ans.push(Obj { zero: vec![], table: a.to_vec(), observe: o.to_vec() });
        });
    });
    ans
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    fn go(n: usize, v: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if v.len() == n {
            out.push(v.clone());
        } else {
            for i in 0..n {
                if !v.contains(&i) {
                    v.push(i);
                    go(n, v, out);
                    v.pop().expect("permutation stack");
                }
            }
        }
    }
    let mut out = Vec::new();
    go(n, &mut Vec::new(), &mut out);
    assert_eq!(out.len(), fact(n));
    out
}

struct Action {
    n: usize,
    m: usize,
    diff: bool,
    pp: Vec<Vec<usize>>,
    qq: Vec<Vec<usize>>,
}

impl Action {
    fn new(n: usize, m: usize, diff: bool, readout_fixed: bool) -> Self {
        Self {
            n, m, diff, pp: permutations(n),
            qq: if readout_fixed { vec![(0..m).collect()] } else { permutations(m) },
        }
    }
    fn order(&self) -> usize {
        mul(self.pp.len(), self.qq.len())
    }
    fn image(&self, x: &Obj, p: &[usize], q: &[usize]) -> Obj {
        let mut y = x.clone();
        let n = self.n;
        if self.diff {
            for r in 0..self.m {
                y.zero[q[r]] = x.zero[r];
            }
            for i in 0..n {
                for j in 0..n {
                    y.table[slot(n, p[i], p[j])] = q[x.table[slot(n, i, j)]];
                }
            }
        } else {
            for i in 0..n {
                y.table[p[i]] = p[x.table[i]];
                y.observe[p[i]] = q[x.observe[i]];
            }
        }
        y
    }
    fn fixed_count(&self, x: &Obj) -> usize {
        let n = self.n;
        let mut k = 0;
        for p in &self.pp {
            for q in &self.qq {
                let fixed = if self.diff {
                    (0..self.m).all(|r| x.zero[q[r]] == x.zero[r]) &&
                    (0..n).all(|i| (0..n).all(|j|
                        x.table[slot(n, p[i], p[j])] == q[x.table[slot(n, i, j)]]))
                } else {
                    (0..n).all(|i| x.table[p[i]] == p[x.table[i]]
                        && x.observe[p[i]] == q[x.observe[i]])
                };
                if fixed {
                    k = add(k, 1);
                }
            }
        }
        k
    }
}

type Hist = BTreeMap<usize, usize>;
type Counts = (usize, usize, usize, usize, usize);

fn bump(h: &mut Hist, k: usize, weight: usize) {
    let bin = h.entry(k).or_insert(0);
    *bin = add(*bin, weight);
}

fn summarize(h: &Hist, group: usize) -> Counts {
    let (mut total, mut non_set, mut classes, mut max_aut) = (0, 0, 0, 0);
    for (&k, &v) in h {
        assert!(k > 0 && v > 0);
        assert_eq!(rem(group, k), 0);
        let orbit_size = div(group, k);
        assert_eq!(rem(v, orbit_size), 0);
        total = add(total, v);
        if k > 1 {
            non_set = add(non_set, v);
        }
        classes = add(classes, div(v, orbit_size));
        max_aut = max_aut.max(k);
    }
    let set = h.get(&1).copied().unwrap_or(0);
    assert_eq!(total, add(set, non_set));
    (total, set, non_set, classes, max_aut)
}

fn census(xs: &[Obj], action: &Action) -> (Counts, Hist) {
    let domain: HashSet<&Obj> = xs.iter().collect();
    assert_eq!(domain.len(), xs.len());
    let mut by_orbit = Hist::new();
    let mut seen = HashSet::new();
    let mut n_orbits = 0;
    for x in xs {
        if seen.contains(x) {
            continue;
        }
        let mut orbit = HashSet::new();
        let mut k = 0;
        for p in &action.pp {
            for q in &action.qq {
                let y = action.image(x, p, q);
                if &y == x {
                    k = add(k, 1);
                }
                orbit.insert(y);
            }
        }
        assert_eq!(mul(orbit.len(), k), action.order());
        bump(&mut by_orbit, k, orbit.len());
        n_orbits = add(n_orbits, 1);
        for y in orbit {
            assert!(domain.contains(&y));
            assert!(seen.insert(y));
        }
    }
    let mut by_equations = Hist::new();
    for x in xs {
        bump(&mut by_equations, action.fixed_count(x), 1);
    }
    assert_eq!(by_orbit, by_equations);
    assert_eq!(seen.len(), xs.len());
    let counts = summarize(&by_orbit, action.order());
    assert_eq!(counts.0, xs.len());
    assert_eq!(counts.3, n_orbits);
    (counts, by_orbit)
}

#[test]
fn difference_census() {
    let cases: &[(usize, usize, bool, usize, usize, usize)] = &[
        (1, 1, false, 1, 1, 1),
        (1, 2, false, 4, 2, 1),
        (1, 3, false, 12, 3, 2),
        (2, 1, false, 1, 1, 2),
        (2, 2, false, 20, 8, 2),
        (2, 3, false, 156, 21, 4),
        (3, 1, false, 1, 1, 6),
        (3, 2, false, 522, 55, 6),
        (3, 3, false, 21870, 673, 12),
        (4, 1, false, 1, 1, 24),
        (4, 2, false, 65566, 3049, 24),
        (4, 3, true, 246195, 1998, 48),
    ];
    let legacy: &[&[(usize, usize)]] = &[
        &[(1, 1)], &[(1, 4)], &[(1, 6), (2, 6)],
        &[(2, 1)], &[(1, 8), (2, 12)], &[(1, 72), (2, 78), (4, 6)],
        &[(6, 1)], &[(1, 420), (2, 90), (3, 4), (6, 8)],
    ];
    for i in 0..cases.len() {
        let (n, m, proper, total, classes, max_aut) = cases[i];
        let xs = diff_objects(n, m, proper);
        assert!(xs.iter().all(|x| lawful(x, n, m)));
        if proper {
            assert!(xs.iter().all(|x| x.zero.contains(&true) && x.zero.contains(&false)));
        }
        if n <= 3 {
            let brute = diff_brute(n, m);
            assert_eq!(brute.len(), xs.len());
            assert!(xs.iter().all(|x| brute.contains(x)));
        }
        let (counts, hist) = census(&xs, &Action::new(n, m, true, false));
        assert_eq!((counts.0, counts.3, counts.4), (total, classes, max_aut));
        if i < legacy.len() {
            assert_eq!(hist, legacy[i].iter().copied().collect::<Hist>());
        }
        if m == 1 {
            assert_eq!(hist, [(fact(n), 1)].into_iter().collect::<Hist>());
        }
        println!("difference ({n},{m}) proper={proper}: {counts:?} {hist:?}");
    }
}

#[test]
fn unary_census() {
    let full_classes = [[1, 1, 1], [3, 6, 6], [7, 22, 29], [19, 114, 190]];
    let fixed_classes = [[1, 2, 3], [3, 10, 21], [7, 44, 138], [19, 218, 1005]];
    let mut aggregate = 0;
    for ni in 0..4 {
        let n = add(ni, 1);
        for mi in 0..3 {
            let m = add(mi, 1);
            let xs = unary_objects(n, m);
            let size = mul(pow(n, n), pow(m, n));
            aggregate = add(aggregate, size);
            for readout_fixed in [false, true] {
                let (counts, hist) =
                    census(&xs, &Action::new(n, m, false, readout_fixed));
                let (classes, max_aut) = if readout_fixed {
                    (fixed_classes[ni][mi], fact(n))
                } else {
                    (full_classes[ni][mi], mul(fact(n), fact(mi)))
                };
                assert_eq!((counts.0, counts.3, counts.4), (size, classes, max_aut));
                if n == 1 {
                    assert_eq!(hist, [(max_aut, m)].into_iter().collect::<Hist>());
                }
                println!("unary ({n},{m}) readout_fixed={readout_fixed}: {counts:?} {hist:?}");
            }
        }
    }
    assert_eq!(aggregate, 26122);
}

#[test]
fn negative_controls() {
    let xor = Obj { zero: vec![true, false], table: vec![0, 1, 1, 0], observe: vec![] };
    let off = Obj { zero: vec![true, false, false, false], table: vec![0], observe: vec![] };
    assert_eq!(Action::new(2, 2, true, false).fixed_count(&xor), 2);
    assert_eq!(Action::new(1, 4, true, false).fixed_count(&off), 6);
    let mut bad = xor.clone();
    bad.table[1] = 0;
    assert!(!lawful(&bad, 2, 2));
    bad.table = vec![0, 0, 1, 0, 0, 0, 1, 0, 0];
    assert!(!lawful(&bad, 3, 2));
    let colored_point = Obj { zero: vec![], table: vec![0], observe: vec![0] };
    assert_eq!(Action::new(1, 3, false, false).fixed_count(&colored_point), 2);
    assert_eq!(Action::new(1, 3, false, true).fixed_count(&colored_point), 1);
}
