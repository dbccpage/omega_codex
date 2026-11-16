//! Performed witnessing for seeds twenty-fourth and twenty-fifth.
//!
//! The two-term count is enumerated, and also evaluated from the L1 recurrence
//! and from the printed closed form. Neither six-term list is the function.
//! The rank numerals are Gaussian elimination of around-rows, not a stored census.
//! Filled-mark cost, told-iff, and DER-98's general-table cone are not rechecked.

use std::collections::BTreeSet;

fn igcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

#[derive(Clone, Copy, Debug)]
struct Frac {
    n: i128,
    d: i128,
}

impl Frac {
    fn new(n: i128, d: i128) -> Self {
        assert!(d != 0);
        if n == 0 {
            return Frac { n: 0, d: 1 };
        }
        let g = igcd(n, d);
        let (mut n, mut d) = (n / g, d / g);
        if d < 0 {
            n = -n;
            d = -d;
        }
        Frac { n, d }
    }

    fn zero() -> Self {
        Frac { n: 0, d: 1 }
    }

    fn is_zero(self) -> bool {
        self.n == 0
    }

    fn add(self, other: Self) -> Self {
        Frac::new(self.n * other.d + other.n * self.d, self.d * other.d)
    }

    fn sub(self, other: Self) -> Self {
        self.add(Frac::new(-other.n, other.d))
    }

    fn mul(self, other: Self) -> Self {
        Frac::new(self.n * other.n, self.d * other.d)
    }

    fn div(self, other: Self) -> Self {
        assert!(!other.is_zero());
        Frac::new(self.n * other.d, self.d * other.n)
    }
}

fn sum_through(d: u32, t: u32) -> i128 {
    (0..=t).map(|i| ways(d, i)).sum()
}

/// L1 count of integer `d`-tuples of norm `t`. This is the recurrence, not a list.
fn ways(d: u32, t: u32) -> i128 {
    match (d, t) {
        (0, 0) => 1,
        (0, _) => 0,
        (_, 0) => 1,
        _ => ways(d - 1, t) + 2 * sum_through(d - 1, t - 1),
    }
}

fn two_term_recurrence(t: u32) -> i128 {
    let fixed = if t % 2 == 1 { 0 } else { ways(2, t / 2) };
    (ways(4, t) + fixed) / 2
}

/// The closed form printed beside the reading-note series.
fn note_formula(t: u32) -> i128 {
    if t == 0 {
        return 1;
    }
    let t = i128::from(t);
    4 * t * (t * t + 2) / 3 + if t % 2 == 0 { t } else { 0 }
}

fn canonical(tuple: [i128; 4]) -> [i128; 4] {
    let rev = [tuple[3], tuple[2], tuple[1], tuple[0]];
    if rev < tuple { rev } else { tuple }
}

/// Orbits of `(a,b,c,d)` with `|a|+|b|+|c|+|d| = t` under reversal.
fn two_term_orbits(t: i128) -> i128 {
    let mut seen = BTreeSet::new();
    for a in -t..=t {
        for b in -t..=t {
            for c in -t..=t {
                for d in -t..=t {
                    if a.abs() + b.abs() + c.abs() + d.abs() == t {
                        seen.insert(canonical([a, b, c, d]));
                    }
                }
            }
        }
    }
    seen.len() as i128
}

fn choose2(n: usize) -> usize {
    n * n.saturating_sub(1) / 2
}

fn pairs(n: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for a in 0..n {
        for b in a + 1..n {
            out.push((a, b));
        }
    }
    out
}

fn triples(n: usize) -> Vec<(usize, usize, usize)> {
    let mut out = Vec::new();
    for x in 0..n {
        for y in x + 1..n {
            for z in y + 1..n {
                out.push((x, y, z));
            }
        }
    }
    out
}

fn cone(n: usize) -> Vec<(usize, usize, usize)> {
    let mut out = Vec::new();
    for x in 1..n {
        for y in x + 1..n {
            out.push((0, x, y));
        }
    }
    out
}

/// Sum around `x -> y -> z -> x` on an antisymmetric table, as a row over pairs `a < b`.
fn around_row(n: usize, tri: (usize, usize, usize)) -> Vec<i128> {
    let cols = pairs(n);
    let pos = |a: usize, b: usize| cols.iter().position(|&p| p == (a, b)).expect("pair");
    let mut row = vec![0; cols.len()];
    for (a, b) in [(tri.0, tri.1), (tri.1, tri.2), (tri.2, tri.0)] {
        if a < b {
            row[pos(a, b)] += 1;
        } else if b < a {
            row[pos(b, a)] -= 1;
        }
    }
    row
}

fn rank_of(n: usize, family: &[(usize, usize, usize)]) -> usize {
    let width = choose2(n);
    let rows: Vec<Vec<i128>> = family.iter().map(|&tri| around_row(n, tri)).collect();
    let mut m: Vec<Vec<Frac>> = rows
        .iter()
        .map(|row| row.iter().copied().map(|v| Frac::new(v, 1)).collect())
        .collect();
    let mut r = 0;
    for c in 0..width {
        if r >= m.len() {
            break;
        }
        let Some(piv) = (r..m.len()).find(|&i| !m[i][c].is_zero()) else {
            continue;
        };
        m.swap(r, piv);
        let pv = m[r][c];
        for v in m[r].iter_mut() {
            *v = v.div(pv);
        }
        let pivot_row = m[r].clone();
        for i in 0..m.len() {
            if i == r || m[i][c].is_zero() {
                continue;
            }
            let f = m[i][c];
            for j in 0..width {
                m[i][j] = m[i][j].sub(f.mul(pivot_row[j]));
            }
        }
        r += 1;
    }
    r
}

fn glue(n: u32, u: u32, v: u32, w: u32) -> u32 {
    let mapped = if w == v { u } else { w };
    if mapped == n - 1 { v } else { mapped }
}

fn below_or(n: u32, pred: &dyn Fn(u32) -> bool) -> bool {
    (0..n).any(|i| pred(i))
}

fn below_and(n: u32, pred: &dyn Fn(u32) -> bool) -> bool {
    (0..n).all(|i| pred(i))
}

fn id_never(n: u32, u: u32, v: u32, fill: &dyn Fn(u32) -> bool, w: u32) -> bool {
    w < n - 1
        && below_or(n, &|w2| {
            fill(w2) && w2 != u && w2 != v && glue(n, u, v, w2) == w
        })
}

fn id_either(n: u32, u: u32, v: u32, fill: &dyn Fn(u32) -> bool, w: u32) -> bool {
    w < n - 1 && below_or(n, &|w2| fill(w2) && glue(n, u, v, w2) == w)
}

fn id_both(n: u32, u: u32, v: u32, fill: &dyn Fn(u32) -> bool, w: u32) -> bool {
    w < n - 1 && below_and(n, &|w2| glue(n, u, v, w2) != w || fill(w2))
}

fn record(n: u32, atoms: &[(bool, u32, u32)]) -> (u32, u32, u32) {
    let r = atoms.iter().filter(|a| a.0).count() as u32;
    let s = atoms.iter().filter(|a| !a.0).count() as u32;
    (n, r, s)
}

fn excess(atoms: &[(bool, u32, u32)], x: u32, y: u32) -> i32 {
    let r = atoms.iter().filter(|a| a.0 && a.1 == x && a.2 == y).count() as i32;
    let s = atoms.iter().filter(|a| !a.0 && a.1 == x && a.2 == y).count() as i32;
    r - s
}

#[test]
fn two_term_computation_supports_the_rust_series() {
    let mut enumerated = Vec::new();
    for t in 0..=6 {
        let orbits = two_term_orbits(t);
        assert_eq!(orbits, two_term_recurrence(t as u32), "recurrence at {t}");
        assert_eq!(orbits, note_formula(t as u32), "closed form at {t}");
        enumerated.push(orbits);
    }
    let supported = [1, 4, 18, 44, 100, 180];
    let reading_note = [1, 4, 18, 44, 92, 170];
    assert_eq!(&enumerated[..6], &supported);
    assert_ne!(&enumerated[..6], &reading_note);
    // Dropping the tuples fixed by reversal produces 92 at t = 4. t = 5 is 180 either way.
    assert_eq!((ways(4, 4) - ways(2, 2)) / 2, 92);
    assert_eq!((ways(4, 4) + ways(2, 2)) / 2, 100);
    assert_eq!(note_formula(5), 180);
}

#[test]
fn cone_rank_is_the_binomial_minimum() {
    for n in 2..=6 {
        let target = choose2(n - 1);
        let all = triples(n);
        let cone_rows = cone(n);
        assert_eq!(rank_of(n, &all), target, "all triples at {n}");
        assert_eq!(rank_of(n, &cone_rows), target, "cone at {n}");
        assert_eq!(cone_rows.len(), target);
        if let Some((i, _)) = cone_rows.iter().enumerate().find(|(_, tri)| **tri == (0, 1, 2)) {
            let mut dropped = cone_rows.clone();
            dropped.remove(i);
            assert_eq!(rank_of(n, &dropped), target - 1, "cone minus one at {n}");
        }
    }
}

#[test]
fn reading_c_i3_keeps_a_bystander_and_clears_the_merge() {
    let both = |x: u32| x == 0 || x == 1;
    let one = |x: u32| x == 0;
    let bystander = |x: u32| x == 2;
    let merged = glue(2, 0, 1, 0);
    assert!(id_either(2, 0, 1, &both, merged));
    assert!(id_both(2, 0, 1, &both, merged));
    assert!(!id_never(2, 0, 1, &both, merged));
    assert!(id_either(2, 0, 1, &one, merged));
    assert!(!id_both(2, 0, 1, &one, merged));
    assert!(!id_never(2, 0, 1, &one, merged));
    assert!(id_never(3, 0, 1, &bystander, glue(3, 0, 1, 2)));
    assert!(!id_never(3, 0, 1, &bystander, glue(3, 0, 1, 0)));
}

#[test]
fn records_do_not_show_which_terms_keep_the_state() {
    let r = true;
    let s = false;
    let loop_a = [(r, 0, 0)];
    let arb_a = [(r, 0, 1)];
    assert_eq!(record(2, &loop_a), (2, 1, 0));
    assert_eq!(record(2, &arb_a), (2, 1, 0));
    assert_eq!(excess(&loop_a, 0, 0), 1);
    assert_eq!(excess(&arb_a, 0, 0) + excess(&arb_a, 1, 1), 0);
    assert_eq!(excess(&arb_a, 0, 1) + excess(&arb_a, 1, 0), 1);

    let loop_asb = [(r, 0, 0), (s, 0, 1)];
    let arc_three = [(r, 0, 1), (s, 1, 0)];
    let w_loop = [(r, 0, 0), (s, 1, 1)];
    let w_pair = [(r, 0, 1), (s, 1, 2)];
    assert_eq!(record(3, &loop_asb), (3, 1, 1));
    assert_eq!(record(3, &arc_three), (3, 1, 1));
    assert_eq!(record(3, &w_loop), (3, 1, 1));
    assert_eq!(record(3, &w_pair), (3, 1, 1));
    assert_eq!(excess(&w_loop, 0, 0), 1);
    assert_eq!(excess(&w_pair, 0, 0) + excess(&w_pair, 1, 1) + excess(&w_pair, 2, 2), 0);
    assert_eq!(excess(&w_pair, 0, 1) + excess(&w_pair, 1, 0), 1);
    assert_eq!(
        excess(&arc_three, 0, 1) + excess(&arc_three, 1, 2) + excess(&arc_three, 2, 0),
        1
    );
}
