//! Twenty-fifth cone rank on zero-loop antisymmetric tables.
//! Task: tell an exact gradient from the other tables on n terms, using sums around triples.
//! Comparison class: families of ordered triples of distinct terms below n.
//! Cost measure: how many cone coordinates the family forces. The minimum is pair_count(n - 1).
//! The elimination is the check. The numeral is not stored in place of the walk.
//! Pin dbccpage/H3V7N5QF at e38945d146faaa2c60dcae96cb6b6c6c5123bf38.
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


pub fn note_formula(t: u32) -> i128 {
    if t == 0 {
        return 1;
    }
    let t = i128::from(t);
    4 * t * (t * t + 2) / 3 + if t % 2 == 0 { t } else { 0 }
}

pub fn all_triple_rank(n: usize) -> usize {
    rank_of(n, &triples(n))
}

pub fn cone_rank(n: usize) -> usize {
    rank_of(n, &cone(n))
}

pub fn cone_row_count(n: usize) -> usize {
    cone(n).len()
}

pub fn cone_rank_without_012(n: usize) -> Option<usize> {
    let cone_rows = cone(n);
    let Some((i, _)) = cone_rows.iter().enumerate().find(|(_, tri)| **tri == (0, 1, 2)) else {
        return None;
    };
    let mut dropped = cone_rows;
    dropped.remove(i);
    Some(rank_of(n, &dropped))
}