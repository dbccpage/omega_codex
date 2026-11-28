// Exact finite controls for the holder-dependent tensor factorizations.
use std::collections::BTreeSet;

fn cross(a: usize, b: usize, c: usize, d: usize) -> u8 {
    u8::from(a == c && b == d)
}

fn flatten(cut: [usize; 4]) -> [u8; 4] {
    let mut rows = [0; 4];
    for n in 0..16 {
        let bits = [n >> 3, (n >> 2) & 1, (n >> 1) & 1, n & 1];
        let [a, b, c, d] = bits;
        let [u, v, x, y] = cut.map(|i| bits[i]);
        rows[2 * u + v] |= cross(a, b, c, d) << (2 * x + y);
    }
    rows
}

// Count the independent rows by eliminating successive pivot bits.
fn binary_rank(mut rows: [u8; 4]) -> usize {
    let mut pivot = 0;
    for bit in 0..4 {
        if let Some(i) = (pivot..4).find(|&r| rows[r] & (1 << bit) != 0) {
            rows.swap(i, pivot);
            for j in pivot + 1..4 {
                if rows[j] & (1 << bit) != 0 {
                    rows[j] ^= rows[pivot];
                }
            }
            pivot += 1;
        }
    }
    pivot
}

#[test]
fn regrouping_the_same_entries_changes_the_factor_count() {
    let cases = [([0, 1, 2, 3], 4), ([0, 3, 1, 2], 4), ([0, 2, 1, 3], 1)];
    for (cut, rank) in cases {
        let rows = flatten(cut);
        assert_eq!(rows.iter().map(|v| v.count_ones()).sum::<u32>(), 4);
        assert_eq!(binary_rank(rows), rank);
    }
}

type Matrix = [[i128; 4]; 4];

// Leibniz expansion on the selected square submatrix, independent of Lean's cofactors.
fn determinant(matrix: &Matrix, rows: &[usize], cols: &[usize]) -> i128 {
    fn visit(m: &Matrix, rows: &[usize], cols: &[usize], used: u8, product: i128) -> i128 {
        if rows.is_empty() {
            return product;
        }
        let mut sum = 0;
        for (i, &j) in cols.iter().enumerate() {
            if used & (1 << i) != 0 {
                continue;
            }
            let inversions = (used >> (i + 1)).count_ones();
            let next = product * m[rows[0]][j];
            let signed = if inversions % 2 == 0 { next } else { -next };
            sum += visit(m, &rows[1..], cols, used | (1 << i), signed);
        }
        sum
    }
    assert_eq!(rows.len(), cols.len());
    visit(matrix, rows, cols, 0, 1)
}

// Evaluate the original block definitions at an integer. Row and column tuples
// at c,d are reversed in the final tensor. μ=ν=1 gives external sign +1.
fn psi(x: i128, state: [usize; 4]) -> i128 {
    let [a, b, c, d] = state;
    let words = [[a, 1 - a], [b, 1 - b], [1 - c, c], [1 - d, d]];
    let y = x * x;
    let mb = [[1, -y], [1, 1 - 2 * y]];
    let mc = [[1, -1], [1, y - 2]];
    let block = |s: [[usize; 2]; 4]| {
        let [a, b, c, d] = s;
        let l = |n: usize| x.pow(2 * n as u32 + 1);
        [
            [
                if a[0] == c[1] { l(a[0]) } else { 0 },
                (y - 1) * l(a[0]) * mb[a[0]][b[1]],
            ],
            [
                l(c[1]) * mb[c[1]][d[0]],
                if d[0] == b[1] { -l(d[0]) } else { 0 },
            ],
        ]
    };
    let upper = block(words);
    let lower = block(words.map(|[r, c]| [c, r]));
    let [a, b, c, d] = words;
    let matrix = [
        [0, mc[a[0]][d[1]], upper[0][0], upper[0][1]],
        [-mc[a[1]][d[0]], 0, upper[1][0], upper[1][1]],
        [-lower[0][0], -lower[1][0], 0, -(y - 1) * mc[c[0]][b[1]]],
        [-lower[0][1], -lower[1][1], (y - 1) * mc[c[1]][b[0]], 0],
    ];
    determinant(&matrix, &[0, 1, 2, 3], &[0, 1, 2, 3])
}

fn eval(coeffs: &[i128], x: i128) -> i128 {
    coeffs.iter().rev().fold(0, |value, a| value * x + a)
}

fn interpolate(state: [usize; 4]) -> [i128; 17] {
    let factorial = |n: i128| (1..=n).product::<i128>();
    let common = factorial(16);
    let mut numerators = [0; 17];
    for i in 0..=16 {
        let mut basis = vec![1];
        for j in (0..=16).filter(|&j| j != i) {
            let mut next = vec![0; basis.len() + 1];
            for (k, a) in basis.into_iter().enumerate() {
                next[k] -= (j - 8) * a;
                next[k + 1] += a;
            }
            basis = next;
        }
        let sign = if i % 2 == 0 { 1 } else { -1 };
        let factor = sign * (common / (factorial(i) * factorial(16 - i))) * psi(i - 8, state);
        for (sum, a) in numerators.iter_mut().zip(basis) {
            *sum += factor * a;
        }
    }
    let coeffs = numerators.map(|value| {
        assert_eq!(value % common, 0);
        value / common
    });
    for x in [-10, -9, 9, 10] {
        assert_eq!(eval(&coeffs, x), psi(x, state));
    }
    coeffs
}

fn minor_rank(m: &Matrix, p: i128) -> usize {
    let select = |mask: u8| (0..4).filter(|i| mask & (1 << i) != 0).collect::<Vec<_>>();
    let mut rank = 0;
    for rows in (1..16).map(select) {
        for cols in (1..16).map(select).filter(|c| c.len() == rows.len()) {
            let d = determinant(m, &rows, &cols);
            if if p == 0 { d != 0 } else { d % p != 0 } {
                rank = rank.max(rows.len());
            }
        }
    }
    rank
}

#[test]
fn integral_coefficients_and_field_ranks() {
    let mut ab = [[[0; 4]; 4]; 17];
    let mut ad = ab;
    for a in 0..2 {
        for b in 0..2 {
            for c in 0..2 {
                for d in 0..2 {
                    let coeffs = interpolate([a, b, c, d]);
                    assert_eq!(coeffs.iter().sum::<i128>(), i128::from(cross(a, b, c, d)));
                    for (n, v) in coeffs.into_iter().enumerate() {
                        ab[n][2 * a + b][2 * c + d] = v;
                        ad[n][2 * a + d][2 * b + c] = v;
                    }
                }
            }
        }
    }
    assert_eq!(
        ab[8],
        [
            [10, -8, -8, 4],
            [-8, 10, 14, -8],
            [-8, 14, 10, -8],
            [4, -8, -8, 10]
        ]
    );
    assert_eq!(determinant(&ab[8], &[0, 1, 2, 3], &[0, 1, 2, 3]), -1920);
    assert_eq!(determinant(&ab[8], &[1, 2, 3], &[1, 2, 3]), -448);
    for (p, rank) in [(0, 4), (2, 0), (3, 3), (5, 3), (7, 4)] {
        assert_eq!(minor_rank(&ab[8], p), rank);
        for n in 0..17 {
            assert_eq!(minor_rank(&ab[n], p), minor_rank(&ad[16 - n], p));
            if n % 2 == 1 {
                assert_eq!(ab[n], [[0; 4]; 4]);
            }
        }
    }
}

fn states(limit: u32) -> BTreeSet<(u32, u32)> {
    let width = limit.div_ceil(2);
    let energy = |s: u32| {
        (0..width)
            .filter(|i| s & (1 << i) != 0)
            .map(|i| 2 * i + 1)
            .sum::<u32>()
    };
    let mut found = BTreeSet::new();
    for a in 0..1_u32 << width {
        for b in 0..1_u32 << width {
            if a.count_ones() == b.count_ones() && energy(a) + energy(b) <= limit {
                found.insert((a, b));
            }
        }
    }
    found
}

#[test]
fn interleaving_is_injective_and_misses_states() {
    let small = states(2);
    let big = states(8);
    assert_eq!((small.len(), big.len()), (2, 12));
    let mut image = BTreeSet::new();
    for &(a, b) in &small {
        for &(c, d) in &small {
            image.insert((a | (c << 1), (b << 1) | d));
        }
    }
    assert_eq!(image.len(), 4);
    assert!(image.is_subset(&big));
    assert_eq!(states(8), states(9));
    assert_eq!(
        states(4)
            .difference(&states(3))
            .copied()
            .collect::<Vec<_>>(),
        [(1, 2), (2, 1)]
    );
}

#[test]
fn empty_present_word_requires_an_occupancy_bit() {
    let words = [None, Some(Vec::<bool>::new())];
    assert_ne!(words[0], words[1]);
    assert_eq!(
        words[0].as_deref().unwrap_or(&[]),
        words[1].as_deref().unwrap_or(&[])
    );
}
