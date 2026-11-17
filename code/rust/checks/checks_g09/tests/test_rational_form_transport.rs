//! DER-9164. Exact rational checks for the transport T = [[0,-1],[1,2c]] of the
//! form H = [[1,c],[c,1]] and the square criterion for a rational S with S^T S = H.
//! Run: cargo test --offline -p checks_g09 --test test_rational_form_transport
//! Finite tests are receipts for instances, not proofs for all rationals.

use std::ops::{Add, Mul, Neg, Sub};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q {
    n: i128,
    d: i128,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
fn cmul(a: i128, b: i128) -> i128 {
    a.checked_mul(b).expect("integer overflow")
}
impl Q {
    const ZERO: Self = Self { n: 0, d: 1 };
    const ONE: Self = Self { n: 1, d: 1 };
    fn new(n: i128, d: i128) -> Self {
        assert_ne!(d, 0);
        let g = gcd(n, d).max(1);
        let (n, d) = (n / g, d / g);
        if d < 0 {
            Self { n: -n, d: -d }
        } else {
            Self { n, d }
        }
    }
    fn int(n: i128) -> Self {
        Self::new(n, 1)
    }
    fn positive(self) -> bool {
        self.n > 0
    }
}
impl Add for Q {
    type Output = Self;
    fn add(self, r: Self) -> Self {
        let n = cmul(self.n, r.d)
            .checked_add(cmul(r.n, self.d))
            .expect("integer overflow");
        Self::new(n, cmul(self.d, r.d))
    }
}
impl Neg for Q {
    type Output = Self;
    fn neg(self) -> Self {
        Self::new(-self.n, self.d)
    }
}
impl Sub for Q {
    type Output = Self;
    fn sub(self, r: Self) -> Self {
        self + (-r)
    }
}
impl Mul for Q {
    type Output = Self;
    fn mul(self, r: Self) -> Self {
        Self::new(cmul(self.n, r.n), cmul(self.d, r.d))
    }
}

type M = [[Q; 2]; 2];

fn mm(a: M, b: M) -> M {
    let mut out = [[Q::ZERO; 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            out[i][j] = a[i][0] * b[0][j] + a[i][1] * b[1][j];
        }
    }
    out
}
fn tr(a: M) -> M {
    [[a[0][0], a[1][0]], [a[0][1], a[1][1]]]
}
fn form(c: Q) -> M {
    [[Q::ONE, c], [c, Q::ONE]]
}
fn transport(c: Q) -> M {
    [[Q::ZERO, -Q::ONE], [Q::ONE, Q::int(2) * c]]
}
fn isqrt(n: i128) -> Option<i128> {
    if n < 0 {
        return None;
    }
    // Integer Newton iteration: no floating point.
    if n < 2 {
        return Some(n);
    }
    let mut r = n / 2 + 1;
    let mut next = (r + n / r) / 2;
    while next < r {
        r = next;
        next = (r + n / r) / 2;
    }
    (r * r == n).then_some(r)
}
/// Rational square root, when one exists.
fn rsqrt(x: Q) -> Option<Q> {
    Some(Q::new(isqrt(x.n)?, isqrt(x.d)?))
}

fn grid(limit: i128) -> Vec<Q> {
    let mut v = Vec::new();
    for n in 1..=limit {
        for m in (-n + 1)..n {
            let c = Q::new(m, n);
            if !v.contains(&c) {
                v.push(c);
            }
        }
    }
    v
}

#[test]
fn transport_preserves_the_form_and_the_form_is_positive_on_979_values() {
    let cs = grid(40);
    assert_eq!(cs.len(), 979);
    for &c in &cs {
        let (h, t) = (form(c), transport(c));
        assert_eq!(mm(mm(tr(t), h), t), h);
        // Cayley-Hamilton: T^2 = 2c T - I
        let t2 = mm(t, t);
        let two_c = Q::int(2) * c;
        assert_eq!(t2, [[-Q::ONE, -two_c], [two_c, two_c * two_c - Q::ONE]]);
        // positivity on every nonzero integer vector of the box [-4,4]^2
        for x in -4..=4 {
            for y in -4..=4 {
                if (x, y) == (0, 0) {
                    continue;
                }
                let (x, y) = (Q::int(x), Q::int(y));
                assert!((x * x + Q::int(2) * c * x * y + y * y).positive());
            }
        }
    }
    // negative control: at c = 1 the form is degenerate on (1,-1)
    let (c, x, y) = (Q::ONE, Q::ONE, -Q::ONE);
    assert_eq!(x * x + Q::int(2) * c * x * y + y * y, Q::ZERO);
}

#[test]
fn square_cases_realize_and_conjugate_to_a_rotation() {
    let cs = grid(40);
    let mut squares = 0;
    for &c in &cs {
        let gap = Q::ONE - c * c;
        if let Some(s) = rsqrt(gap) {
            squares += 1;
            let st = [[Q::ONE, c], [Q::ZERO, s]];
            assert_eq!(mm(tr(st), st), form(c));
            let r = [[c, -s], [s, c]];
            assert_eq!(mm(st, transport(c)), mm(r, st));
        }
    }
    assert_eq!(squares, 25);
}

/// Independent bounded search: columns u, v of S with |u|^2 = |v|^2 = 1 and u.v = c,
/// entries k/q with q <= 13. A realization is found exactly in the square cases.
#[test]
fn bounded_search_finds_a_realization_exactly_when_the_gap_is_a_square() {
    let mut circle: Vec<(Q, Q)> = Vec::new();
    for q in 1..=13 {
        for a in -q..=q {
            for b in -q..=q {
                let (x, y) = (Q::new(a, q), Q::new(b, q));
                if x * x + y * y == Q::ONE && !circle.contains(&(x, y)) {
                    circle.push((x, y));
                }
            }
        }
    }
    let values = [
        Q::new(1, 2),
        Q::new(1, 3),
        Q::new(2, 3),
        Q::new(1, 4),
        Q::new(3, 5),
        Q::new(-4, 5),
        Q::new(5, 13),
        Q::ZERO,
    ];
    for c in values {
        let found = circle
            .iter()
            .any(|&(a, b)| circle.iter().any(|&(x, y)| a * x + b * y == c));
        let square = rsqrt(Q::ONE - c * c).is_some();
        assert_eq!(found, square, "c = {c:?}");
    }
}

#[test]
fn half_is_an_obstruction_with_an_integer_transport_of_order_six() {
    let c = Q::new(1, 2);
    assert_eq!(Q::ONE - c * c, Q::new(3, 4));
    assert!(rsqrt(Q::new(3, 4)).is_none());
    // 4a^2 = 3b^2 has no solution with b > 0 (descent); checked here up to 10^5
    for b in 1..=100_000i128 {
        assert!(isqrt(3 * b * b).map_or(true, |r| r % 2 != 0 || 4 * (r / 2) * (r / 2) != 3 * b * b));
    }
    let t = transport(c);
    assert_eq!(t, [[Q::ZERO, -Q::ONE], [Q::ONE, Q::ONE]]);
    let mut p = [[Q::ONE, Q::ZERO], [Q::ZERO, Q::ONE]];
    let mut first_readings = Vec::new();
    for _ in 0..6 {
        p = mm(p, t);
        // e1^T H T^n e1
        first_readings.push(mm(form(c), p)[0][0]);
    }
    assert_eq!(mm(mm(t, t), t), [[-Q::ONE, Q::ZERO], [Q::ZERO, -Q::ONE]]);
    assert_eq!(p, [[Q::ONE, Q::ZERO], [Q::ZERO, Q::ONE]]);
    assert_eq!(
        first_readings,
        vec![
            Q::new(1, 2),
            Q::new(-1, 2),
            Q::int(-1),
            Q::new(-1, 2),
            Q::new(1, 2),
            Q::ONE
        ]
    );
}
