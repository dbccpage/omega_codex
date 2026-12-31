//! Exact operations behind the ship claims A-01–A-29, OP-3.5, OP-06–OP-10 and S6 of
//! `paper.md`. Everything is rational. The Lean twin is
//! `fm/lean/Aleph/TwoShipsClaims.lean`.
//!
//! These claims once cited a Rust crate that is not in the repository. The tests in
//! `tests/ship_claims.rs` replace it.
//!
//! AuthorityEffect: None.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

pub type R = BigRational;
pub type Matrix = Vec<Vec<R>>;

pub fn rat(n: i64, d: i64) -> R {
    R::new(BigInt::from(n), BigInt::from(d))
}
pub fn int(n: i64) -> R {
    rat(n, 1)
}
pub fn int_matrix(rows: &[&[i64]]) -> Matrix {
    rows.iter().map(|r| r.iter().map(|x| int(*x)).collect()).collect()
}
pub fn mat_mul(a: &Matrix, b: &Matrix) -> Matrix {
    a.iter()
        .map(|r| {
            (0..b[0].len())
                .map(|j| r.iter().zip(b).fold(R::zero(), |s, (x, row)| s + x * &row[j]))
                .collect()
        })
        .collect()
}

/// Rank by exact elimination.
pub fn rank(m: &Matrix) -> usize {
    let mut a = m.clone();
    let mut r = 0;
    for c in 0..a.first().map_or(0, Vec::len) {
        let Some(p) = (r..a.len()).find(|&i| !a[i][c].is_zero()) else { continue };
        a.swap(r, p);
        for i in r + 1..a.len() {
            let f = &a[i][c] / &a[r][c];
            for j in c..a[i].len() {
                let d = &f * &a[r][j];
                a[i][j] -= d;
            }
        }
        r += 1;
    }
    r
}

/// Inertia `(positive, negative, zero)` of a symmetric table by congruence. A zero
/// diagonal with a live cross entry `x` is repaired by adding one row and column to the
/// other, which is where a hidden null pair shows up.
pub fn inertia(m: &Matrix) -> (usize, usize, usize) {
    let mut a = m.clone();
    let (mut p, mut q) = (0, 0);
    while !a.is_empty() {
        let n = a.len();
        let d = match (0..n).find(|&i| !a[i][i].is_zero()) {
            Some(i) => i,
            None => {
                let Some((i, j)) = (0..n)
                    .flat_map(|i| (0..n).map(move |j| (i, j)))
                    .find(|&(i, j)| !a[i][j].is_zero())
                else {
                    return (p, q, n);
                };
                for k in 0..n {
                    let x = a[j][k].clone();
                    a[i][k] += x;
                }
                for row in a.iter_mut() {
                    let x = row[j].clone();
                    row[i] += x;
                }
                i
            }
        };
        if a[d][d].is_positive() {
            p += 1;
        } else {
            q += 1;
        }
        let keep: Vec<usize> = (0..n).filter(|i| *i != d).collect();
        a = keep
            .iter()
            .map(|&i| keep.iter().map(|&j| &a[i][j] - &a[i][d] * &a[d][j] / &a[d][d]).collect())
            .collect();
    }
    (p, q, 0)
}

/// `B_ij = (q_oi + q_oj − q_ij)/2` from squared comparisons, seen from ship `o`.
pub fn quadratic_lift(q: &Matrix, o: usize) -> Matrix {
    let ix: Vec<usize> = (0..q.len()).filter(|i| *i != o).collect();
    ix.iter()
        .map(|&i| ix.iter().map(|&j| (&q[o][i] + &q[o][j] - &q[i][j]) / int(2)).collect())
        .collect()
}

/// Directed clock comparison `x ↦ slope·x + shift`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClockMap {
    pub slope: R,
    pub shift: R,
}
impl ClockMap {
    /// `self` first, then `next`.
    pub fn then(&self, next: &ClockMap) -> ClockMap {
        ClockMap {
            slope: &self.slope * &next.slope,
            shift: &next.slope * &self.shift + &next.shift,
        }
    }
}

/// Stationary record of one pair: slope ratio `R`, symmetric `S`, antisymmetric `W`.
pub fn stationary_parts(ai: &R, aj: &R, bij: &R, bji: &R) -> (R, R, R) {
    let (d, e) = (bij / aj, bji / ai);
    (aj / ai, (&d + &e) / int(2), (d - e) / int(2))
}
/// Moves the clock origins by `u_i, u_j` in units of each ship's own rate.
pub fn shift_origins(ai: &R, aj: &R, bij: &R, bji: &R, ui: &R, uj: &R) -> (R, R) {
    (bij + aj * (uj - ui), bji + ai * (ui - uj))
}

/// First pair of cases with equal retained records and different targets.
pub fn first_collision<K: PartialEq, T: PartialEq>(cases: &[(K, T)]) -> Option<(usize, usize)> {
    (0..cases.len())
        .flat_map(|i| (0..i).map(move |j| (j, i)))
        .find(|&(j, i)| cases[j].0 == cases[i].0 && cases[j].1 != cases[i].1)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DelayRefusal {
    RepeatedReading,
    ThirdDifference,
    NotSlowerThanLight,
    NegativeImpactSquare,
}
/// Straight flat motion behind quarter-squared delays `Q(m) = v²(m − t*)² + b²`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InertialDelay {
    pub speed_sq: R,
    /// `None` when the ships are at relative rest.
    pub closest_at: Option<R>,
    pub impact_sq: R,
}
/// Fits the readings `(m, Q)` or says which term fails.
pub fn fit_inertial_delay(r: &[(R, R)]) -> Result<InertialDelay, DelayRefusal> {
    let slope = |i: usize, j: usize| (&r[j].1 - &r[i].1) / (&r[j].0 - &r[i].0);
    if (0..r.len()).any(|i| (0..i).any(|j| r[i].0 == r[j].0)) || r.len() < 3 {
        return Err(DelayRefusal::RepeatedReading);
    }
    let a = (slope(1, 2) - slope(0, 1)) / (&r[2].0 - &r[0].0);
    let b = slope(0, 1) - &a * (&r[0].0 + &r[1].0);
    let c = &r[0].1 - &a * &r[0].0 * &r[0].0 - &b * &r[0].0;
    if r.iter().any(|(m, q)| &a * m * m + &b * m + &c != *q) {
        return Err(DelayRefusal::ThirdDifference);
    }
    if a.is_negative() || a >= R::one() || (a.is_zero() && !b.is_zero()) {
        return Err(DelayRefusal::NotSlowerThanLight);
    }
    let (t, b2) = if a.is_zero() {
        (None, c)
    } else {
        (Some(-&b / (int(2) * &a)), c - &b * &b / (int(4) * &a))
    };
    if b2.is_negative() {
        return Err(DelayRefusal::NegativeImpactSquare);
    }
    Ok(InertialDelay { speed_sq: a, closest_at: t, impact_sq: b2 })
}

/// Second-order Taylor data `c₀ + c₁h + c₂h²` at a point: exact derivatives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Jet(pub R, pub R, pub R);
impl Jet {
    pub fn plus(&self, o: &Jet) -> Jet {
        Jet(&self.0 + &o.0, &self.1 + &o.1, &self.2 + &o.2)
    }
    pub fn times(&self, o: &Jet) -> Jet {
        Jet(
            &self.0 * &o.0,
            &self.0 * &o.1 + &self.1 * &o.0,
            &self.0 * &o.2 + &self.1 * &o.1 + &self.2 * &o.0,
        )
    }
    pub fn scale(&self, k: &R) -> Jet {
        Jet(&self.0 * k, &self.1 * k, &self.2 * k)
    }
    /// Square root with a given positive root of the constant term.
    pub fn sqrt(&self, root: &R) -> Option<Jet> {
        if &(root * root) != &self.0 || !root.is_positive() {
            return None;
        }
        let c1 = &self.1 / (int(2) * root);
        let c2 = (&self.2 - &c1 * &c1) / (int(2) * root);
        Some(Jet(root.clone(), c1, c2))
    }
}

/// `(x, t) ↦ (x − vt, t − κvx)`, without the common factor.
pub fn unnormalized_move(k: &R, v: &R) -> Matrix {
    vec![vec![R::one(), -v], vec![-(k * v), R::one()]]
}

/// Bracket of `ln(1 + x)` for `x > 0`, from `2·atanh(x/(2+x))` and a geometric tail.
pub fn ln1p_bracket(x: &R, terms: usize) -> (R, R) {
    let z = x / (int(2) + x);
    let z2 = &z * &z;
    let (mut p, mut s) = (z.clone(), R::zero());
    for k in 0..terms {
        s += &p / int(2 * k as i64 + 1);
        p *= &z2;
    }
    let tail = &p / (int(2 * terms as i64 + 1) * (R::one() - &z2));
    (int(2) * &s, int(2) * (s + tail))
}

/// A cochain on directed edges of a finite graph: a potential, or a closed walk with a
/// nonzero sum as a list of `(edge, forward)`.
pub fn potential(
    vertices: usize,
    edges: &[(usize, usize, R)],
) -> Result<Vec<R>, (R, Vec<(usize, bool)>)> {
    let mut at: Vec<Option<(R, Vec<(usize, bool)>)>> = vec![None; vertices];
    for root in 0..vertices {
        if at[root].is_none() {
            at[root] = Some((R::zero(), vec![]));
        }
        loop {
            let mut grew = false;
            for (n, (a, b, w)) in edges.iter().enumerate() {
                for (x, y, fwd) in [(*a, *b, true), (*b, *a, false)] {
                    if let (Some((v, path)), None) = (&at[x], &at[y]) {
                        let mut path = path.clone();
                        path.push((n, fwd));
                        let v = if fwd { v + w } else { v - w };
                        at[y] = Some((v, path));
                        grew = true;
                    }
                }
            }
            if !grew {
                break;
            }
        }
    }
    let at: Vec<(R, Vec<(usize, bool)>)> = at.into_iter().map(|x| x.expect("reached")).collect();
    for (n, (a, b, w)) in edges.iter().enumerate() {
        let gap = &at[*a].0 + w - &at[*b].0;
        if !gap.is_zero() {
            let mut walk = at[*a].1.clone();
            walk.push((n, true));
            walk.extend(at[*b].1.iter().rev().map(|(e, f)| (*e, !f)));
            return Err((gap, walk));
        }
    }
    Ok(at.into_iter().map(|x| x.0).collect())
}

/// The sixteen context-free assignments `(a₀, a₁, b₀, b₁)`.
pub fn assignments() -> impl Iterator<Item = [bool; 4]> {
    (0..16u8).map(|m| std::array::from_fn(|i| m >> i & 1 == 1))
}
/// `p(a, b | x, y)` as `[x][y][a][b]`.
pub type BellTable = [[[[R; 2]; 2]; 2]; 2];
pub fn bell_table(f: impl Fn(usize, usize, usize, usize) -> R) -> BellTable {
    std::array::from_fn(|x| {
        std::array::from_fn(|y| std::array::from_fn(|a| std::array::from_fn(|b| f(x, y, a, b))))
    })
}
/// `E = η, η, η, −η` with fair marginals.
pub fn isotropic(eta: &R) -> BellTable {
    bell_table(|x, y, a, b| {
        let s = if (a ^ b) == (x & y) { eta.clone() } else { -eta };
        (R::one() + s) / int(4)
    })
}
pub fn chsh(t: &BellTable) -> R {
    let e = |x: usize, y: usize| &t[x][y][0][0] + &t[x][y][1][1] - &t[x][y][0][1] - &t[x][y][1][0];
    e(0, 0) + e(0, 1) + e(1, 0) - e(1, 1)
}
/// Marginals of a (possibly signed) table of weights on the sixteen assignments.
pub fn project(w: &[R]) -> BellTable {
    bell_table(|x, y, a, b| {
        assignments()
            .zip(w)
            .filter(|(s, _)| s[x] as usize == a && s[2 + y] as usize == b)
            .fold(R::zero(), |t, (_, w)| t + w)
    })
}
/// `(S+2)/32` on three wins of the rule `a ⊕ b = x ∧ y`, `(2−S)/32` on one.
pub fn signed_repair(s: &R) -> Vec<R> {
    assignments()
        .map(|v| {
            let wins = (0..4).filter(|c| (v[c >> 1] ^ v[2 + (c & 1)]) == (*c == 3)).count();
            if wins == 3 { (s + int(2)) / int(32) } else { (int(2) - s) / int(32) }
        })
        .collect()
}
pub fn negative_mass(w: &[R]) -> R {
    w.iter().filter(|x| x.is_negative()).fold(R::zero(), |t, x| t - x)
}
/// Alice's marginal is free of `y` and Bob's of `x`.
pub fn no_signaling(t: &BellTable) -> bool {
    (0..2).all(|x| {
        (0..2).all(|a| {
            &t[x][0][a][0] + &t[x][0][a][1] == &t[x][1][a][0] + &t[x][1][a][1]
                && &t[0][x][0][a] + &t[0][x][1][a] == &t[1][x][0][a] + &t[1][x][1][a]
        })
    })
}

/// `Tr[ρ(E⊗F)]` for real `4×4` `ρ` and `2×2` `E, F`.
pub fn joint_reading(rho: &Matrix, e: &Matrix, f: &Matrix) -> R {
    let mut t = R::zero();
    for i in 0..4 {
        for j in 0..4 {
            t += &rho[i][j] * &e[j >> 1][i >> 1] * &f[j & 1][i & 1];
        }
    }
    t
}
/// Mixture of `Φ⁺, Φ⁻, Ψ⁺, Ψ⁻`.
pub fn bell_diagonal(w: &[R; 4]) -> Matrix {
    let v: [[i64; 4]; 4] = [[1, 0, 0, 1], [1, 0, 0, -1], [0, 1, 1, 0], [0, 1, -1, 0]];
    (0..4)
        .map(|i| {
            (0..4)
                .map(|j| (0..4).fold(R::zero(), |t, k| t + &w[k] * rat(v[k][i] * v[k][j], 2)))
                .collect()
        })
        .collect()
}

/// Quaternion product, `[r, i, j, k]`.
pub fn quat_mul(p: &[i64; 4], q: &[i64; 4]) -> [i64; 4] {
    [
        p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3],
        p[0] * q[1] + p[1] * q[0] + p[2] * q[3] - p[3] * q[2],
        p[0] * q[2] - p[1] * q[3] + p[2] * q[0] + p[3] * q[1],
        p[0] * q[3] + p[1] * q[2] - p[2] * q[1] + p[3] * q[0],
    ]
}
/// Rotation of space by a nonzero quaternion of any length.
pub fn rotation(q: &[i64; 4]) -> Matrix {
    let conj = [q[0], -q[1], -q[2], -q[3]];
    let n: i64 = q.iter().map(|x| x * x).sum();
    let cols: Vec<[i64; 4]> = (1..4)
        .map(|a| {
            let mut e = [0; 4];
            e[a] = 1;
            quat_mul(&quat_mul(q, &e), &conj)
        })
        .collect();
    (1..4).map(|r| cols.iter().map(|c| rat(c[r], n)).collect()).collect()
}
