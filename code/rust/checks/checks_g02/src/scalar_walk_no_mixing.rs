//! Finite mirror of DER-12602 (`WitnessedDifference.ScalarWalkNoMixing`): the one-component
//! walk `(U f)(x) = a f(x-1) + b f(x) + c f(x+1)` on `Z/p` over the Gaussian rationals.
//! Exact arithmetic only.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

pub type Q = BigRational;

pub fn q(n: i64, d: i64) -> Q {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// A Gaussian rational `re + i im`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct G {
    pub re: Q,
    pub im: Q,
}

impl G {
    pub fn new(re: Q, im: Q) -> Self {
        G { re, im }
    }
    pub fn r(n: i64, d: i64) -> Self {
        G::new(q(n, d), Q::zero())
    }
    pub fn zero() -> Self {
        G::new(Q::zero(), Q::zero())
    }
    pub fn one() -> Self {
        G::new(Q::one(), Q::zero())
    }
    pub fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }
    pub fn add(&self, o: &G) -> G {
        G::new(&self.re + &o.re, &self.im + &o.im)
    }
    pub fn mul(&self, o: &G) -> G {
        G::new(&self.re * &o.re - &self.im * &o.im, &self.re * &o.im + &self.im * &o.re)
    }
    pub fn conj(&self) -> G {
        G::new(self.re.clone(), -self.im.clone())
    }
    pub fn norm(&self) -> Q {
        &self.re * &self.re + &self.im * &self.im
    }
}

/// Matrix of a translation-invariant walk on `Z/p` with tap `taps[k]` at offset `k - r`
/// (`(U f)(x) = Σ_k taps[k] f(x + k - r)`). For the scalar walk `taps = [a, b, c]`, `r = 1`.
pub fn circulant(p: usize, taps: &[G], r: usize) -> Vec<Vec<G>> {
    let mut m = vec![vec![G::zero(); p]; p];
    for x in 0..p {
        for (k, t) in taps.iter().enumerate() {
            let y = (x + p * taps.len() + k - r) % p;
            m[x][y] = m[x][y].add(t);
        }
    }
    m
}

/// `M† M = I`, exactly.
pub fn is_unitary(m: &[Vec<G>]) -> bool {
    let p = m.len();
    for i in 0..p {
        for j in 0..p {
            let mut s = G::zero();
            for row in m {
                s = s.add(&row[i].conj().mul(&row[j]));
            }
            let want = if i == j { G::one() } else { G::zero() };
            if s != want {
                return false;
            }
        }
    }
    true
}

pub fn nonzero_count(taps: &[G]) -> usize {
    taps.iter().filter(|t| !t.is_zero()).count()
}

/// The 17 census values: 0, the unit phases ±1, ±i, (±3±4i)/5,
/// and the non-units ±1/2, ±i/2, (1±i)/2, -1/3, 2/3.
pub fn census_values() -> Vec<G> {
    let mut v = vec![G::zero()];
    for s in [1i64, -1] {
        v.push(G::r(s, 1));
        v.push(G::new(Q::zero(), q(s, 1)));
        v.push(G::new(q(3 * s, 5), q(4, 5)));
        v.push(G::new(q(3 * s, 5), q(-4, 5)));
        v.push(G::r(s, 2));
        v.push(G::new(Q::zero(), q(s, 2)));
        v.push(G::new(q(1, 2), q(s, 2)));
    }
    v.push(G::r(-1, 3));
    v.push(G::r(2, 3));
    v
}

/// All `(a, b, c)` from `census_values()` whose scalar walk is unitary on `Z/p`:
/// returned as (total unitary, of which single-term).
pub fn unitary_census(p: usize) -> (usize, usize) {
    let vals = census_values();
    let (mut total, mut single) = (0, 0);
    for a in &vals {
        for b in &vals {
            for c in &vals {
                let taps = [a.clone(), b.clone(), c.clone()];
                if is_unitary(&circulant(p, &taps, 1)) {
                    total += 1;
                    if nonzero_count(&taps) == 1 {
                        single += 1;
                    }
                }
            }
        }
    }
    (total, single)
}

/// Apply a matrix to a vector.
pub fn apply(m: &[Vec<G>], f: &[G]) -> Vec<G> {
    m.iter().map(|row| row.iter().zip(f).fold(G::zero(), |s, (u, v)| s.add(&u.mul(v)))).collect()
}

/// Two-component coined walk on `Z/p`: coin `C` on the internal pair, then component 0 steps
/// right and component 1 steps left. State is `[(up, down); p]`.
pub fn coined_step(p: usize, coin: &[[G; 2]; 2], s: &[(G, G)]) -> Vec<(G, G)> {
    let mut out = vec![(G::zero(), G::zero()); p];
    for x in 0..p {
        let (u, d) = &s[x];
        let u2 = coin[0][0].mul(u).add(&coin[0][1].mul(d));
        let d2 = coin[1][0].mul(u).add(&coin[1][1].mul(d));
        out[(x + 1) % p].0 = out[(x + 1) % p].0.add(&u2);
        out[(x + p - 1) % p].1 = out[(x + p - 1) % p].1.add(&d2);
    }
    out
}
