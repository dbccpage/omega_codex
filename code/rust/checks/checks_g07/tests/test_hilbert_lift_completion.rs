//! Exact mirror of `fm/lean/Math/WitnessedDifference/HilbertLiftCompletion.lean`: zero padding is an
//! isometric directed system, finite Cauchy-Schwarz (with the Lagrange identity), Bessel-type
//! truncation, the norm chain sup² ≤ ℓ²² ≤ ℓ¹², and the harmonic witness (ℓ²-Cauchy with modulus
//! k ↦ k + 1, not ℓ¹-Cauchy). All arithmetic is exact `BigRational`; index arithmetic is checked
//! and invalid inputs return `None`.

use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{Signed, Zero};

fn q(numerator: i64, denominator: i64) -> Q {
    Q::new(BigInt::from(numerator), BigInt::from(denominator))
}

fn qi(n: i64) -> Q {
    q(n, 1)
}

/// `1 / k` for `k ≥ 1`.
fn inv(k: usize) -> Option<Q> {
    if k == 0 {
        return None;
    }
    Some(Q::new(BigInt::from(1), BigInt::from(k as u64)))
}

fn inner(x: &[Q], y: &[Q]) -> Option<Q> {
    if x.len() != y.len() {
        return None;
    }
    Some(x.iter().zip(y).fold(Q::zero(), |s, (a, b)| s + a * b))
}

/// Zero padding from `x.len()` to `m`; `None` when `m < x.len()`.
fn embed(x: &[Q], m: usize) -> Option<Vec<Q>> {
    if m < x.len() {
        return None;
    }
    let mut out = x.to_vec();
    out.resize(m, Q::zero());
    Some(out)
}

/// The coordinates `0..k` kept, the rest zeroed; `None` when `k > f.len()`.
fn trunc(k: usize, f: &[Q]) -> Option<Vec<Q>> {
    if k > f.len() {
        return None;
    }
    Some(
        f.iter()
            .enumerate()
            .map(|(i, a)| if i < k { a.clone() } else { Q::zero() })
            .collect(),
    )
}

fn sup_norm(f: &[Q]) -> Q {
    f.iter().map(|a| a.abs()).fold(Q::zero(), |s, a| if a > s { a } else { s })
}

fn l1_norm(f: &[Q]) -> Q {
    f.iter().map(|a| a.abs()).sum()
}

fn lagrange_sum(a: &[Q], b: &[Q]) -> Q {
    let mut s = Q::zero();
    for j in 0..a.len() {
        for i in 0..j {
            let d = &a[i] * &b[j] - &a[j] * &b[i];
            s += &d * &d;
        }
    }
    s
}

/// The harmonic truncation `h_n` on `len ≥ n` coordinates.
fn harm(n: usize, len: usize) -> Option<Vec<Q>> {
    if len < n {
        return None;
    }
    (0..len)
        .map(|i| if i < n { inv(i.checked_add(1)?) } else { Some(Q::zero()) })
        .collect()
}

fn sqdist(f: &[Q], g: &[Q]) -> Option<Q> {
    if f.len() != g.len() {
        return None;
    }
    Some(f.iter().zip(g).fold(Q::zero(), |s, (a, b)| s + (a - b) * (a - b)))
}

fn l1dist(f: &[Q], g: &[Q]) -> Option<Q> {
    if f.len() != g.len() {
        return None;
    }
    Some(f.iter().zip(g).fold(Q::zero(), |s, (a, b)| s + (a - b).abs()))
}

/// `‖h_m - h_n‖₂²` for `1 ≤ n ≤ m`.
fn harmonic_sqdist(n: usize, m: usize) -> Option<Q> {
    if n < 1 || n > m {
        return None;
    }
    sqdist(&harm(m, m)?, &harm(n, m)?)
}

/// `‖h_{2n} - h_n‖₁` for `n ≥ 1`.
fn harmonic_l1_gap(n: usize) -> Option<Q> {
    if n < 1 {
        return None;
    }
    let m = n.checked_mul(2)?;
    l1dist(&harm(m, m)?, &harm(n, m)?)
}

/// All vectors of length `len` with integer entries in `-r..=r`.
fn vectors(len: usize, r: i64) -> Vec<Vec<Q>> {
    let mut out = vec![vec![]];
    for _ in 0..len {
        out = out
            .into_iter()
            .flat_map(|v| {
                (-r..=r).map(move |a| {
                    let mut w = v.clone();
                    w.push(qi(a));
                    w
                })
            })
            .collect();
    }
    out
}

#[test]
fn zero_padding_is_an_isometric_injective_directed_system() {
    let mut checked = 0;
    for n in 0..=3 {
        let vs = vectors(n, 2);
        for x in &vs {
            assert_eq!(embed(x, n).as_deref(), Some(x.as_slice()));
            for y in &vs {
                for k in 0..=2 {
                    let (px, py) = (embed(x, n + k).unwrap(), embed(y, n + k).unwrap());
                    assert_eq!(inner(&px, &py), inner(x, y));
                    assert_eq!(px == py, x == y);
                    for j in 0..=2 {
                        let twice = embed(&px, n + k + j).unwrap();
                        assert_eq!(twice, embed(x, n + k + j).unwrap());
                    }
                }
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 1 + 25 + 625 + 15625);
    assert!(embed(&[qi(1), qi(2)], 1).is_none());
    assert!(inner(&[qi(1)], &[qi(1), qi(0)]).is_none());
}

#[test]
fn cauchy_schwarz_holds_through_the_lagrange_identity() {
    let mut strict = 0;
    for n in 0..=3 {
        let vs = vectors(n, 2);
        for a in &vs {
            for b in &vs {
                let (aa, bb, ab) = (inner(a, a).unwrap(), inner(b, b).unwrap(), inner(a, b).unwrap());
                assert_eq!(&aa * &bb - &ab * &ab, lagrange_sum(a, b));
                assert!(&ab * &ab <= &aa * &bb);
                if &ab * &ab < &aa * &bb {
                    strict += 1;
                }
            }
        }
    }
    assert!(strict > 0);
    let a = [q(1, 2), q(-1, 3), q(2, 5)];
    let b = [q(3, 1), q(1, 7), q(-5, 4)];
    let ab = inner(&a, &b).unwrap();
    assert!(&ab * &ab <= inner(&a, &a).unwrap() * inner(&b, &b).unwrap());
    // negative control: replacing Σ b² by Σ ab on the right fails
    let (a, b) = ([qi(1)], [qi(2)]);
    let ab = inner(&a, &b).unwrap();
    assert!(&ab * &ab > inner(&a, &a).unwrap() * ab.clone());
}

#[test]
fn truncation_is_bessel_and_the_tail_is_the_difference() {
    let mut strict = 0;
    for len in 0..=4 {
        for f in vectors(len, 2) {
            let full = inner(&f, &f).unwrap();
            for k in 0..=len {
                let t = trunc(k, &f).unwrap();
                let kept = inner(&t, &t).unwrap();
                let tail: Q = f[k..].iter().map(|a| a * a).sum();
                assert_eq!(full, &kept + &tail);
                assert!(kept <= full);
                assert_eq!(sqdist(&f, &t).unwrap(), &full - &kept);
                if kept < full {
                    strict += 1;
                }
            }
        }
    }
    assert!(strict > 0, "negative control: the reversed inequality fails somewhere");
    assert!(trunc(3, &[qi(1)]).is_none());
}

#[test]
fn norm_chain_sup_l2_l1() {
    let (mut strict_low, mut strict_high) = (false, false);
    for len in 0..=4 {
        for f in vectors(len, 2) {
            let (s, l2, l1) = (sup_norm(&f), inner(&f, &f).unwrap(), l1_norm(&f));
            assert!(&s * &s <= l2 && l2 <= &l1 * &l1);
            strict_low |= &s * &s < l2;
            strict_high |= l2 < &l1 * &l1;
            // negative control: sup² + sup ≤ ℓ²² fails for a single unit coordinate
            if f == [qi(1)] {
                assert!(&s * &s + &s > l2);
            }
        }
    }
    assert!(strict_low && strict_high);
}

#[test]
fn harmonic_witness_is_l2_cauchy() {
    for m in 1..=40usize {
        for n in 1..=m {
            let d = harmonic_sqdist(n, m).unwrap();
            let tail: Q = (n..m).map(|i| inv(i + 1).unwrap().pow(2)).sum();
            assert_eq!(d, tail);
            assert!(&d + inv(m).unwrap() <= inv(n).unwrap());
            assert!(d <= inv(n).unwrap() - inv(m).unwrap());
            for big_m in 1..=n {
                assert!(d <= inv(big_m).unwrap());
            }
        }
    }
    for k in 1..=60usize {
        let t = inv(k + 1).unwrap();
        assert!(&t * &t + &t <= inv(k).unwrap());
    }
    // negative controls: the shifted modulus k ↦ k (bound 1/(M+1)) fails, and so does 1/n - 1/n
    assert!(harmonic_sqdist(1, 8).unwrap() > inv(2).unwrap());
    assert!(harmonic_sqdist(1, 2).unwrap() > Q::zero());
    // unit vectors are not ℓ²-Cauchy
    let e = |i: usize| (0..4).map(|j| if i == j { qi(1) } else { qi(0) }).collect::<Vec<_>>();
    assert_eq!(sqdist(&e(1), &e(3)), Some(qi(2)));
    assert!(harmonic_sqdist(0, 3).is_none() && harmonic_sqdist(3, 2).is_none());
}

#[test]
fn harmonic_witness_is_not_l1_cauchy() {
    for n in 1..=40usize {
        let g = harmonic_l1_gap(n).unwrap();
        let block: Q = (n..2 * n).map(|i| inv(i + 1).unwrap()).sum();
        assert_eq!(g, block);
        assert!(g >= q(1, 2));
        if n >= 2 {
            assert!(g > q(1, 2));
        }
    }
    // the bound 1/2 is attained at n = 1; the constant 2/3 fails there
    assert_eq!(harmonic_l1_gap(1), Some(q(1, 2)));
    assert!(harmonic_l1_gap(1).unwrap() < q(2, 3));
    assert!(harmonic_l1_gap(0).is_none());
    assert!(harmonic_l1_gap(usize::MAX).is_none());
}
