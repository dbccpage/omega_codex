//! Exact Euler-path witnesses for two COMPUTATIONALLY_CHECKED fermion-sign DAG nodes whose
//! computation lived only in removed Python (hamiltonian_gin_bridge, fermionic_hamiltonian).
//! AuthorityEffect: None.
//!
//! - FSP-FREE-TRIANGLE-REPRESENTATION: 3-site spinless triangle, t = 1, U = 0, two fermions,
//!   beta = 2, three Euler slices. 27 paths, 6 negative of weight 8/27, positive weights in
//!   {4/9, 1}, so no equal-weight pairing; H has spectrum {-1, -1, 2}.
//! - FSP-GIN-EQUAL-WEIGHT-PAIRING: 4-site periodic ring, U = 0, two spin-up fermions,
//!   beta = 3/2, four Euler slices. All 32 negative paths match disjoint positive paths of equal
//!   rational weight; a posting-list query over k modes does k list lookups.
//!
//! Scope fence: these finite ensembles only; no sign-problem or scaling claim.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};
use tfqm_fsp::fock::{DiscreteFermionicHamiltonian, EulerPath, FermionicLattice};

type Q = BigRational;

fn q(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

fn hamiltonian(lattice: FermionicLattice) -> DiscreteFermionicHamiltonian {
    DiscreteFermionicHamiltonian::new(lattice, Q::one(), Q::zero(), Q::zero(), 2, 0).unwrap()
}

/// Negative and positive path ids grouped by exact |weight|.
fn fibers(paths: &[EulerPath]) -> BTreeMap<Q, (Vec<usize>, Vec<usize>)> {
    let mut out: BTreeMap<Q, (Vec<usize>, Vec<usize>)> = BTreeMap::new();
    for (i, p) in paths.iter().enumerate() {
        assert!(p.abs_weight > Q::zero());
        assert_eq!(p.signed_amplitude, &p.abs_weight * Q::from_integer(p.parity_sign.into()));
        let entry = out.entry(p.abs_weight.clone()).or_default();
        if p.parity_sign < 0 { entry.0.push(i) } else { entry.1.push(i) }
    }
    out
}

fn mat_mul(a: &[Vec<Q>], b: &[Vec<Q>]) -> Vec<Vec<Q>> {
    let n = a.len();
    (0..n).map(|i| (0..n).map(|j| (0..n).fold(Q::zero(), |s, k| s + &a[i][k] * &b[k][j])).collect()).collect()
}

fn trace(a: &[Vec<Q>]) -> Q {
    (0..a.len()).fold(Q::zero(), |s, i| s + &a[i][i])
}

#[test]
fn free_triangle_has_six_unpairable_negative_paths() {
    let h = hamiltonian(FermionicLattice::triangle());
    assert_eq!(h.matrix.len(), 3);
    let paths = h.generate_sample_paths(&q(2, 1), 3).unwrap();
    assert_eq!(paths.len(), 27);
    let f = fibers(&paths);
    let negatives: usize = f.values().map(|(n, _)| n.len()).sum();
    assert_eq!(negatives, 6);
    for (w, (neg, pos)) in &f {
        if !neg.is_empty() {
            assert_eq!(*w, q(8, 27));
            assert!(pos.is_empty(), "a negative path would have an equal-weight partner");
        }
        if !pos.is_empty() {
            assert!(*w == q(4, 9) || *w == q(1, 1), "positive weight {w}");
        }
    }
    // Spectrum {-1, -1, 2}: power sums p1 = 0, p2 = 6, p3 = 6 fix the characteristic polynomial
    // x^3 - 3x - 2 = (x + 1)^2 (x - 2), hence Z = 2 e^2 + e^-4 at beta = 2.
    let h2 = mat_mul(&h.matrix, &h.matrix);
    let h3 = mat_mul(&h2, &h.matrix);
    assert_eq!((trace(&h.matrix), trace(&h2), trace(&h3)), (q(0, 1), q(6, 1), q(6, 1)));
}

#[test]
fn ring_four_negative_paths_match_equal_weight_partners() {
    let h = hamiltonian(FermionicLattice::linear_chain(4, true).unwrap());
    assert_eq!(h.matrix.len(), 6);
    let paths = h.generate_sample_paths(&q(3, 2), 4).unwrap();
    let f = fibers(&paths);
    let mut used = BTreeSet::new();
    let mut pairs = 0;
    for (neg, pos) in f.values() {
        assert!(pos.len() >= neg.len(), "fiber has more negative than positive paths");
        for (n, p) in neg.iter().zip(pos) {
            assert!(used.insert(*n) && used.insert(*p), "pairing is disjoint");
            assert_eq!(paths[*n].abs_weight, paths[*p].abs_weight);
            pairs += 1;
        }
    }
    assert_eq!(pairs, 32);
    let negatives: usize = f.values().map(|(n, _)| n.len()).sum();
    assert_eq!(negatives, 32);
    // Posting lists: mode -> paths that occupy it at some slice; a k-mode query reads k lists.
    let mut postings: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for (i, p) in paths.iter().enumerate() {
        for &idx in &p.path_indices {
            for s in 0..4 {
                if h.basis[idx].up_mask & (1 << s) != 0 {
                    postings.entry(s).or_default().insert(i);
                }
            }
        }
    }
    for k in 1..=4usize {
        let mut lookups = 0;
        let mut hit: Option<BTreeSet<usize>> = None;
        for m in 0..k {
            lookups += 1;
            let list = &postings[&m];
            hit = Some(match hit { None => list.clone(), Some(h) => h.intersection(list).copied().collect() });
        }
        assert_eq!(lookups, k);
        assert!(hit.unwrap().iter().all(|i| (0..k).all(|m| postings[&m].contains(i))));
    }
}
