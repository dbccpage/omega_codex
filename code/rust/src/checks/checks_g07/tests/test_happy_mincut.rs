//! Checks for DER-12801 (`BlackHoles.HappyMincut`, Rust module
//! `omega_codex_kernels::spine::information::happy_mincut`).
//!
//! What is compared with what:
//! - every local and pushed operator of the Lean patch lies in the 32-element stabilizer group
//!   of one pentagon (five-qubit code with its bulk leg in `|0_L⟩`), built here from Pauli words;
//!   the pushes carry `X` and `Z` on the internal leg; the local block is the whole subgroup with
//!   `I` on the internal leg;
//! - the 20 boundary generators commute pairwise and have rank 20 (as the Lean theorem says);
//! - for all 380 contiguous intervals: entropy from `A` equals entropy from its complement (a pure
//!   stabilizer state), the min cut by search over all 64 side assignments equals the Lean closed
//!   formula's counts, 340 equalities, 40 cases of entropy + 1 = min cut, none above;
//! - the 40 deficits are exactly 8 per outer block under the 5-fold rotation, all of length 8..12.
//!
//! The entropy formula for stabilizer states is a term; this is one finite patch, not RT.

use omega_codex_kernels::spine::information::happy_mincut::{
    boundary_gens, commute, entropies, local_block, mincut_by_search, mul, pentagon_group, push_x,
    push_z, rank_on, P,
};

fn with_leg0(leg0: P, rest: &[P]) -> Vec<P> {
    let mut w = vec![leg0];
    w.extend_from_slice(rest);
    w
}

#[test]
fn patch_operators_lie_in_the_pentagon_group() {
    let g = pentagon_group();
    assert_eq!(g.len(), 32);
    let set: std::collections::BTreeSet<Vec<P>> = g.iter().cloned().collect();
    assert_eq!(set.len(), 32, "the five generators are independent");
    for a in &g {
        for b in &g {
            assert!(commute(a, b));
        }
    }
    for l in local_block() {
        assert!(set.contains(&with_leg0(0, &l)), "{l:?}");
    }
    assert!(set.contains(&with_leg0(1, &push_x())));
    assert!(set.contains(&with_leg0(2, &push_z())));
    // the local block generates every group element with I on the internal leg (8 elements)
    let inner: Vec<&Vec<P>> = g.iter().filter(|e| e[0] == 0).collect();
    assert_eq!(inner.len(), 8);
    let lb = local_block();
    let mut span = std::collections::BTreeSet::new();
    for m in 0..8u32 {
        let mut e = vec![0; 4];
        for (i, w) in lb.iter().enumerate() {
            if (m >> i) & 1 == 1 {
                e = mul(&e, w);
            }
        }
        span.insert(with_leg0(0, &e));
    }
    assert_eq!(span, inner.into_iter().cloned().collect());
}

#[test]
fn boundary_generators_commute_with_full_rank() {
    let g = boundary_gens();
    assert_eq!(g.len(), 20);
    for a in &g {
        for b in &g {
            assert!(commute(a, b));
        }
    }
    assert_eq!(rank_on(&g, &|_| true), 20);
}

#[test]
fn entropy_against_mincut_on_all_380_intervals() {
    let g = boundary_gens();
    let (mut eq, mut deficit, mut above) = (0, 0, 0);
    let mut deficits = Vec::new();
    for start in 0..20 {
        for len in 1..20 {
            let (s, s_comp) = entropies(&g, start, len);
            assert_eq!(s, s_comp, "complement ({start}, {len})");
            let c = mincut_by_search(start, len);
            if s == c {
                eq += 1;
            } else if s + 1 == c {
                deficit += 1;
                deficits.push((start, len));
            } else {
                above += 1;
            }
            assert!(s <= c);
        }
    }
    assert_eq!((eq, deficit, above), (340, 40, 0));
    assert!(deficits.iter().all(|&(_, l)| (8..=12).contains(&l)));
    // 5-fold rotation by one outer block (4 qubits) maps the deficit set to itself
    let set: std::collections::BTreeSet<_> = deficits.iter().cloned().collect();
    for &(s, l) in &deficits {
        assert!(set.contains(&((s + 4) % 20, l)));
    }
    for k in 0..5 {
        assert_eq!(deficits.iter().filter(|&&(s, _)| s / 4 == k).count(), 8);
    }
}
