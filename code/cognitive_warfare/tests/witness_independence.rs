//! Rust checks for DER-10603 (test civ slice 1: independence of witnesses).
//! Each test names the Lean theorem of
//! `CognitiveWarfare.TestCiv.WitnessIndependence` it exercises.

use inquiry_boundary::witness_independence::*;
use std::collections::BTreeSet;

fn set(xs: &[usize]) -> BTreeSet<usize> {
    xs.iter().copied().collect()
}

/// `six_sources_thousand_repeaters`, `fan_k_witnesses`, `fan_outlet_k_witnesses`.
#[test]
fn six_sources_one_outlet_thousand_repeaters() {
    let c = fan(6, 1000);
    assert_eq!(c.size(), 1007);
    let sources = set(&[0, 1, 2, 3, 4, 5]);
    for b in 7..1007 {
        assert_eq!(c.origins(b), sources, "repeater {b}");
    }
    // Lean budget: 3 steps for a repeater, 2 for the outlet.
    for b in [7, 500, 1006] {
        assert_eq!(c.origins_fuel(3, b), sources);
        assert!(c.origins_fuel(2, b).is_empty(), "budget 2 is too short for a repeater");
    }
    assert_eq!(c.origins_fuel(2, 6), sources);
    assert!(c.authority[6], "the outlet wears the uniform");
    assert_eq!(c.civ_witness_count(), 6);
    assert_eq!(c.civ_witness_count_fuel(3), 6);
}

/// `fan_k_witnesses` across k and n: the count is k, whatever n.
#[test]
fn fan_count_is_k_for_every_n() {
    for k in 0..8 {
        for n in 0..40 {
            let c = fan(k, n);
            for b in k + 1..c.size() {
                assert_eq!(c.witness_count(b), k);
                assert_eq!(c.origins_fuel(3, b).len(), k);
            }
        }
    }
}

/// `star_one_witness`: a thousand repeaters of one observer are one witness.
#[test]
fn star_repeaters_are_one_witness() {
    for n in [1, 2, 10, 1000] {
        let c = star(n);
        for b in 1..=n {
            assert_eq!(c.origins(b), set(&[0]));
            assert_eq!(c.origins_fuel(2, b), set(&[0]));
        }
    }
}

/// `ring_voices_without_witness`, `no_observer_count_zero`: circular reporting.
#[test]
fn circular_reporting_has_voices_and_no_witness() {
    for n in 0..25 {
        let c = ring(n);
        assert_eq!(c.size(), n + 1);
        assert_eq!(c.civ_witness_count(), 0);
        assert_eq!(c.civ_witness_count_fuel(3 * (n + 1)), 0);
    }
    // One observer added anywhere in the ring makes every voice stand on it.
    let mut c = ring(9);
    c.observes[4] = true;
    for b in 0..10 {
        assert_eq!(c.origins(b), set(&[4]));
    }
}

/// `no_witness_count_from_voices`: three voices, one witness or three.
#[test]
fn voice_count_does_not_decide_witness_count() {
    let (a, b) = (star(2), three_observers());
    assert_eq!(a.size(), b.size());
    assert_eq!(a.civ_witness_count_fuel(3), 1);
    assert_eq!(b.civ_witness_count_fuel(3), 3);
}

/// Two alarms downstream of one source are one signal, not two: what a
/// two-signal gate must see before it treats them as independent.
#[test]
fn two_alarms_from_one_source_are_one_witness() {
    let c = fan(1, 2); // source 0, outlet 1, alarms 2 and 3
    assert_eq!(c.joint_witnesses(&[2, 3]).len(), 1);
    let d = three_observers();
    assert_eq!(d.joint_witnesses(&[0, 1]).len(), 2);
}

/// Every civ on 4 actors: each actor hears from any subset of the others
/// (cycles allowed), any observation pattern. The graph search, the Lean
/// mirror at budget `size`, and transitive closure agree; the Lean lemmas
/// `relay_inherits`, `unsourced_has_no_origin` and `authority_not_counted`
/// hold on each instance.
#[test]
fn exhaustive_four_actor_civs() {
    const N: usize = 4;
    let mut checked = 0usize;
    let mut relays = 0usize;
    for heard_code in 0u32..(1 << (N * (N - 1))) {
        let heard: Vec<Vec<usize>> = (0..N)
            .map(|b| {
                let others: Vec<usize> = (0..N).filter(|&a| a != b).collect();
                let bits = (heard_code >> (b * (N - 1))) & ((1 << (N - 1)) - 1);
                others.iter().enumerate().filter(|(i, _)| bits >> i & 1 == 1).map(|(_, &a)| a).collect()
            })
            .collect();
        for obs_code in 0u32..(1 << N) {
            let c = Civ {
                observes: (0..N).map(|b| obs_code >> b & 1 == 1).collect(),
                heard: heard.clone(),
                authority: vec![false; N],
            };
            let mut uniformed = c.clone();
            uniformed.authority = vec![true; N];
            for b in 0..N {
                let o = c.origins(b);
                assert_eq!(o, origins_by_closure(&c, b));
                assert_eq!(o, c.origins_fuel(N, b));
                assert_eq!(o, uniformed.origins_fuel(N, b));
                for r in 0..N {
                    if !c.observes[b] && c.heard[b].is_empty() {
                        assert!(!c.reach_fuel(N, b, r));
                    }
                    if let [a] = c.heard[b][..] {
                        if !c.observes[b] {
                            relays += 1;
                            assert_eq!(c.reach_fuel(N, b, r), c.reach_fuel(N - 1, a, r));
                        }
                    }
                }
                assert!(o.len() <= c.size());
            }
            if obs_code == 0 {
                assert_eq!(c.civ_witness_count(), 0);
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 65_536);
    assert!(relays > 0);
}
