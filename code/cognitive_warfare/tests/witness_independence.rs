//! Rust checks for DER-10603 (test civ slice 1: independence of witnesses).
//! Each test names the Lean theorem of
//! `CognitiveWarfare.TestCiv.WitnessIndependence` it exercises.

use inquiry_boundary::witness_independence::*;
use std::collections::BTreeSet;

fn set(xs: &[usize]) -> BTreeSet<usize> {
    xs.iter().copied().collect()
}

/// The carrier is closed (Lean `Fin size`): malformed civs and queries for
/// actors outside the civ are refused, never indexed.
#[test]
fn finite_domain_refusals() {
    assert_eq!(
        Civ::new(vec![false; 2], vec![vec![]; 3], vec![false; 2]),
        Err(CivError::UnequalLengths { observes: 2, heard: 3, authority: 2 })
    );
    assert_eq!(
        Civ::new(vec![false; 2], vec![vec![]; 2], vec![false; 1]),
        Err(CivError::UnequalLengths { observes: 2, heard: 2, authority: 1 })
    );
    // The reviewer's case: actors {0, 1}, 0 hears from undeclared 2.
    assert_eq!(
        Civ::new(vec![false, true], vec![vec![2], vec![]], vec![false; 2]),
        Err(CivError::DanglingHearing { from: 0, to: 2, size: 2 })
    );
    let s = star(0);
    let unknown = CivError::UnknownActor { actor: 1, size: 1 };
    assert_eq!(s.origins(1), Err(unknown.clone()));
    assert_eq!(s.origins_fuel(2, 1), Err(unknown.clone()));
    assert_eq!(s.witness_count(1), Err(unknown.clone()));
    assert_eq!(s.reach_fuel(2, 0, 1), Err(unknown.clone()));
    assert_eq!(origins_by_closure(&s, 1), Err(unknown));
    assert_eq!(s.with_authority(vec![]), Err(CivError::UnequalLengths { observes: 1, heard: 1, authority: 0 }));
    let empty = Civ::new(vec![], vec![], vec![]).unwrap();
    assert_eq!(empty.civ_witness_count(), 0);
    assert!(empty.origins(0).is_err());

    // A caller-supplied large fuel must not recurse or overflow on cycles.
    // At fuel 1 only the current actor may count; fuel 2 sees one hearing hop.
    let cyclic = Civ::new(vec![false, true], vec![vec![0, 1], vec![1]], vec![false; 2]).unwrap();
    assert!(!cyclic.reach_fuel(1, 0, 1).unwrap());
    assert!(cyclic.reach_fuel(2, 0, 1).unwrap());
    assert_eq!(cyclic.origins_fuel(usize::MAX, 0).unwrap(), set(&[1]));
    assert!(cyclic.reach_fuel(usize::MAX, 0, 1).unwrap());
    assert!(ring(0).origins_fuel(usize::MAX, 0).unwrap().is_empty());
}

/// `six_sources_thousand_repeaters`, `fan_k_witnesses`, `fan_outlet_k_witnesses`.
#[test]
fn six_sources_one_outlet_thousand_repeaters() {
    let c = fan(6, 1000);
    assert_eq!(c.size(), 1007);
    let sources = set(&[0, 1, 2, 3, 4, 5]);
    for b in 7..1007 {
        assert_eq!(c.origins(b).unwrap(), sources, "repeater {b}");
    }
    // Lean budget: 3 steps for a repeater, 2 for the outlet.
    for b in [7, 500, 1006] {
        assert_eq!(c.origins_fuel(3, b).unwrap(), sources);
        assert!(c.origins_fuel(2, b).unwrap().is_empty(), "budget 2 is too short for a repeater");
    }
    assert_eq!(c.origins_fuel(2, 6).unwrap(), sources);
    assert!(c.authority(6).unwrap(), "the outlet wears the uniform");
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
                assert_eq!(c.witness_count(b).unwrap(), k);
                assert_eq!(c.origins_fuel(3, b).unwrap().len(), k);
            }
        }
    }
}

/// `star_one_witness`: a thousand repeaters of one observer go back to one.
#[test]
fn star_repeaters_are_one_witness() {
    for n in [1, 2, 10, 1000] {
        let c = star(n);
        for b in 1..=n {
            assert_eq!(c.origins(b).unwrap(), set(&[0]));
            assert_eq!(c.origins_fuel(2, b).unwrap(), set(&[0]));
        }
    }
}

/// Relay invariance on a small case: duplicate hearing edges and extra
/// repeaters change no origin set.
#[test]
fn duplicate_edges_and_extra_repeaters_change_nothing() {
    let base = fan(3, 2);
    let mut heard: Vec<Vec<usize>> = (0..base.size()).map(|b| base.heard(b).unwrap().to_vec()).collect();
    heard[4].extend([3, 3, 3]);
    heard[3].extend([0, 1, 2]);
    let obs: Vec<bool> = (0..base.size()).map(|b| base.observes(b).unwrap()).collect();
    let dup = Civ::new(obs, heard, vec![false; base.size()]).unwrap();
    let bigger = fan(3, 200);
    for b in 0..base.size() {
        assert_eq!(dup.origins(b), base.origins(b));
        assert_eq!(bigger.origins(b), base.origins(b));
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
}

/// `no_witness_count_from_voices`: three voices, one origin or three.
#[test]
fn voice_count_does_not_decide_witness_count() {
    let (a, b) = (star(2), three_observers());
    assert_eq!(a.size(), b.size());
    assert_eq!(a.civ_witness_count_fuel(3), 1);
    assert_eq!(b.civ_witness_count_fuel(3), 3);
}

/// The size of a union of origin sets is not a two-signal criterion. Each
/// case below has a union of 2 origins and must not pass as two separated
/// signals.
#[test]
fn union_size_is_not_two_signal_independence() {
    // actors 0, 1 observe; 2 and 3 both heard from 0 and 1; 4 heard nothing.
    let c = Civ::new(
        vec![true, true, false, false, false],
        vec![vec![], vec![], vec![0, 1], vec![0, 1], vec![]],
        vec![false; 5],
    )
    .unwrap();
    let union = |s: &[BTreeSet<usize>]| s.iter().flatten().copied().collect::<BTreeSet<_>>().len();
    for signals in [[2, 3], [2, 2], [2, 4]] {
        let per = c.signal_origins(&signals).unwrap();
        assert_eq!(union(&per), 2, "{signals:?}");
        assert!(!provenance_separated(&per[0], &per[1]), "{signals:?}");
    }
    // Two alarms downstream of one source are not separated either.
    let f = fan(1, 2);
    let per = f.signal_origins(&[2, 3]).unwrap();
    assert!(!provenance_separated(&per[0], &per[1]));
    // Two observers each seeing for themselves pass this condition, which is
    // still only necessary: the typed EIS checks are not modelled here.
    let t = three_observers();
    let per = t.signal_origins(&[0, 1]).unwrap();
    assert!(provenance_separated(&per[0], &per[1]));
}

/// Every civ on 4 actors: each actor hears from any subset of the actors,
/// itself included (cycles and self-links allowed), with any observation
/// pattern: 2^16 hearing graphs times 16 masks = 1,048,576 civs. The graph
/// search, the Lean mirror at budget `size`, and transitive closure agree;
/// `relay_inherits`, `unsourced_has_no_origin` and `authority_same_origins`
/// hold on each instance.
#[test]
fn exhaustive_four_actor_civs() {
    const N: usize = 4;
    let mut checked = 0usize;
    let mut relays = 0usize;
    for heard_code in 0u32..(1 << (N * N)) {
        let heard: Vec<Vec<usize>> =
            (0..N).map(|b| (0..N).filter(|&a| heard_code >> (b * N + a) & 1 == 1).collect()).collect();
        for obs_code in 0u32..(1 << N) {
            let c = Civ::new((0..N).map(|b| obs_code >> b & 1 == 1).collect(), heard.clone(), vec![false; N])
                .unwrap();
            let uniformed = c.with_authority(vec![true; N]).unwrap();
            for b in 0..N {
                let o = c.origins(b).unwrap();
                assert_eq!(o, origins_by_closure(&c, b).unwrap());
                assert_eq!(o, c.origins_fuel(N, b).unwrap());
                assert_eq!(o, uniformed.origins(b).unwrap());
                let obs_b = c.observes(b).unwrap();
                let hb = c.heard(b).unwrap();
                if !obs_b && hb.is_empty() {
                    assert!(o.is_empty());
                }
                if let [a] = *hb {
                    if !obs_b {
                        relays += 1;
                        for r in 0..N {
                            assert_eq!(c.reach_fuel(N, b, r), c.reach_fuel(N - 1, a, r));
                        }
                    }
                }
            }
            if obs_code == 0 {
                assert_eq!(c.civ_witness_count(), 0);
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 1_048_576);
    assert!(relays > 0);
}
