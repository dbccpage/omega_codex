use lggr_derivations::{
    q,
    volume_i::{five_trace_sample, samples, summary, Verdict},
};
use std::collections::BTreeSet;

#[test]
fn v1_all_boolean_normal_forms_and_packet_fibers() {
    let triples: Vec<_> = (0..8).map(Verdict::from_code).collect();
    for &x in &triples {
        assert!(matches!(x.defect(), -1..=1));
        assert_eq!(x.defect() == -1, x.local() && !x.global);
        assert_eq!(x.defect() == 1, !x.local() && x.global);
        assert_eq!(x.defect() == 0, x.local() == x.global);
        for &y in &triples {
            if x.diagnostic_class() == y.diagnostic_class() {
                assert_eq!(x.defect(), y.defect());
            }
            if x.defect() == y.defect() && x.local() == y.local() {
                assert_eq!(x.global, y.global);
            }
            if x.defect() == y.defect() && x.global == y.global {
                assert_eq!(x.local(), y.local());
            }
        }
    }
    let all_green = Verdict::from_code(7);
    let all_red = Verdict::from_code(0);
    assert_eq!(all_green.defect(), all_red.defect());
    assert_ne!(all_green.local(), all_red.local());
    assert_ne!(all_green.global, all_red.global);
}

#[test]
fn v1_count_moments_failure_partition_and_strict_guard() {
    let mut checked = 0;
    for n in 0..=5 {
        for s in samples(n) {
            let [len, local, global, ngd, pgd, zdr, egd, delta, lrgr] = summary(&s);
            assert_eq!(global - local, delta);
            assert_eq!(delta, s.iter().map(|t| t.defect()).sum::<i64>());
            assert_eq!(ngd + pgd + zdr, len);
            assert_eq!(egd, ngd + pgd);
            assert_eq!(egd + zdr, len);
            assert_eq!(egd == 0, s.iter().all(|t| t.defect() == 0));
            assert_eq!(egd + delta, 2 * pgd);
            assert_eq!(egd - delta, 2 * ngd);
            assert!(ngd <= local);
            assert_eq!(len - global, ngd + lrgr);
            assert_eq!(ngd < len - global, lrgr > 0);
            if s.iter().all(|t| t.local()) {
                assert_eq!(lrgr, 0);
                assert_eq!(pgd, 0);
                assert_eq!(ngd, egd);
                assert_eq!(ngd, len - global);
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 37_449);
}

#[test]
fn v1_five_trace_rates_are_exact_and_not_population_estimates() {
    let [n, l, g, ngd, _, _, _, d, _] = summary(&five_trace_sample());
    assert_eq!([n, l, g, ngd, d], [5, 3, 1, 2, -2]);
    assert_eq!(q(l) / q(n), q(3) / q(5));
    assert_eq!(q(g) / q(n), q(1) / q(5));
    assert_eq!(q(ngd) / q(n), q(2) / q(5));
    assert_eq!(q(d) / q(n), q(-2) / q(5));
}

#[test]
fn v1_dashboard_countermodels_and_cancellation() {
    let a = summary(&[Verdict::from_code(7)]);
    let b = summary(&[Verdict::from_code(6)]);
    assert_eq!(a[1], b[1]);
    for k in [2, 3, 7] {
        assert_ne!(a[k], b[k]);
    }
    let cancel = summary(&[Verdict::from_code(6), Verdict::from_code(1)]);
    let clean = summary(&[Verdict::from_code(7), Verdict::from_code(0)]);
    for k in [0, 1, 2, 7] {
        assert_eq!(cancel[k], clean[k]);
    }
    for k in [3, 4, 5, 6] {
        assert_ne!(cancel[k], clean[k]);
    }
    assert_eq!(cancel[7], 0);
    assert_eq!(cancel[6], 2);
}

#[test]
fn v1_three_defect_classes_and_four_diagnostic_classes_are_distinct_tasks() {
    let triples: Vec<_> = (0..8).map(Verdict::from_code).collect();
    assert_eq!(
        triples
            .iter()
            .map(|t| t.defect())
            .collect::<BTreeSet<_>>()
            .len(),
        3
    );
    assert_eq!(
        triples
            .iter()
            .map(|t| t.diagnostic_class())
            .collect::<BTreeSet<_>>()
            .len(),
        4
    );
    for bits in 0_u16..256 {
        let key = |i: usize| (bits >> i) & 1;
        let exact_defect = (0..8).all(|i| {
            (0..8).all(|j| (key(i) == key(j)) == (triples[i].defect() == triples[j].defect()))
        });
        let exact_pair = (0..8).all(|i| {
            (0..8).all(|j| {
                (key(i) == key(j))
                    == (triples[i].diagnostic_class() == triples[j].diagnostic_class())
            })
        });
        assert!(!exact_defect && !exact_pair);
    }
    // A three-valued key is exact for the defect, but not for the verdict pair.
    assert_eq!(triples[0].defect(), triples[7].defect());
    assert_ne!(triples[0].diagnostic_class(), triples[7].diagnostic_class());
}

#[test]
fn v1_carrier_mixing_and_postprocessing_on_all_two_state_maps() {
    let maps: Vec<[bool; 2]> = (0..4).map(|n| [n & 1 != 0, n & 2 != 0]).collect();
    let states = [(0_usize, 0_usize), (0, 1), (1, 0), (1, 1)];
    let mut witnessed = 0;
    for p1 in &maps {
        for p2 in &maps {
            for e1 in &maps {
                for e2 in &maps {
                    for global_bits in 0..16 {
                        let packet = |i: usize| (p1[states[i].0], p2[states[i].1]);
                        let local = |i: usize| e1[packet(i).0 as usize] && e2[packet(i).1 as usize];
                        let global = |i: usize| global_bits & (1 << i) != 0;
                        for i in 0..4 {
                            for j in 0..4 {
                                if packet(i) == packet(j) {
                                    assert_eq!(local(i), local(j));
                                    for downstream_bits in 0..16 {
                                        let downstream = |p: (bool, bool)| {
                                            downstream_bits
                                                & (1 << (2 * p.0 as usize + p.1 as usize))
                                                != 0
                                        };
                                        assert_eq!(downstream(packet(i)), downstream(packet(j)));
                                    }
                                    if local(i) && global(i) != global(j) {
                                        assert!(!global(i) || !global(j));
                                        assert_eq!(i64::from(global(i)) + i64::from(global(j)), 1);
                                        assert_eq!(i64::from(local(i)) + i64::from(local(j)), 2);
                                        witnessed += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert!(witnessed > 0);
    // Dropping shared-fiber membership permits different global verdicts with no NGD.
    assert_eq!(Verdict::from_code(7).defect(), 0);
    assert_eq!(Verdict::from_code(0).defect(), 0);
}

#[test]
fn v1_mutant_accounting_is_rejected_by_explicit_countermodels() {
    let t = Verdict::from_code(6);
    assert_ne!(i64::from(t.local()) - i64::from(t.global), t.defect());
    let rr = summary(&[Verdict::from_code(0)]);
    assert_ne!(rr[0] - rr[2], rr[3]); // omitting LRGR loses a failure
    let pgd = summary(&[Verdict::from_code(1)]);
    assert_ne!(pgd[6] + pgd[7], 2 * pgd[3]); // wrong orientation of moment
}
