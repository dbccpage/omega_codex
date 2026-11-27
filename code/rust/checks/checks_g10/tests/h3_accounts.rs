//! Performed witnesses for the H3 accounts.
//! The walks and counts are `checks_g10::h3_accounts`. The expected costs are
//! the measures named in the Lean docstrings, recomputed here as `n + m`,
//! `pair_count`, or the length of the walk itself.

use checks_g10::h3_accounts::*;

#[test]
fn seventh_fewest_changes_is_the_size() {
    for n in 0..5u8 {
        for m in 0..5u8 {
            let found = seventh_distance(Seventh { n, m }, 6);
            if m == 0 || n > 0 {
                let cost = usize::from(n) + usize::from(m);
                assert_eq!(found, Some(cost), "seventh ({n},{m})");
            } else {
                assert_eq!(found, None, "assertions with no term");
            }
        }
    }
}

#[test]
fn fourteenth_removal_cost_is_not_the_size() {
    let add = fourteenth_distance(Fourteenth { n: 1, loops: 0, tag: Tag::Add }, 4);
    let remove = fourteenth_distance(Fourteenth { n: 1, loops: 0, tag: Tag::Remove }, 4);
    let size = 1usize;
    assert_eq!(add, Some(size));
    assert_eq!(remove, Some(3));
    assert_ne!(remove, Some(size));
}

#[test]
fn fifteenth_admission_is_a_separate_act() {
    let plain = fifteenth_distance(Fifteenth { n: 1, admitted: false }, 3);
    let admitted = fifteenth_distance(Fifteenth { n: 1, admitted: true }, 3);
    assert_eq!(plain, Some(1));
    assert_eq!(admitted, Some(2));
    assert_ne!(admitted, Some(1));
}

#[test]
fn twelfth_record_is_not_restored() {
    let start = Recorded { n: 1, tagged: true };
    let plain = Recorded { n: 1, tagged: false };
    let kinds = [
        TwelfthKind::AddTerm,
        TwelfthKind::AddAssertion,
        TwelfthKind::Remove,
        TwelfthKind::Identify,
    ];
    for k in kinds {
        assert_ne!(twelfth_perform(start, k), plain);
        assert!(twelfth_perform(start, k).tagged);
    }
    let mixed = twelfth_run(
        Recorded { n: 2, tagged: false },
        &[TwelfthKind::Identify, TwelfthKind::AddTerm],
    );
    assert!(mixed.tagged);
    assert_eq!(coarse(1, 0), coarse(0, 1));
    assert_ne!((1u32, 0u32), (0, 1));
}

#[test]
fn eleventh_collision_is_one_relation() {
    assert!(!determines(1, 0, 0));
    assert!(determines(0, 0, 0));
}

#[test]
fn eighteenth_writings_and_letter_supply() {
    let given = Written { atom: (0, 1), a: 0, b: 1 };
    let bra = Written { atom: (1, 0), a: 0, b: 1 };
    let swapped = Written { atom: (1, 0), a: 1, b: 0 };
    assert_ne!(given, bra);
    assert_ne!(swapped, given);
    assert_ne!(swapped, bra);
    for n in 0..8u32 {
        let (f0, f1) = letter_past(n);
        assert_eq!(f0, 0);
        assert!(n < f1);
    }
}

#[test]
fn nineteenth_rewrite_keeps_the_terms() {
    let start = PartialState { n: 3, pair: Some((0, 2)) };
    let rewritten = nineteenth_rewrite(start, 0, 1);
    assert_eq!(rewritten, PartialState { n: 3, pair: Some((1, 2)) });
    assert_eq!(nineteenth_min_terms(start, 3), 3);
}

#[test]
fn twentieth_additions_diverge_from_the_round() {
    let cleared = added_count(2, 0, 2, 1);
    let one_term = added_count(1, 0, 2, 1);
    assert_eq!(cleared, -1);
    assert_eq!(one_term, -2);
    assert!(one_term < cleared);
}

#[test]
fn twentyfirst_identification_is_refused_and_the_others_continue() {
    let given = Refused { n: 2, asserted: true, legal: true };
    assert!(!twentyfirst_identify(given).legal);
    assert!(twentyfirst_add(given).legal);
    assert!(twentyfirst_remove(given).legal);
    assert!(!twentyfirst_remove(given).asserted);
}

#[test]
fn twentyfifth_deciding_cost_is_the_binomial_count() {
    for n in 0..10u32 {
        assert_eq!(pair_count(n), binom(n, 2), "C({n}, 2)");
    }
    for a in 1..6u32 {
        for b in (a + 1)..6 {
            for c in 1..6u32 {
                for d in (c + 1)..6 {
                    let value = hol(|i, j| spike(a, b, i, j), 0, c, d);
                    if (a, b) == (c, d) {
                        assert_eq!(value, 1);
                    } else {
                        assert_eq!(value, 0);
                    }
                }
            }
        }
    }
    let g = |i: u32| i as i64 * 3;
    for x in 0..4u32 {
        for y in 0..4u32 {
            for z in 0..4u32 {
                assert_eq!(hol(|i, j| g(j) - g(i), x, y, z), 0);
            }
        }
    }
}
