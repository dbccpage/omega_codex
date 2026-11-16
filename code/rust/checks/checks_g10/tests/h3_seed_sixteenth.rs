//! Performed census of the sixteenth carrying criterion.
//!
//! The walk is `checks_g10::h3_close_sixteenth::carrying_census`.
//! Pin H3V7N5QF `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! `ordered_pairs` is `results * results` after the exploration.
//! Layer: performed witnessing. Not a statement for every record state.

use checks_g10::h3_close_sixteenth as c;

#[test]
fn perm_counts_and_headline_maps() {
    assert_eq!(c::perms(0).len(), 1);
    assert_eq!(c::perms(1).len(), 1);
    assert_eq!(c::perms(2).len(), 2);
    assert_eq!(c::perms(3).len(), 6);
    let one = c::of_r(1, &[]);
    let ara = c::of_r(1, &[(0, 0)]);
    assert!(c::carries(&c::empty_state(), &one));
    assert!(c::carries(&one, &ara));
    assert!(!c::carries(&ara, &one));
    assert!(!c::carries(&ara, &c::empty_state()));
    let across = c::of_r(2, &[(0, 1)]);
    let diagonal = c::of_r(2, &[(0, 0)]);
    assert!(c::carries(&across, &diagonal));
    assert!(!c::carries(&diagonal, &across));
    let mixed = c::of_r(2, &[(0, 0), (0, 1)]);
    let split = c::of_r(2, &[(0, 0), (1, 1)]);
    assert!(c::mass_ok(&mixed, &split));
    assert!(!c::carries(&mixed, &split));
}

#[test]
fn one_term_two_rounds_is_sixteen_pairs() {
    let found = c::carrying_census(1, 2, 2);
    assert_eq!(found.results * found.results, found.ordered_pairs);
    assert_eq!(found.results, 4);
    assert_eq!(found.ordered_pairs, 16);
    assert!(found.criterion_agrees_with_search);
    assert_eq!(found.disagreements, 0);
    assert_eq!(found.ordered_pairs_reachable, 11);
    assert_eq!(found.ordered_pairs_unreachable, 5);
    assert_eq!(found.unordered_pairs_both_ways, 1);
    assert_eq!(found.ninth_admits, 13);
    assert_eq!(found.ninth_admits_seed_refuses, 2);
    assert_eq!(found.seed_admits_ninth_refuses, 0);
    assert_eq!(found.invariants_admit_criterion_refuses, 1);
    assert_eq!(found.results_that_reach_empty, 1);
    assert_eq!(found.results_in_the_search, 14);
    assert_eq!(found.search_rounds, 4);
}

#[test]
fn carrying_criterion_search_reports_computed_pair_count() {
    let found = c::carrying_census(3, 5, 2);
    assert_eq!(found.bound_on_terms, 3);
    assert_eq!(found.rounds, 5);
    assert_eq!(found.search_rounds, 7);
    assert_eq!(found.ordered_pairs, found.results * found.results);
    assert!(found.criterion_agrees_with_search);
    assert_eq!(found.disagreements, 0);
    assert_eq!(found.results, 167);
    assert_eq!(found.ordered_pairs, 27_889);
    assert_eq!(found.results_in_the_search, 2_651);
    assert_eq!(found.ordered_pairs_reachable, 10_099);
    assert_eq!(found.ordered_pairs_unreachable, 17_790);
    assert_eq!(found.unordered_pairs_both_ways, 596);
    assert_eq!(found.ninth_admits, 27_723);
    assert_eq!(found.ninth_admits_seed_refuses, 17_624);
    assert_eq!(found.seed_admits_ninth_refuses, 0);
    assert_eq!(found.invariants_admit_criterion_refuses, 4_227);
    assert_eq!(found.results_that_reach_empty, 1);
}
