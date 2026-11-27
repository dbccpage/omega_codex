//! Field checks for the censuses returned by `checks_g10::h3_discharge_sixteenth`.
//!
//! Pin `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! The assertions follow the fields of `h3_seed_sixteenth`.
//! These field checks are the returned censuses. They are not the open carrying-criterion wording.

use checks_g10::h3_discharge_sixteenth as d;

#[test]
fn one_term_two_rounds_is_sixteen_pairs() {
    let found = d::census_one_term();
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
fn bound_three_rounds_five_extra_two_fields() {
    let found = d::census_bound_three();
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
