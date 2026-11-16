//! Eleventh, twelfth, and thirteenth seeds, computed inside the bound.
//!
//! Pin `dbccpage/H3V7N5QF` `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! The walk lives in `src/h3_close_eleventh_thirteenth.rs`. This test calls that
//! module. It does not reimplement the search.
//!
//! Sources: `code/ninth/explore.py`, `code/eighth/changes.py`, `code/eighth/state.py`,
//! `code/fourth/state.py` `canonical` / `rewrite`, `code/fourth/changes.py` `image` /
//! `perform` (add a term), `code/xry/changes.py` `identification_map`,
//! `code/eleventh/writing.py`, `code/eleventh/explore.py` `explore_labeled`,
//! `code/twelfth/record.py`, `code/twelfth/changes.py` `recorded_perform`,
//! `code/twelfth/explore.py` `explore_recorded`, `code/thirteenth/coarse.py`,
//! `code/thirteenth/explore.py` `explore_coarse`, `code/seventh/explore.py`,
//! `code/seventh/orbits.py` `two_term_round_count`.
//!
//! Counts below are the sizes of the searches. They are not constants returned
//! in place of those searches.

use checks_g10::h3_close_eleventh_thirteenth::*;
use std::collections::{BTreeMap, BTreeSet};

#[test]
fn eleventh_colliding_writings_are_searched() {
    let bells: Vec<usize> = (0..4).map(|n| writings(n).len()).collect();
    assert_eq!(bells, vec![1, 1, 2, 5]);

    let between = two_between();
    let collide = vec![0, 0];
    let apart = vec![0, 1];
    assert!(!determines_rel(&between, &collide, Side::R));
    assert!(determines_rel(&between, &collide, Side::S));
    assert!(determines_rel(&between, &apart, Side::R));
    assert!(determines_rel(&between, &apart, Side::S));
    let two = DState::zeros(2);
    assert_eq!(two.n, 2);
    assert_eq!(identify_two(&two, 0, 1).n + 1, two.n);
    for w in writings(2) {
        if coarser_than(&collide, &w) {
            assert!(!determines_rel(&between, &w, Side::R));
        }
    }

    let grown = perform_two(&DState::zeros(1), &Change {
        kind: Kind::AddTerm,
        side: Side::R,
        x: 0,
        y: 0,
    });
    assert_eq!(grown.n, 2);
    assert_eq!(grown.r, vec![0, 0, 0, 0]);
    assert_eq!(grown.s, vec![0, 0, 0, 0]);
    let mut full = DState::zeros(2);
    full.r = vec![1, 2, 3, 4];
    full.s = vec![5, 6, 7, 8];
    let merged = identify_two(&full, 0, 1);
    assert_eq!(merged.n, 1);
    assert_eq!(merged.r, vec![10]);
    assert_eq!(merged.s, vec![26]);

    let ninth = explore_ninth(2, 5);
    let at_most_3 = count_depth_at_most(&ninth, 3);
    let at_most_4 = count_depth_at_most(&ninth, 4);
    let at_most_5 = ninth.len();
    assert_eq!(at_most_3, 12);
    assert_eq!(at_most_4, 36);
    assert_eq!(at_most_5, 101);

    let mut labeled = 0usize;
    let mut burnside = 0usize;
    let mut cost_failures = 0usize;
    for (state, depth) in ninth.iter().filter(|(_, depth)| **depth <= 4) {
        let orbits = writing_orbits(state);
        labeled += orbits.len();
        burnside += orbit_count_burnside(state);
        if *depth != state.size() {
            cost_failures += 1;
        }
    }
    assert_eq!(labeled, burnside);
    assert_eq!(labeled, 61);
    assert_eq!(cost_failures, 0);
    assert!(labeled > at_most_4);

    let empty_two = canonical_two(&DState::zeros(2));
    let round = *ninth.get(&empty_two).expect("two empty terms are reached");
    assert_eq!(round, empty_two.size());
    assert_eq!(round, 2);
    let orbits = writing_orbits(&empty_two);
    assert_eq!(orbits.len(), 2);
    assert!(orbits.iter().any(|w| w == &vec![0, 0]));
    assert!(orbits.iter().any(|w| w == &vec![0, 1]));
}

#[test]
fn twelfth_recorded_search_separates_tag_from_size() {
    let between = two_between();
    let rec = record_of(&between, 0, 1);
    assert_eq!(rec.r.loop_tags, vec![LoopTag::Xy]);
    assert!(rec.r.outgoing.is_empty() && rec.r.incoming.is_empty());
    assert!(rec.s.is_empty());
    let dropped = zero_side(&between, Side::S);
    assert_eq!(record_rel(&between, Side::R, 0, 1), record_rel(&dropped, Side::R, 0, 1));
    let swapped = record_of(&swap_state(&between), 0, 1);
    assert_eq!(swapped.r, rec.s);
    assert_eq!(swapped.s, rec.r);
    let isolated = record_of(&DState::zeros(2), 0, 1);
    assert!(isolated.is_empty());

    let ninth = explore_ninth(2, 5);
    let recorded = explore_recorded(2, 5);
    assert_eq!(ninth.len(), 101);
    assert_eq!(recorded.len(), 148);
    assert_eq!(recorded.len() - ninth.len(), 47);

    let mut failures = 0usize;
    for (item, depth) in &recorded {
        if *depth != item.state.size() {
            failures += 1;
        }
    }
    assert_eq!(failures, 47);

    let mut plain = 0usize;
    let mut empty_record = 0usize;
    let mut further = 0usize;
    for (item, depth) in &recorded {
        let bare = item.state.n == 1
            && item.state.r.iter().all(|k| *k == 0)
            && item.state.s.iter().all(|k| *k == 0);
        if !bare {
            continue;
        }
        assert_eq!(item.state.size(), 1);
        match &item.record {
            None => {
                assert_eq!(*depth, 1);
                plain += 1;
            }
            Some(record) if record.is_empty() => {
                assert_eq!(*depth, 3);
                empty_record += 1;
            }
            Some(_) => {
                assert_eq!(*depth, 5);
                further += 1;
            }
        }
    }
    assert_eq!(plain, 1);
    assert_eq!(empty_record, 1);
    assert_eq!(further, 4);
    assert_eq!(plain + empty_record + further, 6);
}

#[test]
fn thirteenth_coarser_sum_is_searched() {
    let between = two_between();
    let swapped = swap_state(&between);
    assert_ne!(canonical_two(&between), canonical_two(&swapped));
    assert_eq!(coarse_of(&between), coarse_of(&swapped));
    let empty_two = DState::zeros(2);
    let add_r = perform_two(
        &empty_two,
        &Change {
            kind: Kind::AddAssertion,
            side: Side::R,
            x: 0,
            y: 1,
        },
    );
    let add_s = perform_two(
        &empty_two,
        &Change {
            kind: Kind::AddAssertion,
            side: Side::S,
            x: 0,
            y: 1,
        },
    );
    assert_ne!(canonical_two(&add_r), canonical_two(&add_s));
    assert_eq!(coarse_of(&add_r), coarse_of(&add_s));
    assert_eq!(between.cell(Side::R, 0, 0), 0);
    assert_eq!(swapped.cell(Side::S, 0, 0), 0);

    let ninth = explore_ninth(2, 5);
    assert_eq!(ninth.len(), 101);
    let mut determining = 0usize;
    let mut coarse: BTreeMap<OneState, u32> = BTreeMap::new();
    for (state, round) in &ninth {
        let unique = splits_of(state) == 1;
        let nothing = state.r.iter().all(|k| *k == 0) && state.s.iter().all(|k| *k == 0);
        assert_eq!(unique, nothing);
        if unique {
            determining += 1;
        }
        let written = coarse_of(state);
        let slot = coarse.entry(written).or_insert(*round);
        if *round < *slot {
            *slot = *round;
        }
    }
    assert_eq!(determining, 3);
    let mut coarse_failures = 0usize;
    for (written, round) in &coarse {
        if *round != written.size() {
            coarse_failures += 1;
        }
    }
    assert_eq!(coarse_failures, 0);
    let seventh = explore_seventh(2, 5);
    for (state, round) in &seventh {
        assert_eq!(*round, state.size());
    }
    let closed: u32 = (0..=5).map(two_term_round_count).sum();
    assert_eq!(seventh.len(), closed as usize);
    let seventh_keys: BTreeSet<OneState> = seventh.keys().cloned().collect();
    let coarse_keys: BTreeSet<OneState> = coarse.keys().cloned().collect();
    assert_eq!(coarse_keys, seventh_keys);
    assert_eq!(coarse.len(), 25);
    assert!(coarse.len() < ninth.len());

    let between_cost = *coarse.get(&coarse_of(&between)).expect("0 r 1 has a coarser result");
    assert_eq!(between_cost, between.size());
    assert_eq!(between_cost, 3);
    let one = coarse_of(&DState::zeros(1));
    assert_eq!(*coarse.get(&one).expect("one empty term"), one.size());
    assert_eq!(one.size(), 1);
}
