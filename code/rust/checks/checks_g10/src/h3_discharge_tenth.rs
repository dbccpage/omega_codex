//! Tenth discharge call.
//!
//! Pin `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Source of the walk: `h3_close_ninth_tenth`.
//! Task: the one-term state tagged clearable, and the one-step bare identification.
//! Comparison class: tagged neighbours of `h3_close_ninth_tenth`.
//! Cost measure: the length returned by `tagged_distance`.
//! From the empty start the clearable one-term state has length 3 and term count 1.
//! The two-term state with no atoms reaches that clearable state in one step.
//! The cross-assertion identification is uncleared.

use crate::h3_close_ninth_tenth::*;

pub fn discharge_tenth() {
    let origin = start();
    let nothing = one_term_nothing();
    let clear = one_term_clearable();
    assert_ne!(nothing, clear);
    assert_eq!(clear.n, 1);
    assert_eq!(tagged_distance(&origin, &nothing, 3), Some(1));
    assert_eq!(tagged_distance(&origin, &clear, 3), Some(3));
    assert_eq!(tagged_distance(&origin, &clear, 2), None);
    assert_ne!(Some(clear.n), tagged_distance(&origin, &clear, 3));

    let two_bare = Tagged {
        n: 2,
        atoms: Vec::new(),
        tag: Tag::NothingLeft,
    };
    assert_eq!(tagged_distance(&two_bare, &clear, 1), Some(1));

    let crossed = cross_assertion_identify();
    assert_eq!(crossed.tag, Tag::Uncleared);
    assert_eq!(crossed.n, 1);
    assert_ne!(crossed, clear);
}
