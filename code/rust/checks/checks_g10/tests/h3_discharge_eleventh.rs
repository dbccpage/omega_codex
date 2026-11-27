//! Eleventh remainder. Calls `checks_g10::h3_discharge_eleventh`.

use checks_g10::h3_discharge_eleventh::{
    canonical_writing, coarser, collide, collision_separates, eleventh_witness_ok,
    quotient_canonical, size, swap_names, swap_relations, two_between, writing_left, writing_right,
};

#[test]
fn discharge_eleventh_calls_the_module() {
    let state = two_between();
    assert!(collision_separates());
    assert_eq!(size(&swap_relations(&state)), size(&state));
    assert_eq!(size(&swap_names(&state)), size(&state));
    assert_eq!(size(&state), 3);
    let left = writing_left();
    let right = writing_right();
    assert_ne!(left, right);
    assert_eq!(canonical_writing(left), canonical_writing(right));
    assert_eq!(quotient_canonical(), canonical_writing(right));
    assert!(coarser(left, collide()));
    assert!(coarser(right, collide()));
    assert!(!coarser(collide(), right));
    assert_ne!(canonical_writing(right), collide());
    assert!(eleventh_witness_ok());
}
