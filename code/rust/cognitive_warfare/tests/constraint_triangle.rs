use inquiry_boundary::constraint_triangle::{check_triangle, TriangleCheck};

#[test]
fn matching_local_projections_and_satisfiable_pairs_can_have_no_global_assignment() {
    assert_eq!(
        check_triangle([false, false, true]),
        TriangleCheck {
            pairs_satisfiable: [true; 3],
            singleton_projections_full: [[true; 2]; 3],
            global_satisfiable: false,
        },
    );
}

#[test]
fn enumerated_assignments_agree_with_the_parity_criterion() {
    for mask in 0_u8..8 {
        let flags = std::array::from_fn(|edge| mask & (1 << edge) != 0);
        let check = check_triangle(flags);
        assert_eq!(check.pairs_satisfiable, [true; 3]);
        assert_eq!(check.singleton_projections_full, [[true; 2]; 3]);
        assert_eq!(check.global_satisfiable, mask.count_ones() % 2 == 0);
    }
}
