use checks_g10::h3_discharge_eighth as d;

#[test]
fn eighth_file_home_on_one_state() {
    let g = d::two_term_counted();
    assert_eq!(g.n, 2);
    assert!(d::shape_on_two_term());
    assert_eq!(d::counted_cost(g), d::counted_cost(d::counted_r_part(g)) + g.s_count);
    assert!(d::step_moves_size_by_one());
    assert!(d::rename_keeps_size());
    assert!(d::compare_split());
    assert_eq!(d::given().terms.len(), 2);
    assert_eq!(d::size(&d::add_r(&d::given(), (1, 0))), d::size(&d::given()) + 1);
}
