use checks_g02::one_way_reading::one_way_cell_census;

#[test]
fn one_way_reading_census_on_the_named_fixtures() {
    let (imp, cms) = one_way_cell_census();
    assert_eq!(imp, [true, true, true]);
    assert_eq!(cms, [true; 16]);
}
