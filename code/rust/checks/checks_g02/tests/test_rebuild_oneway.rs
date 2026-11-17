use checks_g02::rebuild_oneway::least_edge_oneway_on_fin2;

#[test]
fn least_edge_on_fin2_is_oneway_exactly_off_the_diagonal() {
    assert_eq!(least_edge_oneway_on_fin2(), [false, true, true, false]);
}
