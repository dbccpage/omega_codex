use checks_g02::label_exchange::label_exchange_census;

#[test]
fn three_incidences_keep_sat_under_every_end_exchange() {
    let mut expected = [false; 16];
    expected[8..].fill(true);
    assert_eq!(label_exchange_census(), expected);
}
