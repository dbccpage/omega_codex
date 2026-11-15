fn two_edge_minimum(charge: i64, prices: [i64; 2]) -> i64 {
    let bound = charge.abs();
    (-bound..=bound)
        .map(|potential| prices[0] * (charge - potential).abs() + prices[1] * potential.abs())
        .min()
        .unwrap()
}

#[test]
fn one_total_does_not_determine_the_sum_of_squares() {
    let concentrated = [2, 0].map(|charge| two_edge_minimum(charge, [1, 1]));
    let split = [1, 1].map(|charge| two_edge_minimum(charge, [1, 1]));
    assert_eq!(concentrated.iter().sum::<i64>(), 2);
    assert_eq!(split.iter().sum::<i64>(), 2);
    assert_eq!(
        concentrated.iter().map(|value| value * value).sum::<i64>(),
        4
    );
    assert_eq!(split.iter().map(|value| value * value).sum::<i64>(), 2);
}

#[test]
fn independently_minimized_sectors_polarize_to_the_scaled_charge_dot_product() {
    let first_price = [4, 2];
    let second_price = [3, 5];
    let capacity = |[a, b]: [i64; 2]| {
        let first = two_edge_minimum(3 * a, first_price);
        let second = two_edge_minimum(-2 * b, second_price);
        first * first + second * second
    };
    for a in -3..=3 {
        for b in -3..=3 {
            let u = [a, b];
            let v = [b, 1 - a];
            let plus = std::array::from_fn(|i| u[i] + v[i]);
            let minus = std::array::from_fn(|i| u[i] - v[i]);
            let dot = (6 * u[0]) * (6 * v[0]) + (-6 * u[1]) * (-6 * v[1]);
            assert_eq!(
                capacity(plus) + capacity(minus),
                2 * (capacity(u) + capacity(v))
            );
            assert_eq!(capacity(plus) - capacity(minus), 4 * dot);
        }
    }
}
