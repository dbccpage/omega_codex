fn cost(claims: &[i64], prices: &[i64], potential: &[i64]) -> i64 {
    claims
        .iter()
        .zip(prices)
        .enumerate()
        .map(|(edge, (claim, price))| {
            let next = (edge + 1) % potential.len();
            price * (claim - (potential[next] - potential[edge])).abs()
        })
        .sum()
}

fn minimum_fixture(claims: &[i64], prices: &[i64]) -> (Vec<i64>, i64) {
    let charge: i64 = claims.iter().sum();
    let (light, price) = prices
        .iter()
        .enumerate()
        .min_by_key(|&(_, price)| price)
        .unwrap();
    let mut walk = vec![0];
    for (edge, claim) in claims.iter().enumerate() {
        let remaining = if edge == light { charge } else { 0 };
        walk.push(walk[edge] + claim - remaining);
    }
    assert_eq!(walk.pop(), Some(0));
    (walk, price * charge.abs())
}

fn shift(claims: &[i64], gauge: &[i64]) -> Vec<i64> {
    claims
        .iter()
        .enumerate()
        .map(|(edge, claim)| claim - (gauge[(edge + 1) % gauge.len()] - gauge[edge]))
        .collect()
}

#[test]
fn weighted_minima_on_two_cycles_feed_the_rational_blocks() {
    let costs = [&[3, 1, 2][..], &[2, 2, 5, 3][..]];
    let gauge = [&[7, 1, -3][..], &[7, -5, 2, 9][..]];
    let mut checked = 0;
    let mut zero = 0;
    for mut code in 0..3_u32.pow(7) {
        let claims: [i64; 7] = std::array::from_fn(|_| {
            let value = i64::from(code % 3) - 1;
            code /= 3;
            value
        });
        let sectors = [&claims[..3], &claims[3..]];
        let blocks = std::array::from_fn::<_, 2, _>(|i| {
            let (witness, mass) = minimum_fixture(sectors[i], costs[i]);
            assert_eq!(witness[0], 0);
            assert_eq!(cost(sectors[i], costs[i], &witness), mass);
            assert!(cost(sectors[i], costs[i], gauge[i]) >= mass);
            let changed = shift(sectors[i], gauge[i]);
            assert_eq!(minimum_fixture(&changed, costs[i]).1, mass);
            mass
        });
        let total: i64 = blocks.iter().sum();
        if total == 0 {
            zero += 1;
        } else {
            let numerators = blocks.map(|mass| vec![1_i64; (mass * total) as usize]);
            let squares = |block: &[i64]| block.iter().map(|x| x * x).sum::<i64>();
            assert_eq!(
                numerators.iter().map(|block| squares(block)).sum::<i64>(),
                total * total,
            );
            for (mass, block) in blocks.into_iter().zip(numerators) {
                assert_eq!(squares(&block) * total, mass * total.pow(2));
            }
            checked += 1;
        }
    }
    assert_eq!((checked, zero), (2054, 133));
}

#[test]
fn a_second_shared_vertex_can_raise_the_minimum() {
    let prices = [2, 1];
    let first = [0, 0];
    let second = [1, 0];
    let separated = minimum_fixture(&first, &prices).1 + minimum_fixture(&second, &prices).1;
    let shared = |delta| cost(&first, &prices, &[0, delta]) + cost(&second, &prices, &[0, delta]);
    assert_eq!(separated, 1);
    assert_eq!(shared(0), 2);
    assert!((-10..=10).all(|delta| shared(delta) >= shared(0)));
}
