fn edge_cost(claims: &[i64], prices: &[i64], potentials: &[i64]) -> i64 {
    claims
        .iter()
        .zip(prices)
        .zip(potentials.windows(2))
        .map(|((&claim, &price), edge)| price * (claim - (edge[1] - edge[0])).abs())
        .sum()
}

fn arc_boundary_cost(claims: &[i64], prices: &[i64], difference: i64) -> i64 {
    prices.iter().min().unwrap() * (claims.iter().sum::<i64>() - difference).abs()
}

fn direct_arc_cost(claims: &[i64], prices: &[i64], start: i64, finish: i64) -> i64 {
    match claims.len() {
        1 => edge_cost(claims, prices, &[start, finish]),
        2 => (-4..=4)
            .map(|mid| edge_cost(claims, prices, &[start, mid, finish]))
            .min()
            .unwrap(),
        _ => unreachable!("fixture arcs have one or two edges"),
    }
}

fn endpoint_certificate(claims: &[i64], prices: &[i64], start: i64, finish: i64) -> Vec<i64> {
    let lightest = (0..prices.len()).min_by_key(|&edge| prices[edge]).unwrap();
    let defect = claims.iter().sum::<i64>() - (finish - start);
    let mut p = vec![start];
    for (edge, claim) in claims.iter().enumerate() {
        let correction = if edge == lightest { defect } else { 0 };
        p.push(p[edge] + claim - correction);
    }
    p
}

#[derive(Clone, Copy, Debug)]
struct Cycle<'a> {
    claims: &'a [i64],
    prices: &'a [i64],
    split: usize,
}

impl Cycle<'_> {
    fn parts(&self) -> [(&[i64], &[i64]); 2] {
        let (left_claims, right_claims) = self.claims.split_at(self.split);
        let (left_prices, right_prices) = self.prices.split_at(self.split);
        [(left_claims, left_prices), (right_claims, right_prices)]
    }

    fn interval(&self) -> Option<(i64, i64)> {
        let [(left_claims, left_prices), (right_claims, right_prices)] = self.parts();
        let a: i64 = left_claims.iter().sum();
        let b = -right_claims.iter().sum::<i64>();
        let left = *left_prices.iter().min().unwrap();
        let right = *right_prices.iter().min().unwrap();
        match left.cmp(&right) {
            std::cmp::Ordering::Less => Some((b, b)),
            std::cmp::Ordering::Greater => Some((a, a)),
            std::cmp::Ordering::Equal if left == 0 => None,
            std::cmp::Ordering::Equal => Some((a.min(b), a.max(b))),
        }
    }

    fn minimum(&self) -> i64 {
        self.prices.iter().min().unwrap() * self.claims.iter().sum::<i64>().abs()
    }

    fn direct_boundary(&self, z: i64) -> i64 {
        let [(left_claims, left_prices), (right_claims, right_prices)] = self.parts();
        let left = direct_arc_cost(left_claims, left_prices, 0, z);
        let right = direct_arc_cost(right_claims, right_prices, z, 0);
        assert_eq!(left, arc_boundary_cost(left_claims, left_prices, z));
        assert_eq!(right, arc_boundary_cost(right_claims, right_prices, -z));
        left + right
    }

    fn check_certificate(&self, z: i64) {
        let [(left_claims, left_prices), (right_claims, right_prices)] = self.parts();
        let left = endpoint_certificate(left_claims, left_prices, 0, z);
        let right = endpoint_certificate(right_claims, right_prices, z, 0);
        assert_eq!((left[0], *left.last().unwrap()), (0, z));
        assert_eq!((right[0], *right.last().unwrap()), (z, 0));
        assert_eq!(
            edge_cost(left_claims, left_prices, &left)
                + edge_cost(right_claims, right_prices, &right),
            self.minimum()
        );
    }
}

fn intersect(first: Option<(i64, i64)>, second: Option<(i64, i64)>) -> Option<i64> {
    match (first, second) {
        (None, None) => Some(0),
        (None, Some((low, high))) | (Some((low, high)), None) => (low <= high).then_some(low),
        (Some((low, high)), Some((other_low, other_high))) => {
            let lower = low.max(other_low);
            (lower <= high.min(other_high)).then_some(lower)
        }
    }
}

#[test]
fn arbitrary_arc_formula_and_intersection_on_declared_triangle_square_census() {
    let prices = [
        ([1, 1, 2], [1, 2, 1, 3]),
        ([0, 1, 0], [0, 3, 2, 0]),
        ([1, 3, 2], [4, 4, 1, 2]),
        ([0, 1, 2], [1, 0, 3, 3]),
    ];
    let mut cooperative = 0;
    let mut obstructed = 0;
    for mut index in 0..3_u32.pow(7) {
        let claims: [i64; 7] = std::array::from_fn(|_| {
            let claim = i64::from(index % 3) - 1;
            index /= 3;
            claim
        });
        for (price_first, price_second) in prices {
            let first = Cycle {
                claims: &claims[..3],
                prices: &price_first,
                split: 1,
            };
            let second = Cycle {
                claims: &claims[3..],
                prices: &price_second,
                split: 2,
            };
            let intervals = [first.interval(), second.interval()];
            let mut direct_joint = false;
            for z in -3..=3 {
                let mut attainable = [false; 2];
                for (i, cycle) in [first, second].into_iter().enumerate() {
                    let cost = cycle.direct_boundary(z);
                    assert!(cost >= cycle.minimum());
                    let in_interval = intervals[i].is_none_or(|(lo, hi)| lo <= z && z <= hi);
                    attainable[i] = cost == cycle.minimum();
                    assert_eq!(in_interval, attainable[i], "{cycle:?}, {z}");
                }
                direct_joint |= attainable.into_iter().all(|yes| yes);
            }
            let witness = intersect(intervals[0], intervals[1]);
            assert_eq!(direct_joint, witness.is_some());
            if let Some(z) = witness {
                cooperative += 1;
                first.check_certificate(z);
                second.check_certificate(z);
            } else {
                obstructed += 1;
            }
        }
    }
    assert_eq!(cooperative + obstructed, 8_748);
    assert!(cooperative > 0 && obstructed > 0);
    println!(
        "8,748 triangle/square cases; {cooperative} attain both minima and {obstructed} do not"
    );
}

#[test]
fn ties_need_interval_overlap_instead_of_coinciding_chosen_minimizers() {
    let tied = Cycle {
        claims: &[1, 0],
        prices: &[1, 1],
        split: 1,
    };
    let zero = Cycle {
        claims: &[0, 0],
        prices: &[1, 1],
        split: 1,
    };
    assert_eq!(tied.interval(), Some((0, 1)));
    assert_eq!(zero.interval(), Some((0, 0)));
    assert_eq!(intersect(tied.interval(), zero.interval()), Some(0));
    tied.check_certificate(0);
    zero.check_certificate(0);

    let disjoint = Cycle {
        claims: &[3, -2],
        prices: &[1, 1],
        split: 1,
    };
    let free = Cycle {
        claims: &[3, -2],
        prices: &[0, 0],
        split: 1,
    };
    assert_eq!(intersect(tied.interval(), disjoint.interval()), None);
    assert_eq!(intersect(tied.interval(), free.interval()), Some(0));
    let separate = tied.minimum() + disjoint.minimum();
    let reoptimized = (-3..=4)
        .map(|z| tied.direct_boundary(z) + disjoint.direct_boundary(z))
        .min()
        .unwrap();
    assert_eq!((separate, reoptimized), (2, 4));
    // An independent unit-mass sector changes relative mass from 1/3 to 1/5.
    assert_ne!(separate + 1, reoptimized + 1);
}

#[test]
fn quotient_relabel_and_gauge_preserve_ordered_circulation_and_minimum() {
    let chart = [0, 1, 2, 0];
    let quotient = [0, 1, 1];
    let relabel = [1, 0];
    let potential = [4, -3];
    let claims = [3, -1, -4];
    let prices = [3, 2, 5];
    let shift = |vertices: [usize; 4], u: [i64; 2]| {
        std::array::from_fn::<_, 3, _>(|e| claims[e] - (u[vertices[e + 1]] - u[vertices[e]]))
    };
    let mapped = chart.map(|v| quotient[v]);
    let new_vertices = mapped.map(|v| relabel[v]);
    let relabeled_potential = relabel.map(|old| potential[old]);
    let repaired = shift(mapped, potential);
    assert_eq!(repaired, shift(new_vertices, relabeled_potential));
    assert_eq!(repaired.iter().sum::<i64>(), claims.iter().sum::<i64>());
    assert_eq!(
        Cycle {
            claims: &repaired,
            prices: &prices,
            split: 1
        }
        .minimum(),
        Cycle {
            claims: &claims,
            prices: &prices,
            split: 1
        }
        .minimum()
    );
}

#[test]
fn weighted_cycle_counts_realize_and_aggregate_exact_rational_profiles() {
    let mut cases = 0;
    for first in 0_i64..=3 {
        for second in 0_i64..=3 {
            for third in 0_i64..=3 {
                let counts = [first, second, third];
                let sum: i64 = counts.iter().sum();
                if sum == 0 {
                    continue;
                }
                let minima = counts.map(|count| {
                    (0..=count)
                        .map(|leaf| edge_cost(&[count, 0], &[1, 1], &[0, leaf, 0]))
                        .min()
                        .unwrap()
                });
                assert_eq!(minima, counts);
                for denominator in 1..=4 {
                    cases += 1;
                    let shared_total = (sum, denominator);
                    for (numerator, minimum) in counts.into_iter().zip(minima) {
                        // (count / denominator) / (sum / denominator)
                        let normalized = (numerator * shared_total.1, denominator * shared_total.0);
                        // The block has minimum*sum copies of amplitude 1/sum.
                        let squared = (minimum * sum, sum * sum);
                        assert_eq!(normalized.0 * squared.1, squared.0 * normalized.1);
                    }
                    let groups = [first + second, third];
                    assert_eq!(groups.into_iter().sum::<i64>(), sum);
                    let normalized_atoms = counts.map(|count| count * denominator);
                    assert_eq!(
                        [
                            normalized_atoms[0] + normalized_atoms[1],
                            normalized_atoms[2]
                        ],
                        groups.map(|count| count * denominator)
                    );
                }
            }
        }
    }
    assert_eq!(cases, 252);
}
