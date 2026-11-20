fn coefficients([a, b, c, d]: [i64; 4]) -> [i64; 4] {
    [a + b + c + d, a - b + c - d, a - c, b - d]
}

fn square(x: i64) -> i64 {
    x * x
}

#[test]
fn parseval_recovers_energy_and_identifies_collapse_under_half_turn() {
    let mut collapsed = 0;
    for a in -1..=1 {
        for b in -1..=1 {
            for c in -1..=1 {
                for d in -1..=1 {
                    let row = [a, b, c, d];
                    let [dc, alternating, re, im] = coefficients(row);
                    assert_eq!(
                        4 * row.map(square).iter().sum::<i64>(),
                        square(dc) + square(alternating) + 2 * (square(re) + square(im))
                    );
                    let [_, _, turn_re, turn_im] = coefficients([d, a, b, c]);
                    assert_eq!([turn_re, turn_im], [-im, re]);
                    assert_eq!(re == 0 && im == 0, row == [c, d, a, b]);
                    collapsed += usize::from(re == 0 && im == 0);
                }
            }
        }
    }
    assert_eq!(collapsed, 9);
}

fn two_edge_paired_minimum(stage: i64, charge: i64) -> i64 {
    let paired_claim = square(stage * charge);
    (0..=paired_claim)
        .map(|potential| (paired_claim - potential).abs() + potential.abs())
        .min()
        .unwrap()
}

fn polarized(x: i64, y: i64, charge: i64) -> i64 {
    two_edge_paired_minimum(x + y, charge) - two_edge_paired_minimum(x - y, charge)
}

fn odd_pairing(x: [i64; 4], y: [i64; 4], charge: i64) -> [i64; 2] {
    let [_, _, xr, xi] = coefficients(x);
    let [_, _, yr, yi] = coefficients(y);
    [
        polarized(xr, yr, charge) + polarized(xi, yi, charge),
        polarized(xr, yi, charge) - polarized(xi, yr, charge),
    ]
}

#[test]
fn reversing_a_return_conjugates_the_pairing_of_attained_minima() {
    let x = [1, 0, -1, 0];
    let y = [1, 1, 0, -1];
    let reverse = |[a, b, c, d]: [i64; 4]| [a, d, c, b];
    assert_eq!(odd_pairing(x, y, 2), [32, 64]);
    assert_eq!(odd_pairing(reverse(x), reverse(y), 2), [32, -64]);
    assert_eq!(odd_pairing(y, y, 2), odd_pairing(reverse(y), reverse(y), 2));
}
