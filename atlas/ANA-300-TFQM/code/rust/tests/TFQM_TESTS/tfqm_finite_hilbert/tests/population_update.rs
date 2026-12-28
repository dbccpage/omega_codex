//! Sign-sensitive dynamics in the Stage 08 repair-to-Hilbert example.
use num_rational::Ratio;

#[test]
fn equal_populations_can_have_different_populations_after_rotation() {
    let a = Ratio::new(3, 5);
    let b = Ratio::new(4, 5);
    let population = |[x, y]: [Ratio<i32>; 2]| [x * x, y * y];
    let update = |[x, y]: [Ratio<i32>; 2]| [a * x + b * y, -b * x + a * y];
    let positive = [a, b];
    let negative = [a, -b];

    assert_eq!(
        population(positive),
        [Ratio::new(9, 25), Ratio::new(16, 25)]
    );
    assert_eq!(population(negative), population(positive));
    assert_eq!(
        update(positive),
        [Ratio::from_integer(1), Ratio::from_integer(0)]
    );
    assert_eq!(update(negative), [Ratio::new(-7, 25), Ratio::new(-24, 25)]);
    let first = population(update(positive));
    let second = population(update(negative));
    assert_eq!(first[0], Ratio::from_integer(1));
    assert_eq!(second, [Ratio::new(49, 625), Ratio::new(576, 625)]);
    assert_ne!(first, second);
}
