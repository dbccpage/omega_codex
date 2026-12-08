fn f(n: u32) -> u32 {
    n * n + n + 41
}

fn is_prime(m: u32) -> bool {
    if m < 2 {
        return false;
    }
    let mut d = 2;
    while d <= m / d {
        if m % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

#[test]
fn smallest_input_and_counterexample() {
    assert_eq!(f(0), 41);
    assert!(is_prime(f(0)));

    assert_eq!(f(40), 1681);
    assert_eq!(f(40), 41 * 41);
    assert!(!is_prime(f(40)));
}

#[test]
fn classify_every_input_through_100() {
    let composite_inputs = [40, 41, 44, 49, 56, 65, 76, 81, 82, 84, 87, 89, 91, 96];
    for n in 0..=100 {
        let expected_prime = !composite_inputs.contains(&n);
        assert_eq!(is_prime(f(n)), expected_prime, "n = {}", n);
    }
}
