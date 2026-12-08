fn value(n: u64) -> u64 {
    n * n + n + 41
}

fn is_prime(m: u64) -> bool {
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
fn scan_zero_through_one_hundred() {
    let composite_inputs = [40, 41, 44, 49, 56, 65, 76, 81, 82, 84, 87, 89, 91, 96];
    for n in 0..=100 {
        assert_eq!(is_prime(value(n)), !composite_inputs.contains(&n), "n = {}", n);
    }
}

#[test]
fn replay_counterexample() {
    let m = value(40);
    assert_eq!(m, 1681);
    assert_eq!(m, 41 * 41);
    assert!(1 < 41 && 41 < m);
    assert!(!is_prime(m));
}
