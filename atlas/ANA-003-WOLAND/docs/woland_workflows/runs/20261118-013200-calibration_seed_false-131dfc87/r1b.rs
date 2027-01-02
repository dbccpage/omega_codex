fn f(n: u32) -> u32 {
    n * n + n + 41
}

fn is_prime(k: u32) -> bool {
    if k < 2 {
        return false;
    }
    let mut d = 2;
    while d <= k / d {
        if k % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

#[test]
fn first_composite() {
    assert_eq!(f(0), 41);
    for n in 0..40 {
        assert!(is_prime(f(n)), "n={}", n);
    }
    assert_eq!(f(40), 1681);
    assert_eq!(f(40), 41 * 41);
    assert!(!is_prime(f(40)));
}

#[test]
fn full_requested_interval() {
    let composite_inputs = [40, 41, 44, 49, 56, 65, 76, 81, 82, 84, 87, 89, 91, 96];
    for n in 0..=100 {
        assert_eq!(is_prime(f(n)), !composite_inputs.contains(&n), "n={}", n);
    }
}
