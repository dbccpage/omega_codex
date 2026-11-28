// Definition 1.1 specialized to nonzero residues in F_7[X]/(X).
fn power(base: u32, mut exponent: u32) -> u32 {
    let mut result = 1;
    let mut factor = base % 7;
    while exponent > 0 {
        if exponent % 2 == 1 {
            result = result * factor % 7;
        }
        factor = factor * factor % 7;
        exponent /= 2;
    }
    result
}

fn log_ok(g: u32, h: u32, x: u32) -> bool {
    x < 6 && power(g, x) == h
}

fn outside_ok(g: u32, h: u32, e: u32) -> bool {
    (1..=6).contains(&e) && power(g, e) == 1 && power(h, e) != 1
}

#[test]
fn certificates_agree_with_independent_subgroup_enumeration() {
    for g in 1..7 {
        let mut member = [false; 7];
        let mut value = 1;
        while !member[value as usize] {
            member[value as usize] = true;
            value = value * g % 7;
        }
        for h in 1..7 {
            assert_eq!((0..6).any(|x| log_ok(g, h, x)), member[h as usize]);
            assert_eq!((1..=6).any(|e| outside_ok(g, h, e)), !member[h as usize]);
        }
    }
}

#[test]
fn swapping_the_verdict_or_leaving_the_range_fails() {
    assert!(log_ok(2, 4, 2) && !outside_ok(2, 4, 3));
    assert!(outside_ok(2, 3, 3) && !log_ok(2, 3, 2));
    assert!(!log_ok(2, 1, 6));
    assert!(!outside_ok(2, 3, 9));
}
