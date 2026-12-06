// Exact finite controls for the catalog review. All reported quantities fit u128.
fn orbit(initial: (u128, u128), coefficients: &[u128]) -> Vec<(u128, u128)> {
    let mut values = vec![initial];
    let (mut n, mut d) = initial;
    for &c in coefficients {
        (n, d) = (c * n * n, d * d);
        values.push((n, d));
    }
    values
}

#[test]
fn same_sharp_bound_opposite_orbits() {
    let falling = orbit((1, 3), &[4, 1, 1, 1, 1]);
    let rising = orbit((1, 3), &[4; 5]);
    assert_eq!(falling[..2], rising[..2]);
    assert_eq!(falling[1], (4, 9));
    for k in 1..5 {
        let (n, d) = falling[k + 1];
        let power = 1 << k;
        assert_eq!((n, d), (4u128.pow(power), 9u128.pow(power)));
        let (a, b) = rising[k + 1];
        assert_eq!((4 * a, b), (4u128.pow(2 * power), 3u128.pow(2 * power)));
    }
}

#[test]
fn amplification_uses_both_denominators() {
    let coefficients = [(1u128, 2u128), (3, 5), (2, 3)];
    let (p, f) = (2u128, 3u128);
    let (mut num, mut den) = (p, f);
    for (level, &(c, e)) in coefficients.iter().enumerate() {
        (num, den) = (c * num.pow(2), e * den.pow(2));
        let power = 1 << (level + 1);
        let (mut amp_num, mut amp_den) = (1u128, 1u128);
        for (j, &(a, b)) in coefficients[..=level].iter().enumerate() {
            let weight = 1 << (level - j);
            amp_num *= a.pow(weight);
            amp_den *= b.pow(weight);
        }
        assert_eq!((num, den), (p.pow(power) * amp_num, f.pow(power) * amp_den));
        if level == 0 {
            assert_eq!((amp_num, amp_den), (1, 2));
            assert_ne!(num * amp_den, p.pow(power) * amp_num);
        }
    }
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

#[test]
fn positive_noise_can_retain_contrast() {
    let (mut n, mut d) = (1, 1);
    for t in 0u128..128 {
        let square = (t + 2).pow(2);
        n *= square - 1;
        d *= square;
        let divisor = gcd(n, d);
        n /= divisor;
        d /= divisor;
        assert_eq!(2 * (t + 2) * n, (t + 3) * d);
        assert!(2 * n > d);
    }
    assert!(2 * 3u128.pow(3) < 4u128.pow(3)); // Persistent rate 1/4
}

#[derive(Debug, PartialEq)]
struct Rule {
    state: u32,
    read: bool,
    next: u32,
    write: bool,
    motion: u32,
}

fn bit(value: u32) -> Option<bool> {
    match value {
        0 => Some(false),
        1 => Some(true),
        _ => None,
    }
}

fn decode(tokens: &[u32]) -> Option<(u32, Vec<Rule>)> {
    let (&halt, body) = tokens.split_first()?;
    let mut rules = Vec::new();
    for chunk in body.chunks(5) {
        let &[state, read, next, write, motion] = chunk else { return None };
        if motion > 2 { return None; }
        rules.push(Rule { state, read: bit(read)?, next, write: bit(write)?, motion });
    }
    Some((halt, rules))
}

fn encode(halt: u32, rules: &[Rule]) -> Vec<u32> {
    let mut code = vec![halt];
    for rule in rules {
        code.extend([rule.state, u32::from(rule.read), rule.next,
                     u32::from(rule.write), rule.motion]);
    }
    code
}

#[test]
fn exactly_the_canonical_token_streams_parse() {
    assert_eq!(decode(&[]), None);
    for width in 0..=6 {
        for index in 0..4u32.pow(width) {
            let mut x = index;
            let mut tokens = vec![99];
            for _ in 0..width {
                tokens.push(x % 4);
                x /= 4;
            }
            let valid = width == 0 ||
                (width == 5 && tokens[2] <= 1 && tokens[4] <= 1 && tokens[5] <= 2);
            let parsed = decode(&tokens);
            assert_eq!(parsed.is_some(), valid);
            if let Some((halt, rules)) = parsed {
                assert_eq!(encode(halt, &rules), tokens);
            }
        }
    }
    let mut two = vec![u32::MAX, 2, 0, 3, 1, 2, 2, 0, 4, 1, 0];
    let (halt, rules) = decode(&two).unwrap();
    assert_eq!(encode(halt, &rules), two);
    two.push(0);
    assert_eq!(decode(&two), None);
}
