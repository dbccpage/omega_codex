fn chi4(n: u32) -> i64 {
    if n % 2 == 0 {
        0
    } else if n % 4 == 1 {
        1
    } else {
        -1
    }
}

fn smallest_factor(n: u32, mut d: u32, mut fuel: u32) -> u32 {
    loop {
        if fuel == 0 || d > n / d {
            return n;
        }
        if n % d == 0 {
            return d;
        }
        d += 1;
        fuel -= 1;
    }
}

fn pure_power(p: u32, mut n: u32, mut fuel: u32) -> bool {
    loop {
        if fuel == 0 {
            return false;
        }
        if n == 1 {
            return true;
        }
        if p <= 1 || n % p != 0 {
            return false;
        }
        n /= p;
        fuel -= 1;
    }
}

fn is_prime_power(n: u32) -> bool {
    if n <= 1 {
        false
    } else {
        let p = smallest_factor(n, 2, n);
        pure_power(p, n, n)
    }
}

fn is_prime(n: u32) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2u32;
    let mut fuel = n;
    loop {
        if fuel == 0 {
            return true;
        }
        if d > n / d {
            return true;
        }
        if n % d == 0 {
            return false;
        }
        d += 1;
        fuel -= 1;
    }
}

pub fn chi4_prime_sum_to(x: u32) -> i64 {
    let mut total = 0i64;
    for n in 1..=x {
        if is_prime(n) {
            total += chi4(n);
        }
    }
    total
}

pub fn chi4_on_prime_powers(x: u32) -> i64 {
    let mut total = 0i64;
    for n in 1..=x {
        if is_prime_power(n) {
            total += chi4(n);
        }
    }
    total
}

pub fn odd_prime_power_count(x: u32) -> u32 {
    let mut total = 0u32;
    for n in 1..=x {
        if is_prime_power(n) && n % 2 == 1 {
            total += 1;
        }
    }
    total
}

/// Coefficient of `log p` in `S(x) = Σ χ₄(n) Λ(n)` for `n ≤ x`.
/// `Λ(p^k) = log p`, so this is `Σ_{k≥1, p^k≤x} χ₄(p^k)`.
pub fn chi4_coeff_of(x: u32, p: u32) -> i64 {
    if p <= 1 || x < p || !is_prime(p) {
        return 0;
    }
    let mut total = 0i64;
    let mut power = p;
    loop {
        if is_prime_power(power) {
            total += chi4(power);
        }
        if power > x / p {
            break;
        }
        power *= p;
    }
    total
}

/// Sum of the log-coefficients. Equals the sign sum over prime powers.
pub fn chi4_coeff_sum(x: u32) -> i64 {
    let mut total = 0i64;
    for p in 2..=x {
        if is_prime(p) {
            total += chi4_coeff_of(x, p);
        }
    }
    total
}

pub fn coeff_snapshot(x: u32) -> String {
    format!(
        "x={} signed={} count={} c3={} c5={} c7={} c11={} c13={} coeffSum={} primeSum={} gap={}",
        x,
        chi4_on_prime_powers(x),
        odd_prime_power_count(x),
        chi4_coeff_of(x, 3),
        chi4_coeff_of(x, 5),
        chi4_coeff_of(x, 7),
        chi4_coeff_of(x, 11),
        chi4_coeff_of(x, 13),
        chi4_coeff_sum(x),
        chi4_prime_sum_to(x),
        chi4_on_prime_powers(x) - chi4_prime_sum_to(x)
    )
}

pub fn lambda_report() -> String {
    format!(
        "signed={} count={} primeTo20={} powerTo20={}",
        chi4_on_prime_powers(30),
        odd_prime_power_count(30),
        chi4_prime_sum_to(20),
        chi4_on_prime_powers(20)
    )
}

#[cfg(not(test))]
fn main() {
    println!("{}", lambda_report());
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expect_snapshot(
        x: u32,
        signed: i64,
        count: u32,
        c3: i64,
        c5: i64,
        c7: i64,
        c11: i64,
        c13: i64,
        prime_sum: i64,
        gap: i64,
    ) {
        assert_eq!(chi4_on_prime_powers(x), signed);
        assert_eq!(odd_prime_power_count(x), count);
        assert_eq!(chi4_coeff_of(x, 3), c3);
        assert_eq!(chi4_coeff_of(x, 5), c5);
        assert_eq!(chi4_coeff_of(x, 7), c7);
        assert_eq!(chi4_coeff_of(x, 11), c11);
        assert_eq!(chi4_coeff_of(x, 13), c13);
        assert_eq!(chi4_coeff_sum(x), chi4_on_prime_powers(x));
        assert_eq!(chi4_prime_sum_to(x), prime_sum);
        assert_eq!(chi4_on_prime_powers(x) - chi4_prime_sum_to(x), gap);
        assert!(u64::from(count) * u64::from(count) > u64::from(x));
        let line = coeff_snapshot(x);
        assert!(line.contains(&format!("signed={signed}")));
        assert!(line.contains(&format!("c3={c3}")));
        assert!(line.contains(&format!("gap={gap}")));
    }

    #[test]
    fn coeff_vector_at_two_hundred() {
        expect_snapshot(200, 3, 53, 0, 3, 0, 0, 2, -3, 6);
        assert_ne!(chi4_coeff_of(30, 3), chi4_coeff_of(100, 3));
    }

    #[test]
    fn coeff_vector_at_four_hundred() {
        expect_snapshot(400, 3, 89, -1, 3, -1, 0, 2, -3, 6);
        assert_ne!(chi4_coeff_of(200, 3), chi4_coeff_of(400, 3));
    }

    #[test]
    fn coeff_vector_at_eight_hundred() {
        expect_snapshot(800, 5, 153, 0, 4, -1, 0, 2, -4, 9);
        assert_ne!(chi4_coeff_of(400, 5), chi4_coeff_of(800, 5));
    }

    #[test]
    fn coeff_vector_at_sixteen_hundred() {
        expect_snapshot(1600, -1, 269, 0, 4, -1, -1, 2, -12, 11);
        assert_ne!(chi4_coeff_of(800, 11), chi4_coeff_of(1600, 11));
    }

    #[test]
    fn coeff_vector_at_thirty_two_hundred() {
        expect_snapshot(3200, 10, 478, -1, 5, 0, -1, 3, -7, 17);
        assert_ne!(chi4_coeff_of(1600, 3), chi4_coeff_of(3200, 3));
        assert_ne!(chi4_coeff_of(1600, 13), chi4_coeff_of(3200, 13));
        assert_ne!(chi4_on_prime_powers(1600), chi4_on_prime_powers(3200));
    }

    #[test]
    fn balance_at_one_hundred() {
        let count = odd_prime_power_count(100);
        let signed = chi4_on_prime_powers(100);
        assert_eq!(signed, 1);
        assert_eq!(count, 29);
        assert!(signed.unsigned_abs() < u64::from(count));
        assert!(u64::from(count) * u64::from(count) > 100);
    }

    #[test]
    fn triangle_holds_and_majorant_exceeds_square_root() {
        let count = odd_prime_power_count(30);
        let signed = chi4_on_prime_powers(30);
        assert!(signed.unsigned_abs() <= u64::from(count));
        assert!(u64::from(count) * u64::from(count) > 30);
    }

    #[test]
    fn prime_and_prime_power_sums_through_twenty() {
        assert_eq!(chi4_prime_sum_to(20), -1);
        assert_eq!(chi4_on_prime_powers(20), 0);
    }

    #[test]
    fn prefixes_match_the_signed_odd_prime_powers() {
        let positive = [5, 9, 13, 17, 25, 29];
        let negative = [3, 7, 11, 19, 23, 27];
        let mut expected_sum = 0;
        let mut expected_count = 0;
        for x in 0..=30 {
            if positive.contains(&x) {
                expected_sum += 1;
                expected_count += 1;
            } else if negative.contains(&x) {
                expected_sum -= 1;
                expected_count += 1;
            }
            assert_eq!(chi4_on_prime_powers(x), expected_sum, "signed at {x}");
            assert_eq!(odd_prime_power_count(x), expected_count, "count at {x}");
        }
    }

    #[test]
    fn distinguishes_primes_powers_and_mixed_factors() {
        for (n, prime, prime_power) in [
            (0, false, false),
            (1, false, false),
            (2, true, true),
            (8, false, true),
            (15, false, false),
            (65_521 * 65_521, false, true),
            (4_294_967_291, true, true),
            (u32::MAX, false, false),
        ] {
            assert_eq!(is_prime(n), prime, "prime at {n}");
            assert_eq!(is_prime_power(n), prime_power, "prime power at {n}");
        }
    }

    #[test]
    fn report_matches_the_lean_checkpoints() {
        assert_eq!(lambda_report(), "signed=0 count=12 primeTo20=-1 powerTo20=0");
    }
}
