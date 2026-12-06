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
