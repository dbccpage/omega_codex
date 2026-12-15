
pub fn zeta_real(s: f64, terms: u64) -> f64 {
    assert!(s > 1.0, "ζ(s) only converges for Re(s) > 1");
    (1..=terms).map(|n| (n as f64).powf(-s)).sum()
}

pub fn prime_pi(x: usize) -> usize {
    if x < 2 {
        return 0;
    }
    let mut is_p = vec![true; x + 1];
    is_p[0] = false;
    is_p[1] = false;
    let mut i = 2;
    while i * i <= x {
        if is_p[i] {
            let mut j = i * i;
            while j <= x {
                is_p[j] = false;
                j += i;
            }
        }
        i += 1;
    }
    is_p.iter().filter(|&&p| p).count()
}

pub fn pnt_approximation(x: f64) -> f64 {
    x / x.ln()
}

pub fn li(x: f64) -> f64 {
    use crate::ascent::lambdas::l002::integral::gauss_legendre5;
    gauss_legendre5(|t| if t > 1.0 { 1.0 / t.ln() } else { 0.0 }, 2.0, x)
}

pub fn dirichlet_l_real(s: f64, chi: impl Fn(u64) -> i64, terms: u64) -> f64 {
    (1..=terms)
        .map(|n| chi(n) as f64 / (n as f64).powf(s))
        .sum()
}

pub fn mobius(n: u64) -> i64 {
    if n == 1 {
        return 1;
    }
    let mut m = n;
    let mut p = 2u64;
    let mut factors = 0u64;
    while p * p <= m {
        if m % p == 0 {
            factors += 1;
            m /= p;
            if m % p == 0 {
                return 0;
            } // squared factor
        }
        p += 1;
    }
    if m > 1 {
        factors += 1;
    }
    if factors % 2 == 0 {
        1
    } else {
        -1
    }
}

pub fn mertens(n: u64) -> i64 {
    (1..=n).map(mobius).sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_zeta_2() {
        let z = zeta_real(2.0, 100_000);
        assert!((z - std::f64::consts::PI * std::f64::consts::PI / 6.0).abs() < 0.001);
    }

    #[test]
    fn test_prime_pi_100() {
        assert_eq!(prime_pi(100), 25); // 25 primes ≤ 100
    }

    #[test]
    fn test_mobius() {
        assert_eq!(mobius(1), 1);
        assert_eq!(mobius(2), -1); // prime
        assert_eq!(mobius(4), 0); // 2² — squared factor
        assert_eq!(mobius(6), 1); // 2·3
        assert_eq!(mobius(30), -1); // 2·3·5
    }
}
