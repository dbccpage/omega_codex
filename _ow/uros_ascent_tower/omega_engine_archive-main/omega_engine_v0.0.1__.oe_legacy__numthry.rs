
pub fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 {
        return true;
    }
    if n % 2 == 0 {
        return false;
    }
    let mut i = 3u64;
    while i * i <= n {
        if n % i == 0 {
            return false;
        }
        i += 2;
    }
    true
}

pub fn sieve(n: usize) -> Vec<usize> {
    let mut is_p = vec![true; n + 1];
    is_p[0] = false;
    if n > 0 {
        is_p[1] = false;
    }
    for i in 2..=((n as f64).sqrt() as usize) {
        if is_p[i] {
            let mut j = i * i;
            while j <= n {
                is_p[j] = false;
                j += i;
            }
        }
    }
    (2..=n).filter(|&i| is_p[i]).collect()
}

pub fn extended_gcd(a: i64, b: i64) -> (i64, i64, i64) {
    if b == 0 {
        (a, 1, 0)
    } else {
        let (g, x, y) = extended_gcd(b, a % b);
        (g, y, x - (a / b) * y)
    }
}

pub fn mod_inverse(a: i64, m: i64) -> Option<i64> {
    let (g, x, _) = extended_gcd(a, m);
    if g != 1 {
        None
    } else {
        Some(((x % m) + m) % m)
    }
}

pub fn mod_pow(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
    let mut result = 1u64;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            result = result * base % modulus;
        }
        exp >>= 1;
        base = base * base % modulus;
    }
    result
}

pub fn crt(residues: &[i64], moduli: &[i64]) -> Option<i64> {
    let m: i64 = moduli.iter().product();
    let mut x = 0i64;
    for (&a, &mi) in residues.iter().zip(moduli) {
        let bi = m / mi;
        let inv = mod_inverse(bi % mi, mi)?;
        x += a * bi * inv;
    }
    Some(((x % m) + m) % m)
}

pub fn euler_totient(n: u64) -> u64 {
    let mut result = n;
    let mut p = 2u64;
    let mut m = n;
    while p * p <= m {
        if m % p == 0 {
            while m % p == 0 {
                m /= p;
            }
            result -= result / p;
        }
        p += 1;
    }
    if m > 1 {
        result -= result / m;
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sieve() {
        let primes = sieve(30);
        assert_eq!(primes, vec![2, 3, 5, 7, 11, 13, 17, 19, 23, 29]);
    }

    #[test]
    fn test_mod_pow() {
        assert_eq!(mod_pow(2, 10, 1000), 24); // 1024 mod 1000
    }

    #[test]
    fn test_crt() {
        let x = crt(&[2, 3, 2], &[3, 5, 7]).unwrap();
        assert_eq!(x % 3, 2);
        assert_eq!(x % 5, 3);
        assert_eq!(x % 7, 2);
    }
}
