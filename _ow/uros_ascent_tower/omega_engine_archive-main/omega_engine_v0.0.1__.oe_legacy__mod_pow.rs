
pub fn pow_mod(mut base: u64, mut exp: u64, modulus: u64) -> u64 {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pow_mod() {
        assert_eq!(pow_mod(2, 10, 1000), 24); // 1024 mod 1000
    }

    #[test]
    fn test_pow_mod_fermat() {
        assert_eq!(pow_mod(2, 12, 13), 1); // 2^12 mod 13 = 1
        assert_eq!(pow_mod(3, 6, 7), 1); // 3^6  mod 7  = 1
    }

    #[test]
    fn test_pow_mod_identity() {
        assert_eq!(pow_mod(12345, 0, 97), 1);
    }

    #[test]
    fn test_pow_mod_one() {
        assert_eq!(pow_mod(50, 1, 97), 50);
    }
}
