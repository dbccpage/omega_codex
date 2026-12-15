
pub fn pow_u(base: f64, exp: u32) -> f64 {
    if exp == 0 {
        return 1.0;
    }
    let mut result = 1.0;
    let mut b = base;
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            result *= b;
        }
        b *= b;
        e >>= 1;
    }
    result
}

pub fn pow_i(base: f64, exp: i32) -> f64 {
    if exp >= 0 {
        pow_u(base, exp as u32)
    } else {
        1.0 / pow_u(base, (-exp) as u32)
    }
}

pub fn pow_f(base: f64, exp: f64) -> f64 {
    base.powf(exp)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pow_u_basic() {
        assert!((pow_u(2.0, 10) - 1024.0).abs() < 1e-10);
        assert!((pow_u(3.0, 0) - 1.0).abs() < 1e-10);
        assert!((pow_u(2.0, 1) - 2.0).abs() < 1e-10);
    }

    #[test]
    fn test_pow_i_negative() {
        assert!((pow_i(2.0, -3) - 0.125).abs() < 1e-10);
        assert!((pow_i(5.0, 0) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_pow_mod_from_l001_2() {
        use crate::ascent::lambdas::l001_2::mod_pow::pow_mod;
        assert_eq!(pow_mod(2, 10, 1000), 24); // 1024 mod 1000
    }

    #[test]
    fn test_iterate_connection() {
        let by_iterate = (0..5).fold(1.0f64, |acc, _| acc * 2.0);
        assert!((pow_u(2.0, 5) - by_iterate).abs() < 1e-10);
    }
}
