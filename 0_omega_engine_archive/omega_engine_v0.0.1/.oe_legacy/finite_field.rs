
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Gf256(pub u8);

impl Gf256 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    const IRREDUCIBLE: u16 = 0x11B;

    pub fn add(self, other: Self) -> Self {
        Self(self.0 ^ other.0)
    }

    pub fn sub(self, other: Self) -> Self {
        self.add(other)
    }

    pub fn mul(self, other: Self) -> Self {
        let mut a = self.0 as u16;
        let mut b = other.0 as u16;
        let mut result = 0u16;

        while b != 0 {
            if b & 1 != 0 {
                result ^= a;
            }
            a <<= 1;
            if a & 0x100 != 0 {
                a ^= Self::IRREDUCIBLE;
            }
            b >>= 1;
        }
        Self(result as u8)
    }

    pub fn inv(self) -> Self {
        if self.0 == 0 {
            return Self::ZERO;
        }
        self.pow(254)
    }

    pub fn pow(self, mut exp: u32) -> Self {
        let mut result = Self::ONE;
        let mut base = self;
        while exp > 0 {
            if exp & 1 == 1 {
                result = result.mul(base);
            }
            base = base.mul(base);
            exp >>= 1;
        }
        result
    }

    pub fn is_generator(self) -> bool {
        if self.0 == 0 {
            return false;
        }
        let divisors = [255 / 3, 255 / 5, 255 / 17]; // 85, 51, 15
        divisors.iter().all(|&d| self.pow(d) != Self::ONE)
    }
}

pub fn frobenius(x: Gf256) -> Gf256 {
    x.mul(x)
}

pub fn frobenius_orbit(x: Gf256) -> Vec<Gf256> {
    if x.0 == 0 {
        return vec![Gf256::ZERO];
    }
    let mut orbit = vec![x];
    let mut y = frobenius(x);
    while y != x {
        orbit.push(y);
        y = frobenius(y);
    }
    orbit
}

pub fn frobenius_order(x: Gf256) -> usize {
    frobenius_orbit(x).len()
}

pub fn sbox_inversion(x: Gf256) -> Gf256 {
    x.inv()
}

pub fn sbox_algebraic_degree() -> usize {
    let exp: u8 = 254;
    exp.count_ones() as usize
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gf256_add_is_xor() {
        let a = Gf256(0x57);
        let b = Gf256(0x83);
        assert_eq!(a.add(b), Gf256(0x57 ^ 0x83));
    }

    #[test]
    fn test_gf256_add_self_is_zero() {
        let a = Gf256(0xAB);
        assert_eq!(a.add(a), Gf256::ZERO);
    }

    #[test]
    fn test_gf256_mul_identity() {
        let a = Gf256(0x57);
        assert_eq!(a.mul(Gf256::ONE), a);
        assert_eq!(Gf256::ONE.mul(a), a);
    }

    #[test]
    fn test_gf256_mul_zero() {
        let a = Gf256(0x57);
        assert_eq!(a.mul(Gf256::ZERO), Gf256::ZERO);
    }

    #[test]
    fn test_gf256_mul_associative() {
        let a = Gf256(0x57);
        let b = Gf256(0x83);
        let c = Gf256(0x13);
        assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
    }

    #[test]
    fn test_gf256_mul_commutative() {
        let a = Gf256(0x57);
        let b = Gf256(0x83);
        assert_eq!(a.mul(b), b.mul(a));
    }

    #[test]
    fn test_gf256_inverse() {
        let a = Gf256(0x53);
        let inv = a.inv();
        assert_eq!(a.mul(inv), Gf256::ONE, "a * a^{{-1}} must equal 1");
    }

    #[test]
    fn test_gf256_inverse_zero() {
        assert_eq!(
            Gf256::ZERO.inv(),
            Gf256::ZERO,
            "0^{{-1}} = 0 by AES convention"
        );
    }

    #[test]
    fn test_gf256_all_nonzero_have_inverse() {
        for i in 1..=255u8 {
            let a = Gf256(i);
            let inv = a.inv();
            assert_eq!(
                a.mul(inv),
                Gf256::ONE,
                "Element 0x{:02X} must have a valid inverse",
                i
            );
        }
    }

    #[test]
    fn test_frobenius_fixed_points() {
        assert_eq!(frobenius(Gf256::ZERO), Gf256::ZERO);
        assert_eq!(frobenius(Gf256::ONE), Gf256::ONE);
        assert_eq!(frobenius_order(Gf256::ZERO), 1);
        assert_eq!(frobenius_order(Gf256::ONE), 1);
    }

    #[test]
    fn test_frobenius_orbit_divides_8() {
        for i in 0..=255u8 {
            let order = frobenius_order(Gf256(i));
            assert!(
                8 % order == 0,
                "Frobenius order {} for element 0x{:02X} must divide 8",
                order,
                i
            );
        }
    }

    #[test]
    fn test_generator_exists() {
        assert!(
            Gf256(0x03).is_generator(),
            "0x03 must be a generator of GF(2^8)*"
        );
    }

    #[test]
    fn test_sbox_algebraic_degree() {
        assert_eq!(
            sbox_algebraic_degree(),
            7,
            "AES S-box has maximum algebraic degree 7 for an 8-bit function"
        );
    }

    #[test]
    fn test_frobenius_orbit_generator() {
        let orbit = frobenius_orbit(Gf256(0x03));
        assert_eq!(orbit.len(), 8, "Primitive element has full Frobenius orbit");
    }
}
