#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum C64Error {
    #[error("complex components must be finite")]
    NonFinite,
}

/// Complex number with f64 components: z = re + im·i.
#[derive(Clone, Copy, Debug, PartialEq)]
#[repr(C)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    pub const ZERO: C64 = C64 { re: 0.0, im: 0.0 };
    pub const ONE: C64 = C64 { re: 1.0, im: 0.0 };
    pub const I: C64 = C64 { re: 0.0, im: 1.0 };

    pub fn new(re: f64, im: f64) -> Self {
        C64 { re, im }
    }

    pub fn try_new(re: f64, im: f64) -> Result<Self, C64Error> {
        if !re.is_finite() || !im.is_finite() {
            return Err(C64Error::NonFinite);
        }
        Ok(C64 { re, im })
    }

    pub fn zero() -> Self {
        Self::ZERO
    }

    pub fn one() -> Self {
        Self::ONE
    }

    pub fn re(&self) -> f64 {
        self.re
    }

    pub fn im(&self) -> f64 {
        self.im
    }

    pub fn real(r: f64) -> Self {
        C64 { re: r, im: 0.0 }
    }

    /// Complex conjugate: (a + ib)* = a − ib.
    pub fn conj(self) -> Self {
        C64 {
            re: self.re,
            im: -self.im,
        }
    }

    /// Squared modulus: |z|² = a² + b².
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    /// Modulus: |z| = √(a² + b²). Uses `hypot` for overflow safety.
    pub fn norm(self) -> f64 {
        self.re.hypot(self.im)
    }

    /// Scale by a real factor (kept for backward compatibility).
    pub fn scale(self, s: f64) -> Self {
        C64 {
            re: self.re * s,
            im: self.im * s,
        }
    }

    /// Unit complex phase e^{iθ}.
    pub fn exp_i(theta: f64) -> Self {
        C64 {
            re: theta.cos(),
            im: theta.sin(),
        }
    }

    /// Polar form: r·e^{iθ} = r(cos θ + i sin θ).
    pub fn polar(r: f64, theta: f64) -> Self {
        C64 {
            re: r * theta.cos(),
            im: r * theta.sin(),
        }
    }

    /// Approximate equality within tolerance.
    pub fn approx_eq(self, other: C64, tol: f64) -> bool {
        (self - other).norm() < tol
    }

    /// True if both real and imaginary parts are finite.
    pub fn is_finite(self) -> bool {
        self.re.is_finite() && self.im.is_finite()
    }

    /// Argument (phase angle): arg(z) = atan2(im, re).
    pub fn phase(self) -> f64 {
        self.im.atan2(self.re)
    }

    /// Alias for norm (magnitude): |z|.
    pub fn magnitude(self) -> f64 {
        self.norm()
    }
}

// ============================================================================
// Arithmetic operators
// ============================================================================

impl std::ops::Add for C64 {
    type Output = C64;
    fn add(self, rhs: C64) -> C64 {
        C64 {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }
}

impl std::ops::Sub for C64 {
    type Output = C64;
    fn sub(self, rhs: C64) -> C64 {
        C64 {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }
}

/// Complex multiplication: (a+ib)(c+id) = (ac−bd) + i(ad+bc).
impl std::ops::Mul for C64 {
    type Output = C64;
    fn mul(self, rhs: C64) -> C64 {
        C64 {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }
}

/// Complex division: (a+ib)/(c+id) = ((ac+bd) + i(bc−ad)) / (c²+d²).
impl std::ops::Div for C64 {
    type Output = C64;
    fn div(self, rhs: C64) -> C64 {
        let denom = rhs.re * rhs.re + rhs.im * rhs.im;
        assert!(denom.is_finite() && denom != 0.0, "invalid C64 divisor");
        C64 {
            re: (self.re * rhs.re + self.im * rhs.im) / denom,
            im: (self.im * rhs.re - self.re * rhs.im) / denom,
        }
    }
}

/// Negation: −(a+ib) = (−a) + i(−b).
impl std::ops::Neg for C64 {
    type Output = C64;
    fn neg(self) -> C64 {
        C64 {
            re: -self.re,
            im: -self.im,
        }
    }
}

/// Scalar multiplication: z * s.
impl std::ops::Mul<f64> for C64 {
    type Output = C64;
    fn mul(self, rhs: f64) -> C64 {
        C64 {
            re: self.re * rhs,
            im: self.im * rhs,
        }
    }
}

/// Scalar multiplication: s * z.
impl std::ops::Mul<C64> for f64 {
    type Output = C64;
    fn mul(self, rhs: C64) -> C64 {
        C64 {
            re: self * rhs.re,
            im: self * rhs.im,
        }
    }
}

/// Scalar division: z / s.
impl std::ops::Div<f64> for C64 {
    type Output = C64;
    fn div(self, rhs: f64) -> C64 {
        assert!(rhs.is_finite() && rhs != 0.0, "invalid scalar divisor");
        C64 {
            re: self.re / rhs,
            im: self.im / rhs,
        }
    }
}

impl std::ops::AddAssign for C64 {
    fn add_assign(&mut self, rhs: C64) {
        self.re += rhs.re;
        self.im += rhs.im;
    }
}

impl std::ops::SubAssign for C64 {
    fn sub_assign(&mut self, rhs: C64) {
        self.re -= rhs.re;
        self.im -= rhs.im;
    }
}

impl std::ops::MulAssign<f64> for C64 {
    fn mul_assign(&mut self, rhs: f64) {
        self.re *= rhs;
        self.im *= rhs;
    }
}

impl std::ops::MulAssign for C64 {
    fn mul_assign(&mut self, rhs: C64) {
        *self = *self * rhs;
    }
}

impl std::ops::DivAssign<f64> for C64 {
    fn div_assign(&mut self, rhs: f64) {
        assert!(rhs.is_finite() && rhs != 0.0, "invalid scalar divisor");
        self.re /= rhs;
        self.im /= rhs;
    }
}

impl Default for C64 {
    fn default() -> Self {
        C64::ZERO
    }
}

impl From<f64> for C64 {
    fn from(x: f64) -> Self {
        C64::real(x)
    }
}

// ============================================================================
// Display
// ============================================================================

impl std::fmt::Display for C64 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.im >= 0.0 {
            write!(f, "{:.6}+{:.6}i", self.re, self.im)
        } else {
            write!(f, "{:.6}{:.6}i", self.re, self.im)
        }
    }
}

// ============================================================================
// StarRing (involutive ring semantics)
// ============================================================================

/// An involutive ring: a ring equipped with an anti-involution *.
///
/// Laws:
///   1. (a*)* = a
///   2. (a + b)* = a* + b*
///   3. (a · b)* = b* · a*
///   4. 1* = 1
pub trait StarRing {
    fn star(&self) -> Self;
}

impl StarRing for C64 {
    fn star(&self) -> Self {
        self.conj()
    }
}

// Ring/Field/AnalyticRing impls gated: ring.rs disconnected to prevent 84-error cascade
// Re-enable when ring.rs + contract_monoidal are both active.
// impl super::ring::Semiring for C64 { ... }
// impl super::ring::Ring for C64 { ... }
// impl super::ring::Field for C64 { ... }
// impl super::ring::AnalyticRing for C64 { ... }

#[cfg(test)]
mod tests {
    use super::StarRing;
    use super::*;

    #[test]
    fn test_c64_identities() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);
        let div_mul = (a / b) * b;
        assert!(a.approx_eq(div_mul, 1e-10));
        assert!(a.approx_eq(a.conj().conj(), 1e-10));
    }

    #[test]
    fn test_star_involution() {
        let z = C64::new(3.0, -4.0);
        assert!(z.star().star().approx_eq(z, 1e-15));
    }

    #[test]
    fn test_star_additive_homomorphism() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, -1.0);
        let lhs = (a + b).star();
        let rhs = a.star() + b.star();
        assert!(lhs.approx_eq(rhs, 1e-15));
    }

    #[test]
    fn test_star_anti_multiplicative() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, -1.0);
        let lhs = (a * b).star();
        let rhs = b.star() * a.star();
        assert!(lhs.approx_eq(rhs, 1e-15));
    }

    #[test]
    fn test_star_unit_preservation() {
        assert!(C64::ONE.star().approx_eq(C64::ONE, 1e-15));
    }

    // Ring-dependent tests gated (ring.rs disconnected)
    // #[test] fn test_ring_zero_one() { ... }
    // #[test] fn test_ring_add_commutativity() { ... }
    // #[test] fn test_ring_mul_associativity() { ... }

    #[test]
    fn test_phase_and_magnitude() {
        let z = C64::new(0.0, 1.0);
        assert!((z.phase() - std::f64::consts::FRAC_PI_2).abs() < 1e-15);
        assert!((z.magnitude() - 1.0).abs() < 1e-15);
    }
}
