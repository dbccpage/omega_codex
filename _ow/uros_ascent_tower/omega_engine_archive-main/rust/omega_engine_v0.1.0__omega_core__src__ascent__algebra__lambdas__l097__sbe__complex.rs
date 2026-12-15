//! Complex number arithmetic for Hilbert space computations.
//!
//! Provides `C64` — a minimal complex number type with f64 components.
//! This is the foundation type for all density matrix operations.
//!
//! Stack-copyable (16 bytes), no heap allocation, no generic overhead.

// ============================================================================
// Complex arithmetic
// ============================================================================

/// Complex number with f64 components: z = re + im·i.
#[derive(Clone, Copy, Debug)]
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

    /// Complex exponential: e^{iθ} = cos θ + i sin θ.
    ///
    /// Essential for quantum evolution: U = e^{−iHt}.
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
        assert!(denom != 0.0, "C64 division by zero");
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
        assert!(rhs != 0.0, "C64 division by zero");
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
        assert!(rhs != 0.0, "C64 division by zero");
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
// Comparison + Display
// ============================================================================

/// Exact float comparison. For physics/numerical work, prefer `z1.approx_eq(z2, tol)`.
impl PartialEq for C64 {
    fn eq(&self, other: &Self) -> bool {
        self.re == other.re && self.im == other.im
    }
}

impl std::fmt::Display for C64 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.im >= 0.0 {
            write!(f, "{:.6}+{:.6}i", self.re, self.im)
        } else {
            write!(f, "{:.6}{:.6}i", self.re, self.im)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_c64_identities() {
        let a = C64::new(1.0, 2.0);
        let b = C64::new(3.0, 4.0);
        let div_mul = (a / b) * b;
        assert!(a.approx_eq(div_mul, 1e-10));
        assert!(a.approx_eq(a.conj().conj(), 1e-10));
    }
}
