//! Complex arithmetic and tolerance policy.
//!
//! Authority note: floating point values are diagnostics. Nothing in this
//! crate turns an f64 comparison into an acceptance decision. Acceptance
//! verdicts come from `authority::ExactVerdict` (discrete, exact arithmetic).

/// Default numerical tolerance for *diagnostic* comparisons.
pub const DIAG_TOL: f64 = 1e-9;

/// Tolerance used when checking positivity of density spectra produced by
/// the Jacobi eigensolver (eigenvalues of exactly-PSD dyadic matrices can
/// appear as -1e-17).
pub const PSD_TOL: f64 = 1e-12;

/// A complex number in rectangular form.
#[derive(Clone, Copy, Debug, PartialEq, Default)]
pub struct Cx {
    pub re: f64,
    pub im: f64,
}

impl Cx {
    pub const ZERO: Cx = Cx { re: 0.0, im: 0.0 };
    pub const ONE: Cx = Cx { re: 1.0, im: 0.0 };
    pub const I: Cx = Cx { re: 0.0, im: 1.0 };

    #[inline]
    pub fn new(re: f64, im: f64) -> Self {
        Cx { re, im }
    }

    #[inline]
    pub fn real(re: f64) -> Self {
        Cx { re, im: 0.0 }
    }

    #[inline]
    pub fn conj(self) -> Self {
        Cx { re: self.re, im: -self.im }
    }

    #[inline]
    pub fn add(self, other: Cx) -> Cx {
        Cx::new(self.re + other.re, self.im + other.im)
    }

    #[inline]
    pub fn sub(self, other: Cx) -> Cx {
        Cx::new(self.re - other.re, self.im - other.im)
    }

    #[inline]
    pub fn mul(self, other: Cx) -> Cx {
        Cx::new(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )
    }

    #[inline]
    pub fn scale(self, k: f64) -> Cx {
        Cx::new(self.re * k, self.im * k)
    }

    #[inline]
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    #[inline]
    pub fn abs(self) -> f64 {
        self.norm_sq().sqrt()
    }

    /// Argument (phase). Only meaningful for nonzero values.
    #[inline]
    pub fn arg(self) -> f64 {
        self.im.atan2(self.re)
    }

    #[inline]
    pub fn is_finite(self) -> bool {
        self.re.is_finite() && self.im.is_finite()
    }
}

impl std::ops::Add for Cx {
    type Output = Cx;
    #[inline]
    fn add(self, rhs: Cx) -> Cx {
        self.add(rhs)
    }
}

impl std::ops::Sub for Cx {
    type Output = Cx;
    #[inline]
    fn sub(self, rhs: Cx) -> Cx {
        self.sub(rhs)
    }
}

impl std::ops::Mul for Cx {
    type Output = Cx;
    #[inline]
    fn mul(self, rhs: Cx) -> Cx {
        self.mul(rhs)
    }
}

/// Inner product `<u, v>` for real-valued feature vectors lifted to `Cx`.
pub fn real_inner(u: &[f64], v: &[f64]) -> f64 {
    debug_assert_eq!(u.len(), v.len());
    let mut s = 0.0;
    for i in 0..u.len() {
        s += u[i] * v[i];
    }
    s
}
