//! DER-11513 (`OWE-9504`). Exact Cayley unitary step over `Q(i)` for `n x n` Hermitian matrices.
//!
//! Mirrors `fm/lean/Math/PhaseKernels/QiMatrixCayley.lean`:
//! - for every `n x n` Hermitian matrix `H` over `Q(i)` and every rational half-step `s = dt / 2`,
//!   `I + i s H` is invertible (`||(I + i s H) v||^2 = ||v||^2 + s^2 ||H v||^2 > 0` for `v != 0`);
//! - exact Gauss-Jordan inversion over `Q(i)` constructs `U = (I - i s H)(I + i s H)^(-1)`, which
//!   satisfies `U^* U = I`, `U U^* = I`, and `||U psi||^2 = ||psi||^2`;
//! - first-order Euler update `(I - i dt H) psi` inflates norm by `dt^2 ||H psi||^2` whenever
//!   `dt != 0` and `H psi != 0`.
//! Exact `BigRational` arithmetic only; zero floating point.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

/// Exact Gaussian rational `(re, im)` in `Q(i)`.
pub type Qi = (BigRational, BigRational);

pub fn qi_zero() -> Qi {
    (BigRational::zero(), BigRational::zero())
}

pub fn qi_one() -> Qi {
    (BigRational::one(), BigRational::zero())
}

pub fn qi_from_i64(re: i64, im: i64) -> Qi {
    (
        BigRational::from_integer(BigInt::from(re)),
        BigRational::from_integer(BigInt::from(im)),
    )
}

pub fn qi_is_zero(z: &Qi) -> bool {
    z.0.is_zero() && z.1.is_zero()
}

pub fn qi_add(a: &Qi, b: &Qi) -> Qi {
    (&a.0 + &b.0, &a.1 + &b.1)
}

pub fn qi_sub(a: &Qi, b: &Qi) -> Qi {
    (&a.0 - &b.0, &a.1 - &b.1)
}

pub fn qi_mul(a: &Qi, b: &Qi) -> Qi {
    (&a.0 * &b.0 - &a.1 * &b.1, &a.0 * &b.1 + &a.1 * &b.0)
}

pub fn qi_conj(a: &Qi) -> Qi {
    (a.0.clone(), -&a.1)
}

pub fn qi_norm_sq(a: &Qi) -> BigRational {
    &a.0 * &a.0 + &a.1 * &a.1
}

pub fn qi_inv(a: &Qi) -> Option<Qi> {
    let n = qi_norm_sq(a);
    if n.is_zero() {
        None
    } else {
        Some((&a.0 / &n, -&a.1 / &n))
    }
}

/// Square `n x n` matrix over `Q(i)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QiMat {
    pub n: usize,
    pub rows: Vec<Vec<Qi>>,
}

impl QiMat {
    fn assert_square(&self) {
        assert_eq!(self.rows.len(), self.n, "QiMat: row count must equal n");
        assert!(
            self.rows.iter().all(|r| r.len() == self.n),
            "QiMat: every row length must equal n"
        );
    }

    pub fn identity(n: usize) -> Self {
        let mut rows = vec![vec![qi_zero(); n]; n];
        for i in 0..n {
            rows[i][i] = qi_one();
        }
        Self { n, rows }
    }

    pub fn adjoint(&self) -> Self {
        self.assert_square();
        let mut rows = vec![vec![qi_zero(); self.n]; self.n];
        for r in 0..self.n {
            for c in 0..self.n {
                rows[r][c] = qi_conj(&self.rows[c][r]);
            }
        }
        Self { n: self.n, rows }
    }

    pub fn is_hermitian(&self) -> bool {
        self.assert_square();
        self == &self.adjoint()
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        self.assert_square();
        rhs.assert_square();
        assert_eq!(self.n, rhs.n);
        let n = self.n;
        let mut rows = vec![vec![qi_zero(); n]; n];
        for r in 0..n {
            for c in 0..n {
                let mut acc = qi_zero();
                for k in 0..n {
                    acc = qi_add(&acc, &qi_mul(&self.rows[r][k], &rhs.rows[k][c]));
                }
                rows[r][c] = acc;
            }
        }
        Self { n, rows }
    }

    pub fn apply(&self, v: &[Qi]) -> Vec<Qi> {
        self.assert_square();
        assert_eq!(self.n, v.len());
        (0..self.n)
            .map(|r| {
                let mut acc = qi_zero();
                for c in 0..self.n {
                    acc = qi_add(&acc, &qi_mul(&self.rows[r][c], &v[c]));
                }
                acc
            })
            .collect()
    }

    /// `I + (0, s) * H` (`sign_plus = true`) or `I - (0, s) * H` (`sign_plus = false`).
    pub fn shifted_imag(&self, s: &BigRational, sign_plus: bool) -> Self {
        self.assert_square();
        let factor = if sign_plus {
            (BigRational::zero(), s.clone())
        } else {
            (BigRational::zero(), -s)
        };
        let mut out = Self::identity(self.n);
        for r in 0..self.n {
            for c in 0..self.n {
                let term = qi_mul(&factor, &self.rows[r][c]);
                out.rows[r][c] = qi_add(&out.rows[r][c], &term);
            }
        }
        out
    }

    /// Exact Gauss-Jordan inverse over `Q(i)`. Returns `None` iff singular.
    pub fn inverse(&self) -> Option<Self> {
        self.assert_square();
        let n = self.n;
        let mut a = self.rows.clone();
        let mut inv = Self::identity(n).rows;
        for col in 0..n {
            let piv = (col..n).find(|&r| !qi_is_zero(&a[r][col]))?;
            a.swap(col, piv);
            inv.swap(col, piv);
            let p_inv = qi_inv(&a[col][col])?;
            for j in 0..n {
                a[col][j] = qi_mul(&a[col][j], &p_inv);
                inv[col][j] = qi_mul(&inv[col][j], &p_inv);
            }
            for r in 0..n {
                if r == col || qi_is_zero(&a[r][col]) {
                    continue;
                }
                let f = a[r][col].clone();
                for j in 0..n {
                    let sub_a = qi_mul(&f, &a[col][j]);
                    a[r][j] = qi_sub(&a[r][j], &sub_a);
                    let sub_i = qi_mul(&f, &inv[col][j]);
                    inv[r][j] = qi_sub(&inv[r][j], &sub_i);
                }
            }
        }
        Some(Self { n, rows: inv })
    }

    /// Exact Cayley step `U(s) = (I - i s H) (I + i s H)^(-1)` (`s = dt / 2`).
    pub fn cayley_step(&self, half_dt: &BigRational) -> Option<Self> {
        let minus = self.shifted_imag(half_dt, false);
        let plus_inv = self.shifted_imag(half_dt, true).inverse()?;
        Some(minus.mul(&plus_inv))
    }
}

pub fn vec_norm_sq(v: &[Qi]) -> BigRational {
    v.iter().map(qi_norm_sq).sum()
}

/// First-order Euler step `(I - i dt H) psi`.
pub fn euler_step(h: &QiMat, dt: &BigRational, psi: &[Qi]) -> Vec<Qi> {
    h.shifted_imag(dt, false).apply(psi)
}
