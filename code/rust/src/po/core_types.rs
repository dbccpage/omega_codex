//! Refusal outcomes, Gaussian rationals and an exact rational matrix for the
//! Projection Obstruction port.
//!
//! Ported from `code/python/src/po/core.py` (omega_codex, 2026-11-12).
//! Reconstructed, not copied: no legacy Rust file matched this shape closely
//! enough to reuse; the `BigRational` matrix follows the Gaussian-elimination
//! layout of the Python `RationalMatrix`.
//!
//! The Python float/bool firewall (`require_fraction`, `require_int`,
//! `require_vector`, `require_matrix`) is enforced here by the types: every
//! numeric input is a `BigRational` or an integer type, so there is no runtime
//! check to port. The Python `Accepted` wrapper is replaced by `Ok(_)`; its
//! constant `authority_effect = None` field carried no information.
//!
//! AuthorityEffect: None. Nothing here is a proof; it is exact arithmetic.

use std::fmt;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// Refusal codes. The first nine match the Python `RefusalCode`.
/// `InvariantViolation` is added because several Python functions return it on
/// their failure path although the Python enum never defined it (those paths
/// would have raised `AttributeError`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RefusalCode {
    InvalidInput,
    CertificateMismatch,
    BudgetExhausted,
    Unbounded,
    NoRule,
    NotRetained,
    ScopeViolation,
    SlaterViolation,
    NumericalRefusal,
    InvariantViolation,
}

impl RefusalCode {
    /// The wire string used by the Python enum.
    pub fn as_str(self) -> &'static str {
        match self {
            RefusalCode::InvalidInput => "INVALID_INPUT",
            RefusalCode::CertificateMismatch => "CERTIFICATE_MISMATCH",
            RefusalCode::BudgetExhausted => "BUDGET_EXHAUSTED",
            RefusalCode::Unbounded => "UNBOUNDED",
            RefusalCode::NoRule => "NO_RULE",
            RefusalCode::NotRetained => "NOT_RETAINED",
            RefusalCode::ScopeViolation => "SCOPE_VIOLATION",
            RefusalCode::SlaterViolation => "SLATER_VIOLATION",
            RefusalCode::NumericalRefusal => "NUMERICAL_REFUSAL",
            RefusalCode::InvariantViolation => "INVARIANT_VIOLATION",
        }
    }
}

/// A refusal with its code and a human-readable message.
///
/// Python raised `ValueError`/`TypeError` for malformed input in many places
/// and returned `Refused` in others. The port returns `Refused` with
/// `InvalidInput` wherever Python raised on a value error, and keeps the
/// Python code wherever Python returned a `Refused`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refused {
    pub code: RefusalCode,
    pub message: String,
}

impl Refused {
    pub fn new(code: RefusalCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    pub fn invalid(message: impl Into<String>) -> Self {
        Self::new(RefusalCode::InvalidInput, message)
    }
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code.as_str(), self.message)
    }
}

/// `Ok(value)` is the Python `Accepted(value)`; `Err` is `Refused`.
pub type Outcome<T> = Result<T, Refused>;

/// Integer as an exact rational.
pub fn q(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

/// `num / den` as an exact rational. Panics on `den == 0` (test/fixture helper).
pub fn qr(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

/// Vector of integers as exact rationals.
pub fn qv(vals: &[i64]) -> Vec<BigRational> {
    vals.iter().map(|&v| q(v)).collect()
}

/// Exact Gaussian rational `real + imag * i`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GaussianRational {
    pub real: BigRational,
    pub imag: BigRational,
}

impl GaussianRational {
    pub fn new(real: BigRational, imag: BigRational) -> Self {
        Self { real, imag }
    }

    pub fn from_ints(real: i64, imag: i64) -> Self {
        Self::new(q(real), q(imag))
    }

    pub fn add(&self, other: &Self) -> Self {
        Self::new(&self.real + &other.real, &self.imag + &other.imag)
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self::new(&self.real - &other.real, &self.imag - &other.imag)
    }

    pub fn mul(&self, other: &Self) -> Self {
        Self::new(
            &self.real * &other.real - &self.imag * &other.imag,
            &self.real * &other.imag + &self.imag * &other.real,
        )
    }

    pub fn scale(&self, c: &BigRational) -> Self {
        Self::new(&self.real * c, &self.imag * c)
    }

    /// Division; refuses a zero divisor (Python raised `ZeroDivisionError`).
    pub fn div(&self, other: &Self) -> Outcome<Self> {
        let denom = other.norm_sq();
        if denom.is_zero() {
            return Err(Refused::invalid("Division by zero Gaussian rational"));
        }
        Ok(Self::new(
            (&self.real * &other.real + &self.imag * &other.imag) / &denom,
            (&self.imag * &other.real - &self.real * &other.imag) / &denom,
        ))
    }

    pub fn neg(&self) -> Self {
        Self::new(-&self.real, -&self.imag)
    }

    pub fn conj(&self) -> Self {
        Self::new(self.real.clone(), -&self.imag)
    }

    pub fn norm_sq(&self) -> BigRational {
        &self.real * &self.real + &self.imag * &self.imag
    }
}

/// Exact matrix over `BigRational` with Gaussian elimination, rank and
/// nullspace.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RationalMatrix {
    pub rows: usize,
    pub cols: usize,
    pub data: Vec<Vec<BigRational>>,
}

impl RationalMatrix {
    /// Build from rows; refuses ragged input. An empty row list gives `0 x 0`.
    pub fn from_rows(rows: Vec<Vec<BigRational>>) -> Outcome<Self> {
        let num_rows = rows.len();
        let num_cols = rows.first().map_or(0, Vec::len);
        for (r, row) in rows.iter().enumerate() {
            if row.len() != num_cols {
                return Err(Refused::invalid(format!(
                    "Inconsistent column count at row {r}: {} != {num_cols}",
                    row.len()
                )));
            }
        }
        Ok(Self {
            rows: num_rows,
            cols: num_cols,
            data: rows,
        })
    }

    /// Build from integer rows (fixture helper). Panics on ragged input.
    pub fn from_i64(rows: &[&[i64]]) -> Self {
        Self::from_rows(rows.iter().map(|r| qv(r)).collect()).expect("ragged integer matrix")
    }

    pub fn zeros(rows: usize, cols: usize) -> Self {
        let data = if cols == 0 {
            // Keep the Python shape: `rows` empty rows.
            vec![Vec::new(); rows]
        } else {
            vec![vec![BigRational::zero(); cols]; rows]
        };
        Self { rows, cols, data }
    }

    pub fn identity(n: usize) -> Self {
        let mut m = Self::zeros(n, n);
        for i in 0..n {
            m.data[i][i] = BigRational::one();
        }
        m
    }

    pub fn get(&self, r: usize, c: usize) -> &BigRational {
        &self.data[r][c]
    }

    pub fn is_zero(&self) -> bool {
        self.data.iter().flatten().all(Zero::is_zero)
    }

    pub fn transpose(&self) -> Self {
        let mut out = Self::zeros(self.cols, self.rows);
        for r in 0..self.rows {
            for c in 0..self.cols {
                out.data[c][r] = self.data[r][c].clone();
            }
        }
        out
    }

    pub fn matmul(&self, other: &Self) -> Outcome<Self> {
        if self.cols != other.rows {
            return Err(Refused::invalid(format!(
                "Matrix dimension mismatch: ({}x{}) and ({}x{})",
                self.rows, self.cols, other.rows, other.cols
            )));
        }
        let mut out = Self::zeros(self.rows, other.cols);
        for r in 0..self.rows {
            for c in 0..other.cols {
                let mut acc = BigRational::zero();
                for k in 0..self.cols {
                    acc += &self.data[r][k] * &other.data[k][c];
                }
                out.data[r][c] = acc;
            }
        }
        Ok(out)
    }

    pub fn matvec(&self, vec: &[BigRational]) -> Outcome<Vec<BigRational>> {
        if vec.len() != self.cols {
            return Err(Refused::invalid(format!(
                "Vector dimension mismatch: {} != {}",
                vec.len(),
                self.cols
            )));
        }
        Ok((0..self.rows)
            .map(|r| {
                let mut acc = BigRational::zero();
                for c in 0..self.cols {
                    acc += &self.data[r][c] * &vec[c];
                }
                acc
            })
            .collect())
    }

    /// Entrywise sum; refuses a shape mismatch.
    pub fn add(&self, other: &Self) -> Outcome<Self> {
        self.zip_with(other, |a, b| a + b, "addition")
    }

    /// Entrywise difference; refuses a shape mismatch.
    pub fn sub(&self, other: &Self) -> Outcome<Self> {
        self.zip_with(other, |a, b| a - b, "subtraction")
    }

    pub fn scale(&self, s: &BigRational) -> Self {
        let mut out = self.clone();
        for v in out.data.iter_mut().flatten() {
            *v = &*v * s;
        }
        out
    }

    fn zip_with(
        &self,
        other: &Self,
        f: impl Fn(&BigRational, &BigRational) -> BigRational,
        what: &str,
    ) -> Outcome<Self> {
        if self.rows != other.rows || self.cols != other.cols {
            return Err(Refused::invalid(format!("Matrix dimension mismatch in {what}")));
        }
        let mut out = self.clone();
        for r in 0..self.rows {
            for c in 0..self.cols {
                out.data[r][c] = f(&self.data[r][c], &other.data[r][c]);
            }
        }
        Ok(out)
    }

    /// Reduced row echelon form, rank and pivot columns.
    pub fn rref(&self) -> (Self, usize, Vec<usize>) {
        if self.rows == 0 || self.cols == 0 {
            return (self.clone(), 0, Vec::new());
        }
        let mut grid = self.data.clone();
        let mut pivots = Vec::new();
        let mut r = 0;
        for c in 0..self.cols {
            let Some(pivot_row) = (r..self.rows).find(|&i| !grid[i][c].is_zero()) else {
                continue;
            };
            grid.swap(r, pivot_row);
            let pivot_val = grid[r][c].clone();
            for v in grid[r].iter_mut() {
                *v = &*v / &pivot_val;
            }
            for i in 0..self.rows {
                if i != r && !grid[i][c].is_zero() {
                    let factor = grid[i][c].clone();
                    for k in 0..self.cols {
                        let delta = &factor * &grid[r][k];
                        grid[i][k] -= delta;
                    }
                }
            }
            pivots.push(c);
            r += 1;
            if r == self.rows {
                break;
            }
        }
        let rank = pivots.len();
        (
            Self {
                rows: self.rows,
                cols: self.cols,
                data: grid,
            },
            rank,
            pivots,
        )
    }

    pub fn rank(&self) -> usize {
        self.rref().1
    }

    /// Exact rational basis of the kernel, one vector per free column.
    pub fn nullspace(&self) -> Vec<Vec<BigRational>> {
        let (rref, _, pivots) = self.rref();
        (0..self.cols)
            .filter(|c| !pivots.contains(c))
            .map(|free| {
                let mut v = vec![BigRational::zero(); self.cols];
                v[free] = BigRational::one();
                for (r, &piv) in pivots.iter().enumerate() {
                    v[piv] = -rref.data[r][free].clone();
                }
                v
            })
            .collect()
    }
}

/// Exact `sum |x_i|`.
pub fn abs_sum(vals: &[BigRational]) -> BigRational {
    vals.iter().map(Signed::abs).fold(BigRational::zero(), |a, b| a + b)
}
