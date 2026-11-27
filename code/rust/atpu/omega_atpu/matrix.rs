//! Dense integer matrices, row-major. Boundary matrices enter the ATPU in this form.

use crate::error::RefusalReason;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct IntMatrix {
    pub rows: usize,
    pub cols: usize,
    /// Row-major entries, length `rows * cols`.
    pub data: Vec<i64>,
}

impl IntMatrix {
    /// Zero matrix, or `None` when `rows * cols` overflows or cannot be
    /// allocated. Never panics.
    pub fn try_zeros(rows: usize, cols: usize) -> Option<Self> {
        let len = rows.checked_mul(cols)?;
        let mut data = Vec::new();
        data.try_reserve_exact(len).ok()?;
        data.resize(len, 0);
        Some(Self { rows, cols, data })
    }

    /// Zero matrix. Panics if `rows * cols` overflows; callers on an admission
    /// path admit the size first or use [`IntMatrix::try_zeros`].
    pub fn zeros(rows: usize, cols: usize) -> Self {
        Self {
            rows,
            cols,
            data: vec![0; rows * cols],
        }
    }

    /// Build from row-major data, refusing a length that does not match the shape.
    pub fn new(rows: usize, cols: usize, data: Vec<i64>) -> Result<Self, RefusalReason> {
        let expected = rows.checked_mul(cols);
        if expected != Some(data.len()) {
            return Err(RefusalReason::Shape {
                rows,
                cols,
                len: data.len(),
            });
        }
        Ok(Self { rows, cols, data })
    }

    /// Build from rows; all rows must have the same width.
    pub fn from_rows(rows: &[Vec<i64>]) -> Result<Self, RefusalReason> {
        let cols = rows.first().map_or(0, Vec::len);
        let mut data = Vec::with_capacity(rows.len() * cols);
        for row in rows {
            if row.len() != cols {
                return Err(RefusalReason::Shape {
                    rows: rows.len(),
                    cols,
                    len: row.len(),
                });
            }
            data.extend_from_slice(row);
        }
        Ok(Self {
            rows: rows.len(),
            cols,
            data,
        })
    }

    /// Refuse a matrix whose data length does not match its shape. Fields are
    /// public and deserialisable, so every admission boundary calls this.
    pub fn validate(&self) -> Result<(), RefusalReason> {
        if self.rows.checked_mul(self.cols) != Some(self.data.len()) {
            return Err(RefusalReason::Shape {
                rows: self.rows,
                cols: self.cols,
                len: self.data.len(),
            });
        }
        Ok(())
    }

    pub fn get(&self, r: usize, c: usize) -> i64 {
        self.data[r * self.cols + c]
    }

    pub fn set(&mut self, r: usize, c: usize, v: i64) {
        self.data[r * self.cols + c] = v;
    }

    pub fn to_rows(&self) -> Vec<Vec<i64>> {
        (0..self.rows)
            .map(|r| self.data[r * self.cols..(r + 1) * self.cols].to_vec())
            .collect()
    }

    /// Entries reduced to `0..p`, row-major.
    pub fn residues(&self, p: u32) -> Vec<u32> {
        let m = i64::from(p);
        // rem_euclid of an i64 by a positive modulus below 2^31 lies in 0..p, so the cast is exact.
        self.data.iter().map(|&x| x.rem_euclid(m) as u32).collect()
    }

    /// Exact product over Z, or `None` on a malformed input, a shape mismatch,
    /// an output shape that overflows or cannot be allocated, or `i64` overflow.
    /// Work is proportional to the stored entries, never to an empty dimension.
    pub fn checked_mul(&self, other: &IntMatrix) -> Option<IntMatrix> {
        if self.cols != other.rows || self.validate().is_err() || other.validate().is_err() {
            return None;
        }
        let mut out = IntMatrix::try_zeros(self.rows, other.cols)?;
        if other.cols == 0 {
            return Some(out);
        }
        for (idx, &a) in self.data.iter().enumerate() {
            if a == 0 {
                continue;
            }
            // `self.data` is non-empty here, so `self.cols > 0`.
            let (i, k) = (idx / self.cols, idx % self.cols);
            for j in 0..other.cols {
                let b = other.get(k, j);
                if b == 0 {
                    continue;
                }
                let cur = out.get(i, j);
                out.set(i, j, cur.checked_add(a.checked_mul(b)?)?);
            }
        }
        Some(out)
    }

    pub fn is_zero(&self) -> bool {
        self.data.iter().all(|&x| x == 0)
    }
}
