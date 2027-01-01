//! Exact rational weighted-L1 certificates and 1-cochain classification.
//!
//! The L1 check uses the supplied potential and dual. It does not search.
//! An empty `D1` declares degree 2 to be zero.
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::{Signed, Zero};
use thiserror::Error;

#[derive(Debug, Error, PartialEq, Eq)]
pub enum LinearError {
    #[error("{0} must have at least one row")]
    EmptyMatrix(&'static str),
    #[error("{0} must be rectangular with at least one column")]
    Ragged(&'static str),
    #[error("{name} must have length {expected}, got {got}")]
    Length {
        name: &'static str,
        expected: usize,
        got: usize,
    },
    #[error("All weights must be strictly positive")]
    NonpositiveWeight,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum L1Status {
    OptimalityVerified,
    LowerBoundVerified,
    InvalidCertificate,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct L1Certificate {
    pub optimum: Option<BigRational>,
    pub duality_gap: Option<BigRational>,
    status: L1Status,
}

impl L1Certificate {
    pub const fn schema(&self) -> &'static str {
        "lggr.l1.v1"
    }

    pub const fn authority_effect(&self) -> &'static str {
        "None"
    }

    pub const fn status(&self) -> &'static str {
        match self.status {
            L1Status::OptimalityVerified => "OPTIMALITY_VERIFIED",
            L1Status::LowerBoundVerified => "LOWER_BOUND_VERIFIED",
            L1Status::InvalidCertificate => "INVALID_CERTIFICATE",
        }
    }

    pub fn optimum_receipt(&self) -> Option<String> {
        self.optimum.as_ref().map(ToString::to_string)
    }

    pub fn duality_gap_receipt(&self) -> Option<String> {
        self.duality_gap.as_ref().map(ToString::to_string)
    }
}

pub(crate) type Vector = Vec<BigRational>;
pub(crate) type Matrix = Vec<Vector>;

fn rational(value: i64) -> BigRational {
    BigRational::from_integer(value.into())
}

fn vector_i64(values: &[i64], name: &'static str, size: usize) -> Result<Vector, LinearError> {
    if values.len() != size {
        return Err(LinearError::Length {
            name,
            expected: size,
            got: values.len(),
        });
    }
    Ok(values.iter().copied().map(rational).collect())
}

pub(crate) fn matrix_i64(rows: &[&[i64]], name: &'static str) -> Result<Matrix, LinearError> {
    if rows.is_empty() {
        return Err(LinearError::EmptyMatrix(name));
    }
    let width = rows[0].len();
    if width == 0 || rows.iter().any(|row| row.len() != width) {
        return Err(LinearError::Ragged(name));
    }
    rows.iter()
        .map(|row| vector_i64(row, name, width))
        .collect()
}

fn transpose(matrix: &Matrix) -> Matrix {
    let columns = matrix[0].len();
    (0..columns)
        .map(|column| matrix.iter().map(|row| row[column].clone()).collect())
        .collect()
}

fn matvec(matrix: &Matrix, vector: &[BigRational]) -> Result<Vector, LinearError> {
    let width = matrix[0].len();
    if vector.len() != width {
        return Err(LinearError::Length {
            name: "vector",
            expected: width,
            got: vector.len(),
        });
    }
    Ok(matrix
        .iter()
        .map(|row| {
            row.iter()
                .zip(vector)
                .map(|(coefficient, value)| coefficient * value)
                .sum()
        })
        .collect())
}

/// Check supplied primal and dual evidence for `min_x sum w_e |h_e - (D x)_e|`.
pub fn verify_l1_certificate(
    d: &[&[i64]],
    h: &[i64],
    weights: &[i64],
    potential: &[i64],
    dual: &[i64],
) -> Result<L1Certificate, LinearError> {
    let operator = matrix_i64(d, "D")?;
    let rows = operator.len();
    let columns = operator[0].len();
    let observed = vector_i64(h, "h", rows)?;
    let weight = vector_i64(weights, "weights", rows)?;
    let supplied_potential = vector_i64(potential, "potential", columns)?;
    let supplied_dual = vector_i64(dual, "dual", rows)?;
    if weight.iter().any(|value| !value.is_positive()) {
        return Err(LinearError::NonpositiveWeight);
    }
    let image = matvec(&operator, &supplied_potential)?;
    let residual: Vector = observed
        .iter()
        .zip(&image)
        .map(|(left, right)| left - right)
        .collect();
    let annihilator = matvec(&transpose(&operator), &supplied_dual)?;
    let bounded = supplied_dual
        .iter()
        .zip(&weight)
        .all(|(dual_row, bound)| dual_row.abs() <= *bound);
    let annihilates = annihilator.iter().all(Zero::is_zero);
    let lower: BigRational = supplied_dual
        .iter()
        .zip(&observed)
        .map(|(dual_row, edge)| dual_row * edge)
        .sum();
    let upper: BigRational = weight
        .iter()
        .zip(&residual)
        .map(|(edge_weight, defect)| edge_weight * defect.abs())
        .sum();
    let valid = bounded && annihilates;
    let matched = valid && lower == upper;
    let status = if matched {
        L1Status::OptimalityVerified
    } else if valid {
        L1Status::LowerBoundVerified
    } else {
        L1Status::InvalidCertificate
    };
    Ok(L1Certificate {
        duality_gap: valid.then(|| &upper - &lower),
        optimum: matched.then_some(upper),
        status,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CochainStatus {
    Exact,
    ClosureFailure,
    ClosedNonexact,
    InvalidComplex,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CochainClass {
    pub repair_exists: bool,
    pub represents_nonzero_h1: bool,
    pub closure: Vec<BigRational>,
    status: CochainStatus,
}

impl CochainClass {
    pub const fn schema(&self) -> &'static str {
        "lggr.cochain.v1"
    }

    pub const fn authority_effect(&self) -> &'static str {
        "None"
    }

    pub const fn status(&self) -> &'static str {
        match self.status {
            CochainStatus::Exact => "EXACT",
            CochainStatus::ClosureFailure => "CLOSURE_FAILURE",
            CochainStatus::ClosedNonexact => "CLOSED_NONEXACT",
            CochainStatus::InvalidComplex => "INVALID_COMPLEX",
        }
    }

    pub fn closure_receipt(&self) -> Vec<String> {
        self.closure.iter().map(ToString::to_string).collect()
    }
}

pub(crate) fn matmul(left: &Matrix, right: &Matrix) -> Result<Matrix, LinearError> {
    if left[0].len() != right.len() {
        return Err(LinearError::Length {
            name: "matmul",
            expected: left[0].len(),
            got: right.len(),
        });
    }
    let right_transpose = transpose(right);
    Ok(left
        .iter()
        .map(|row| {
            right_transpose
                .iter()
                .map(|column| {
                    row.iter()
                        .zip(column)
                        .map(|(left_entry, right_entry)| left_entry * right_entry)
                        .sum()
                })
                .collect()
        })
        .collect())
}

pub(crate) fn matrix_is_zero(matrix: &Matrix) -> bool {
    matrix.iter().all(|row| row.iter().all(Zero::is_zero))
}

fn solve_exact(operator: &Matrix, rhs: &[BigRational]) -> Result<Option<Vector>, LinearError> {
    if operator.len() != rhs.len() {
        return Err(LinearError::Length {
            name: "h",
            expected: operator.len(),
            got: rhs.len(),
        });
    }
    let rows = operator.len();
    let columns = operator[0].len();
    let mut work: Vec<Vec<BigRational>> = operator
        .iter()
        .zip(rhs)
        .map(|(row, value)| {
            let mut extended = row.clone();
            extended.push(value.clone());
            extended
        })
        .collect();
    let mut pivot_columns = Vec::new();
    let mut pivot_row = 0;
    for column in 0..columns {
        if pivot_row == rows {
            break;
        }
        let Some(chosen) = (pivot_row..rows).find(|&row| !work[row][column].is_zero()) else {
            continue;
        };
        work.swap(pivot_row, chosen);
        let pivot = work[pivot_row][column].clone();
        for value in &mut work[pivot_row] {
            *value /= &pivot;
        }
        let pivot_values = work[pivot_row].clone();
        for (row_index, work_row) in work.iter_mut().enumerate() {
            if row_index == pivot_row {
                continue;
            }
            let factor = work_row[column].clone();
            for (value, pivot_value) in work_row.iter_mut().zip(&pivot_values) {
                *value -= &factor * pivot_value;
            }
        }
        pivot_columns.push(column);
        pivot_row += 1;
    }
    if work
        .iter()
        .any(|row| row[..columns].iter().all(Zero::is_zero) && !row[columns].is_zero())
    {
        return Ok(None);
    }
    let mut solution = vec![BigRational::from_integer(0.into()); columns];
    for (row, column) in pivot_columns.iter().enumerate() {
        solution[*column] = work[row][columns].clone();
    }
    Ok(Some(solution))
}

/// Classify `h` against `D0` and `D1`. Empty `D1` means degree 2 is zero.
pub fn classify_cochain(
    d0: &[&[i64]],
    h: &[i64],
    d1: &[&[i64]],
) -> Result<CochainClass, LinearError> {
    let boundary = matrix_i64(d0, "D0")?;
    let cochain = vector_i64(h, "h", boundary.len())?;
    let solution = solve_exact(&boundary, &cochain)?;
    if d1.is_empty() {
        let exact = solution.is_some();
        return Ok(CochainClass {
            repair_exists: exact,
            represents_nonzero_h1: !exact,
            closure: Vec::new(),
            status: if exact {
                CochainStatus::Exact
            } else {
                CochainStatus::ClosedNonexact
            },
        });
    }
    let coboundary = matrix_i64(d1, "D1")?;
    if coboundary[0].len() != boundary.len() {
        return Err(LinearError::Length {
            name: "D1",
            expected: boundary.len(),
            got: coboundary[0].len(),
        });
    }
    let composition = matmul(&coboundary, &boundary)?;
    if !matrix_is_zero(&composition) {
        return Ok(CochainClass {
            repair_exists: solution.is_some(),
            represents_nonzero_h1: false,
            closure: Vec::new(),
            status: CochainStatus::InvalidComplex,
        });
    }
    let closure = matvec(&coboundary, &cochain)?;
    let closed = closure.iter().all(Zero::is_zero);
    let exact = solution.is_some();
    let status = if !closed {
        CochainStatus::ClosureFailure
    } else if exact {
        CochainStatus::Exact
    } else {
        CochainStatus::ClosedNonexact
    };
    Ok(CochainClass {
        repair_exists: exact,
        represents_nonzero_h1: closed && !exact,
        closure,
        status,
    })
}

#[cfg(test)]
mod tests {
    use super::{classify_cochain, verify_l1_certificate, LinearError};
    use num_rational::BigRational;

    fn triangle() -> [&'static [i64]; 3] {
        [&[-1, 1, 0], &[0, -1, 1], &[-1, 0, 1]]
    }

    #[test]
    fn triangle_l1_certificate_is_optimal() {
        let d = triangle();
        let h = [1_i64, 1, 1];
        let weights = [1_i64, 1, 1];
        let potential = [0_i64, 1, 2];
        let dual = [1_i64, 1, -1];
        let cert = verify_l1_certificate(&d, &h, &weights, &potential, &dual)
            .expect("supplied triangle certificate");
        let one = BigRational::from_integer(1.into());
        let zero = BigRational::from_integer(0.into());
        assert_eq!(cert.schema(), "lggr.l1.v1");
        assert_eq!(cert.authority_effect(), "None");
        assert_eq!(cert.status(), "OPTIMALITY_VERIFIED");
        assert_eq!(cert.optimum, Some(one));
        assert_eq!(cert.duality_gap, Some(zero));
        assert_eq!(cert.optimum_receipt(), Some("1".to_string()));
        assert_eq!(cert.duality_gap_receipt(), Some("0".to_string()));

        let refused = verify_l1_certificate(&d, &h, &[0, 1, 1], &potential, &dual);
        assert!(matches!(refused, Err(LinearError::NonpositiveWeight)));
    }

    #[test]
    fn unfilled_triangle_is_closed_nonexact_and_filled_triangle_fails_closure() {
        let d0 = triangle();
        let h = [1_i64, 1, 1];
        let unfilled = classify_cochain(&d0, &h, &[]).expect("unfilled triangle");
        assert_eq!(unfilled.schema(), "lggr.cochain.v1");
        assert_eq!(unfilled.authority_effect(), "None");
        assert_eq!(unfilled.status(), "CLOSED_NONEXACT");
        assert!(!unfilled.repair_exists);
        assert!(unfilled.represents_nonzero_h1);
        assert!(unfilled.closure.is_empty());

        let filled_row: &[i64] = &[1, 1, -1];
        let filled = classify_cochain(&d0, &h, &[filled_row]).expect("filled triangle");
        let one = BigRational::from_integer(1.into());
        assert_eq!(filled.status(), "CLOSURE_FAILURE");
        assert_eq!(filled.closure, vec![one]);
        assert_eq!(filled.closure_receipt(), vec!["1".to_string()]);
        assert!(!filled.repair_exists);
        assert!(!filled.represents_nonzero_h1);
        assert_eq!(filled.schema(), "lggr.cochain.v1");

        let malformed = classify_cochain(&d0, &[1, 1], &[]);
        assert!(matches!(
            malformed,
            Err(LinearError::Length { name: "h", .. })
        ));
    }
}
