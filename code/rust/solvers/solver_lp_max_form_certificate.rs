//! Generic exact max-form LP candidate verification, extracted from the Core
//! certifier at 1643e2d52. The result contains the computed objective values.
//!
//! Rational inputs retain the prior adapter's scalar assumptions; raw Ratio
//! encodings are not separately validated here. Shape checks precede arithmetic.

use linear_algebra::exact_field::matrix;
use num_rational::BigRational as Q;
use num_traits::Zero;

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum MaxFormLpError {
    #[error("the supplied pair violates dimensions or max-form feasibility")]
    Infeasible,
    #[error("the supplied pair has different primal and dual objectives")]
    DualityGap,
}

/// Check `x,y >= 0`, `A x <= b`, `A^T y >= c` and `c^T x = b^T y`.
/// Returns the two exact objective values after all checks pass.
pub fn verify_max_form_pair(
    primal: &[Q],
    dual: &[Q],
    a: &[Vec<Q>],
    b: &[Q],
    c: &[Q],
) -> Result<(Q, Q), MaxFormLpError> {
    let row_count = a.len();
    let column_count = primal.len();
    if b.len() != row_count
        || dual.len() != row_count
        || c.len() != column_count
        || a.iter().any(|row| row.len() != column_count)
    {
        return Err(MaxFormLpError::Infeasible);
    }
    let zero = Q::zero();
    if primal.iter().any(|value| value < &zero) || dual.iter().any(|value| value < &zero) {
        return Err(MaxFormLpError::Infeasible);
    }
    for (row, bound) in a.iter().zip(b) {
        let value = matrix::dot(row, primal).map_err(|_| MaxFormLpError::Infeasible)?;
        if value > *bound {
            return Err(MaxFormLpError::Infeasible);
        }
    }
    for (column, c_val) in c.iter().enumerate() {
        let coefficients: Vec<_> = a.iter().map(|row| row[column].clone()).collect();
        let transpose_value =
            matrix::dot(&coefficients, dual).map_err(|_| MaxFormLpError::Infeasible)?;
        if transpose_value < *c_val {
            return Err(MaxFormLpError::Infeasible);
        }
    }
    let primal_objective = matrix::dot(c, primal).map_err(|_| MaxFormLpError::Infeasible)?;
    let dual_objective = matrix::dot(b, dual).map_err(|_| MaxFormLpError::Infeasible)?;
    if primal_objective != dual_objective {
        return Err(MaxFormLpError::DualityGap);
    }
    Ok((primal_objective, dual_objective))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64) -> Q {
        Q::from_integer(n.into())
    }

    #[test]
    fn literal_integer_and_fractional_objectives() {
        assert_eq!(
            verify_max_form_pair(
                &[q(2), q(5)],
                &[q(3), q(2)],
                &[vec![q(1), q(0)], vec![q(0), q(1)]],
                &[q(2), q(5)],
                &[q(3), q(2)],
            ),
            Ok((q(16), q(16)))
        );
        assert_eq!(
            verify_max_form_pair(
                &[q(3) / q(2)],
                &[q(3) / q(4)],
                &[vec![q(2) / q(3)]],
                &[q(1)],
                &[q(1) / q(2)],
            ),
            Ok((q(3) / q(4), q(3) / q(4)))
        );
        let huge = Q::from_integer(num_bigint::BigInt::from(1u8) << 200usize);
        assert_eq!(
            verify_max_form_pair(
                &[huge.clone()],
                &[q(1)],
                &[vec![q(1)]],
                &[huge.clone()],
                &[q(1)],
            ),
            Ok((huge.clone(), huge))
        );
    }

    #[test]
    fn signed_coefficients_bounds_and_objectives_are_allowed() {
        assert_eq!(
            verify_max_form_pair(&[q(1)], &[q(1)], &[vec![q(-1)]], &[q(-1)], &[q(-1)],),
            Ok((q(-1), q(-1)))
        );
    }

    #[test]
    fn each_shape_family_refuses_before_scalar_arithmetic() {
        let x = [q(1)];
        let y = [q(1)];
        let a = [vec![q(1)]];
        let b = [q(1)];
        let c = [q(1)];
        assert_eq!(
            verify_max_form_pair(&x, &y, &a, &[], &c),
            Err(MaxFormLpError::Infeasible)
        );
        assert_eq!(
            verify_max_form_pair(&x, &[], &a, &b, &c),
            Err(MaxFormLpError::Infeasible)
        );
        assert_eq!(
            verify_max_form_pair(&x, &y, &a, &b, &[]),
            Err(MaxFormLpError::Infeasible)
        );
        assert_eq!(
            verify_max_form_pair(&x, &y, &[vec![]], &b, &c),
            Err(MaxFormLpError::Infeasible)
        );
        let invalid = Q::new_raw(1.into(), 0.into());
        assert_eq!(
            verify_max_form_pair(&[invalid], &y, &a, &b, &[]),
            Err(MaxFormLpError::Infeasible)
        );
    }

    #[test]
    fn negative_variables_and_ordered_feasibility_refusals() {
        assert_eq!(
            verify_max_form_pair(&[q(-1)], &[q(1)], &[vec![q(1)]], &[q(1)], &[q(1)],),
            Err(MaxFormLpError::Infeasible)
        );
        let invalid = Q::new_raw(1.into(), 0.into());
        assert_eq!(
            verify_max_form_pair(
                &[q(0)],
                &[q(-1)],
                &[vec![invalid.clone()]],
                &[q(0)],
                &[q(0)],
            ),
            Err(MaxFormLpError::Infeasible)
        );
        // The first violated row precedes the later invalid coefficient.
        assert_eq!(
            verify_max_form_pair(
                &[q(2)],
                &[q(0), q(0)],
                &[vec![q(1)], vec![invalid.clone()]],
                &[q(1), q(0)],
                &[q(1)],
            ),
            Err(MaxFormLpError::Infeasible)
        );
        // The first violated dual column precedes later invalid objective data.
        assert_eq!(
            verify_max_form_pair(
                &[q(0), q(0)],
                &[q(0)],
                &[vec![q(0), q(0)]],
                &[q(0)],
                &[q(1), invalid],
            ),
            Err(MaxFormLpError::Infeasible)
        );
    }

    #[test]
    fn feasible_pair_with_a_gap_has_a_distinct_refusal() {
        assert_eq!(
            verify_max_form_pair(&[q(1)], &[q(2)], &[vec![q(1)]], &[q(1)], &[q(1)],),
            Err(MaxFormLpError::DualityGap)
        );
        assert_eq!(
            verify_max_form_pair(&[q(0)], &[q(0)], &[vec![q(1)]], &[q(1)], &[q(-1)],),
            Ok((q(0), q(0)))
        );
    }

    #[test]
    fn empty_zero_row_and_zero_column_problems() {
        assert_eq!(
            verify_max_form_pair(&[], &[], &[], &[], &[]),
            Ok((q(0), q(0)))
        );
        assert_eq!(
            verify_max_form_pair(&[q(0)], &[], &[], &[], &[q(-1)]),
            Ok((q(0), q(0)))
        );
        assert_eq!(
            verify_max_form_pair(&[q(0)], &[], &[], &[], &[q(1)]),
            Err(MaxFormLpError::Infeasible)
        );
        assert_eq!(
            verify_max_form_pair(&[q(1)], &[], &[], &[], &[q(-1)]),
            Err(MaxFormLpError::DualityGap)
        );
        assert_eq!(
            verify_max_form_pair(&[], &[q(0)], &[vec![]], &[q(2)], &[]),
            Ok((q(0), q(0)))
        );
        assert_eq!(
            verify_max_form_pair(&[], &[q(0)], &[vec![]], &[q(-1)], &[]),
            Err(MaxFormLpError::Infeasible)
        );
    }
}
