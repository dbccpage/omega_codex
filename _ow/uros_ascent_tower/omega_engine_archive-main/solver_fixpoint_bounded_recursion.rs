use std::rc::Rc;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum FixpointError {
    #[error("max iterations must be greater than zero")]
    InvalidBudget,
    #[error("iteration budget exceeded")]
    BudgetExceeded,
}

/// Bounded recursion helper for internal numerical or algebraic routines.
///
/// Enables recursive function definitions without explicit loops.
/// Provides termination by limiting recursion depth to `max_iterations`.
///
/// This helper does not define convergence, acceptance, search policy, or
/// descent law. Callers must keep those decisions in the appropriate evaluator,
/// policy, or orchestration layer.
///
/// # Contract
///
/// - `max_iterations == 0` → `Err(InvalidBudget)`
/// - depth ≥ `max_iterations` → `Err(BudgetExceeded)`
/// - `f` must call the recursive reference to continue, or return `Ok(R)` to terminate.
///
/// # Example: Bounded Factorial
///
/// ```rust
/// # use omega_core::obstruction_engine::solvers::solver_fixpoint_bounded_recursion::y_combinator_bounded;
/// let fact = y_combinator_bounded(
///     |f, (n, acc): (usize, u64)| {
///         if n == 0 { Ok(acc) } else { f((n - 1, acc * n as u64)) }
///     },
///     100,
/// );
/// assert_eq!(fact((5, 1)), Ok(120));
/// ```
///
/// # Example: Convergence Loop
///
/// ```rust
/// # use omega_core::obstruction_engine::solvers::solver_fixpoint_bounded_recursion::y_combinator_bounded;
/// let converge = y_combinator_bounded(
///     |step, (x, tol): (f64, f64)| {
///         let next = (x + 2.0 / x) / 2.0; // Newton's method for √2
///         if (next - x).abs() < tol { Ok(next) } else { step((next, tol)) }
///     },
///     1000,
/// );
/// let sqrt2 = converge((1.0, 1e-12)).unwrap();
/// assert!((sqrt2 - std::f64::consts::SQRT_2).abs() < 1e-10);
/// ```
pub fn y_combinator_bounded<F, A, R>(
    f: F,
    max_iterations: usize,
) -> impl Fn(A) -> Result<R, FixpointError>
where
    F: Fn(&dyn Fn(A) -> Result<R, FixpointError>, A) -> Result<R, FixpointError> + 'static,
    A: Copy + 'static,
    R: 'static,
{
    let f_rc = Rc::new(f);

    move |x| {
        if max_iterations == 0 {
            return Err(FixpointError::InvalidBudget);
        }

        fn inner<F, A, R>(f: &Rc<F>, x: A, depth: usize, max: usize) -> Result<R, FixpointError>
        where
            F: Fn(&dyn Fn(A) -> Result<R, FixpointError>, A) -> Result<R, FixpointError> + 'static,
            A: Copy + 'static,
            R: 'static,
        {
            if depth >= max {
                return Err(FixpointError::BudgetExceeded);
            }
            let f_ref = Rc::clone(f);
            f(&|y| inner(&f_ref, y, depth + 1, max), x)
        }

        inner(&f_rc, x, 0, max_iterations)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_fixpoint_stops_at_budget() {
        let recursive = y_combinator_bounded::<_, usize, usize>(|f, n| f(n + 1), 8);
        let err = recursive(0).unwrap_err();
        assert_eq!(err, FixpointError::BudgetExceeded);
    }

    #[test]
    fn zero_budget_returns_invalid() {
        let f = y_combinator_bounded(|_, _: ()| Ok::<(), _>(()), 0);
        assert_eq!(f(()).unwrap_err(), FixpointError::InvalidBudget);
    }

    #[test]
    fn bounded_factorial_computes_correctly() {
        let fact = y_combinator_bounded(
            |f, (n, acc): (usize, u64)| {
                if n == 0 {
                    Ok(acc)
                } else {
                    f((n - 1, acc * n as u64))
                }
            },
            100,
        );

        assert_eq!(fact((0, 1)), Ok(1));
        assert_eq!(fact((1, 1)), Ok(1));
        assert_eq!(fact((5, 1)), Ok(120));
        assert_eq!(fact((10, 1)), Ok(3_628_800));
    }

    #[test]
    fn factorial_exceeds_budget_at_depth() {
        let fact = y_combinator_bounded(
            |f, (n, acc): (usize, u64)| {
                if n == 0 {
                    Ok(acc)
                } else {
                    f((n - 1, acc.saturating_mul(n as u64)))
                }
            },
            10, // budget = 10, but 20! needs 20 recursive calls
        );

        assert!(fact((5, 1)).is_ok());
        assert_eq!(fact((20, 1)).unwrap_err(), FixpointError::BudgetExceeded);
    }

    #[test]
    fn newton_sqrt2_converges() {
        let converge = y_combinator_bounded(
            |step, (x, tol): (f64, f64)| {
                let next = (x + 2.0 / x) / 2.0;
                if (next - x).abs() < tol {
                    Ok(next)
                } else {
                    step((next, tol))
                }
            },
            1000,
        );

        let sqrt2 = converge((1.0, 1e-12)).unwrap();
        assert!((sqrt2 - std::f64::consts::SQRT_2).abs() < 1e-10);
    }
}
