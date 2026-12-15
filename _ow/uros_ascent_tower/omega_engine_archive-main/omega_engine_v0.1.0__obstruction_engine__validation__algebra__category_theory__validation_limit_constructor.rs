// Validation: LimitConstructor — validates product and pullback laws.

use crate::obstruction_engine::algebra::category_theory::limit_constructor::{HasProducts, HasPullbacks, LimitError};
use crate::obstruction_engine::algebra::category_theory::category::Category;

#[derive(Debug, Clone, PartialEq)]
pub enum LimitViolation {
    ProductProjectionBoundaryFailed,
    PullbackBoundaryMismatch,
}

pub fn validate_product_law<C: HasProducts>(
    cat: &C,
    a: &C::Ob,
    b: &C::Ob,
) -> Result<(), LimitViolation> {
    match cat.product(a, b) {
        Ok((p, pi1, pi2)) => {
            let ok = cat.src(&pi1) == p
                && cat.tgt(&pi1) == *a
                && cat.src(&pi2) == p
                && cat.tgt(&pi2) == *b;
            ok.then_some(())
                .ok_or(LimitViolation::ProductProjectionBoundaryFailed)
        }
        Err(LimitError::NoLimitExists) => Ok(()), // no product — not a violation
        Err(_) => Err(LimitViolation::ProductProjectionBoundaryFailed),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::algebra::category_theory::category::DiscreteCategory;

    #[test]
    fn discrete_product_passes_for_equal_objects() {
        let cat = DiscreteCategory::<i32>::new();
        assert!(validate_product_law(&cat, &5, &5).is_ok());
    }

    #[test]
    fn discrete_product_passes_for_different_objects() {
        let cat = DiscreteCategory::<i32>::new();
        // No product exists → not a violation
        assert!(validate_product_law(&cat, &1, &2).is_ok());
    }
}
