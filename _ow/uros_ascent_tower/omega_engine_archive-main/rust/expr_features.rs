//! Analysis: Expression Features — expr_features.rs
//!
//! Taxonomy:
//! - FEAT_LINEAR: Addition or subtraction (linear offsets)
//! - FEAT_MULTIPLICATIVE: Multiplication
//! - FEAT_DIGIT: Positional digit manipulations
//! - FEAT_NONLINEAR: Any operation that fractures the linearity of representation
//! - FEAT_SIGN_SENSITIVE: Operations that explicitly depend on sign polarity (like Abs)

use crate::obstruction_engine::types::expr::Expr;
use crate::obstruction_engine::types::operator_signature::{
    FEAT_DIGIT, FEAT_LINEAR, FEAT_MULTIPLICATIVE, FEAT_NONLINEAR, FEAT_SIGN_SENSITIVE,
};

pub fn extract_features(expr: &Expr) -> u64 {
    let mut flags = 0;
    match expr {
        Expr::Add(left, right) | Expr::Sub(left, right) => {
            flags |= FEAT_LINEAR;
            flags |= extract_features(left) | extract_features(right);
        }
        Expr::Mul(left, right) => {
            flags |= FEAT_MULTIPLICATIVE;
            flags |= extract_features(left) | extract_features(right);
        }
        Expr::DigitSum(inner) | Expr::DigitRev(inner) => {
            flags |= FEAT_DIGIT;
            flags |= extract_features(inner);
        }
        Expr::DigitZipAdd(left, right) | Expr::DigitZipDiff(left, right) => {
            flags |= FEAT_DIGIT;
            flags |= extract_features(left) | extract_features(right);
        }
        Expr::Abs(inner) => {
            flags |= FEAT_NONLINEAR | FEAT_SIGN_SENSITIVE;
            flags |= extract_features(inner);
        }
        Expr::Greater(left, right) => {
            flags |= FEAT_NONLINEAR | FEAT_SIGN_SENSITIVE;
            flags |= extract_features(left) | extract_features(right);
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            flags |= FEAT_NONLINEAR;
            flags |= extract_features(cond)
                | extract_features(then_branch)
                | extract_features(else_branch);
        }
        Expr::Const(_) | Expr::Input(_) => {}
    }
    flags
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_feature_flags_do_not_overlap() {
        let all_features = [
            FEAT_LINEAR,
            FEAT_MULTIPLICATIVE,
            FEAT_DIGIT,
            FEAT_NONLINEAR,
            FEAT_SIGN_SENSITIVE,
        ];

        let mut seen = 0;
        for feat in all_features {
            assert_eq!(seen & feat, 0, "Feature flags must not overlap");
            seen |= feat;
        }
    }

    #[test]
    fn test_extract_features() {
        let e_const = Expr::Const(5.0);
        assert_eq!(extract_features(&e_const), 0);

        let e_input = Expr::Input(0);
        assert_eq!(extract_features(&e_input), 0);

        let e_add = Expr::Add(Box::new(e_const.clone()), Box::new(e_input.clone()));
        assert_eq!(extract_features(&e_add), FEAT_LINEAR);

        let e_mul = Expr::Mul(Box::new(e_const.clone()), Box::new(e_add.clone()));
        assert_eq!(extract_features(&e_mul), FEAT_MULTIPLICATIVE | FEAT_LINEAR);

        let e_abs = Expr::Abs(Box::new(e_mul.clone()));
        assert_eq!(
            extract_features(&e_abs),
            FEAT_NONLINEAR | FEAT_SIGN_SENSITIVE | FEAT_MULTIPLICATIVE | FEAT_LINEAR
        );

        let e_digit = Expr::DigitSum(Box::new(e_abs.clone()));
        assert_eq!(
            extract_features(&e_digit),
            FEAT_DIGIT | FEAT_NONLINEAR | FEAT_SIGN_SENSITIVE | FEAT_MULTIPLICATIVE | FEAT_LINEAR
        );

        let e_greater = Expr::Greater(Box::new(e_const.clone()), Box::new(e_input.clone()));
        assert_eq!(
            extract_features(&e_greater),
            FEAT_NONLINEAR | FEAT_SIGN_SENSITIVE
        );

        let e_if = Expr::If {
            cond: Box::new(e_greater),
            then_branch: Box::new(e_add),
            else_branch: Box::new(Expr::DigitRev(Box::new(e_input))),
        };
        assert_eq!(
            extract_features(&e_if),
            FEAT_NONLINEAR | FEAT_SIGN_SENSITIVE | FEAT_LINEAR | FEAT_DIGIT
        );
    }
}
