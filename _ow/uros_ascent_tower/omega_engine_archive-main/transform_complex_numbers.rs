use crate::obstruction_engine::types::failure_transform::TransformFailure;
use crate::obstruction_engine::contracts::traits::operator::{OperatorIdentity, TransformOp};
use crate::obstruction_engine::algebra::scalars::complex::C64;

/// Computes the complex conjugate of a C64 BaseType.
/// Mapped natively as $S \to S$ ensuring symmetry preservation.
pub struct ComplexConjugateTransform;

impl OperatorIdentity for ComplexConjugateTransform {
    fn name(&self) -> &'static str {
        "transform_complex_conjugate"
    }
}

impl TransformOp<C64> for ComplexConjugateTransform {
    fn apply(&self, input: &C64) -> Result<C64, TransformFailure> {
        Ok(input.conj())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_complex_conjugate_is_involution() {
        let op = ComplexConjugateTransform;
        let c = C64::new(3.0, 4.0);
        let expected = C64::new(3.0, -4.0);

        let result1 = op.apply(&c).expect("Transform must not fail on valid C64");
        assert_eq!(result1, expected, "First conjugate failed");
        
        let result2 = op.apply(&result1).expect("Transform must not fail on valid C64");
        assert_eq!(result2, c, "Double conjugate failed to return original identity");
    }
}
