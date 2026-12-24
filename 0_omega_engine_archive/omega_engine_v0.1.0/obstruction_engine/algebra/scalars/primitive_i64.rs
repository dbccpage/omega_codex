// Exact computational ring over 64-bit signed integers.
// Matches machine arithmetic semantics.

use super::ring::{ExactRing, Ring, Semiring};
use crate::obstruction_engine::contracts::base_contracts::kinds::{
    BaseType, SchemaRef, ValidationViolation, ValidationWitness,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

impl Sealed for i64 {}

impl BaseType for i64 {
    fn schema() -> &'static SchemaRef {
        static SCHEMA: SchemaRef = SchemaRef("primitive_i64");
        &SCHEMA
    }

    fn validate(&self) -> Result<ValidationWitness, ValidationViolation> {
        Ok(ValidationWitness {
            validation_id: "V_PRIMITIVE_I64_BASETYPE",
        })
    }
}

impl Semiring for i64 {
    fn zero() -> Self {
        0
    }
    fn one() -> Self {
        1
    }
    fn add(&self, other: &Self) -> Self {
        *self + *other
    }
    fn mul(&self, other: &Self) -> Self {
        *self * *other
    }
    fn is_zero(&self) -> bool {
        *self == 0
    }
}

impl Ring for i64 {
    fn neg(&self) -> Self {
        -*self
    }
}

impl ExactRing for i64 {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitive_i64_ops() {
        assert_eq!(i64::zero(), 0);
        assert_eq!(i64::one(), 1);
        assert_eq!(5i64.add(&3), 8);
        assert_eq!(5i64.mul(&3), 15);
        assert_eq!(5i64.neg(), -5);
        assert_eq!(5i64.sub(&3), 2);
    }

    #[test]
    fn primitive_i64_is_base_type() {
        assert_eq!(i64::schema().0, "primitive_i64");
        assert_eq!(
            42i64.validate().unwrap().validation_id,
            "V_PRIMITIVE_I64_BASETYPE"
        );
    }
}
