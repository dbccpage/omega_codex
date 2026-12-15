// Analytic field over 64-bit IEEE floats.
// Not an exact field due to epsilon-tolerance zero predicates, but usable for numeric paths.

use super::ring::{AnalyticRing, Field, Ring, Semiring};
use crate::obstruction_engine::contracts::base_contracts::kinds::{
    BaseType, SchemaRef, ValidationViolation, ValidationWitness,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

impl Sealed for f64 {}

impl BaseType for f64 {
    fn schema() -> &'static SchemaRef {
        static SCHEMA: SchemaRef = SchemaRef("primitive_f64");
        &SCHEMA
    }

    fn validate(&self) -> Result<ValidationWitness, ValidationViolation> {
        self.is_finite()
            .then_some(ValidationWitness {
                validation_id: "V_PRIMITIVE_F64_BASETYPE",
            })
            .ok_or_else(|| ValidationViolation {
                message: "primitive f64 must be finite".into(),
            })
    }
}

impl Semiring for f64 {
    fn zero() -> Self {
        0.0
    }
    fn one() -> Self {
        1.0
    }
    fn add(&self, other: &Self) -> Self {
        *self + *other
    }
    fn mul(&self, other: &Self) -> Self {
        *self * *other
    }
    fn is_zero(&self) -> bool {
        self.abs() < Self::tolerance()
    }
}

impl Ring for f64 {
    fn neg(&self) -> Self {
        -*self
    }
}

impl Field for f64 {
    fn try_inv(&self) -> Option<Self> {
        if self.is_zero() {
            None
        } else {
            Some(1.0 / *self)
        }
    }
}

impl AnalyticRing for f64 {
    fn tolerance() -> f64 {
        1e-15
    }
    fn approx_eq(&self, other: &Self) -> bool {
        (*self - *other).abs() < Self::tolerance()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitive_f64_ops() {
        assert!((2.5f64.add(&1.5) - 4.0).abs() < 1e-15);
        assert!((2.5f64.mul(&2.0) - 5.0).abs() < 1e-15);
        assert!((-2.5f64.neg() - 2.5).abs() < 1e-15);
    }

    #[test]
    fn primitive_f64_inv() {
        assert!(0.0f64.try_inv().is_none());
        assert!(1e-20f64.try_inv().is_none());
        assert!((4.0f64.try_inv().unwrap() - 0.25).abs() < 1e-15);
    }

    #[test]
    fn primitive_f64_is_base_type() {
        assert_eq!(f64::schema().0, "primitive_f64");
        assert_eq!(
            1.25f64.validate().unwrap().validation_id,
            "V_PRIMITIVE_F64_BASETYPE"
        );
        assert!(f64::NAN.validate().is_err());
        assert!(f64::INFINITY.validate().is_err());
    }
}
