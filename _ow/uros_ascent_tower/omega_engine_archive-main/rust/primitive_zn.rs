// Exact compile-time Modulo Group Z_n.

use super::group::Group;
use crate::obstruction_engine::contracts::base_contracts::kinds::{
    BaseType, SchemaRef, ValidationViolation, ValidationWitness,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Zn<const N: u64>(u64);

impl<const N: u64> Sealed for Zn<N> {}

impl<const N: u64> BaseType for Zn<N> {
    fn schema() -> &'static SchemaRef {
        static SCHEMA: SchemaRef = SchemaRef("primitive_zn");
        &SCHEMA
    }

    fn validate(&self) -> Result<ValidationWitness, ValidationViolation> {
        (N > 0 && self.0 < N)
            .then_some(ValidationWitness {
                validation_id: "V_PRIMITIVE_ZN_BASETYPE",
            })
            .ok_or_else(|| ValidationViolation {
                message: "Zn element must have positive modulus and canonical representative"
                    .into(),
            })
    }
}

impl<const N: u64> Zn<N> {
    pub const fn new(val: u64) -> Self {
        assert!(N > 0, "Zn modulus must be > 0");
        Self(val % N)
    }

    pub fn val(&self) -> u64 {
        self.0
    }
}

impl<const N: u64> Group for Zn<N> {
    fn identity() -> Self {
        Self::new(0)
    }

    fn op(&self, other: &Self) -> Self {
        Self::new(self.0 + other.0)
    }

    fn inv(&self) -> Self {
        if self.0 == 0 {
            Self::new(0)
        } else {
            Self::new(N - self.0)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_zn_group() {
        let a = Zn::<5>::new(3);
        let b = Zn::<5>::new(4);

        let sum = a.op(&b);
        assert_eq!(sum.val(), 2);

        let inv_a = a.inv();
        assert_eq!(inv_a.val(), 2);

        let id = a.op(&inv_a);
        assert_eq!(id, Zn::<5>::identity());
    }

    #[test]
    fn primitive_zn_is_base_type() {
        let a = Zn::<7>::new(10);
        assert_eq!(Zn::<7>::schema().0, "primitive_zn");
        assert_eq!(
            a.validate().unwrap().validation_id,
            "V_PRIMITIVE_ZN_BASETYPE"
        );
        assert_eq!(a.val(), 3);
    }
}
