// Primitive boolean algebra implementation over exact truth values.

use super::sat_logic::{BooleanAlgebra, BoundedLattice, Lattice};
use crate::obstruction_engine::contracts::base_contracts::kinds::{
    BaseType, SchemaRef, ValidationViolation, ValidationWitness,
};
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

impl Sealed for bool {}

impl BaseType for bool {
    fn schema() -> &'static SchemaRef {
        static SCHEMA: SchemaRef = SchemaRef("primitive_bool");
        &SCHEMA
    }

    fn validate(&self) -> Result<ValidationWitness, ValidationViolation> {
        Ok(ValidationWitness {
            validation_id: "V_PRIMITIVE_BOOL_BASETYPE",
        })
    }
}

impl Lattice for bool {
    fn meet(&self, other: &Self) -> Self {
        *self && *other
    }
    fn join(&self, other: &Self) -> Self {
        *self || *other
    }
}

impl BoundedLattice for bool {
    fn top() -> Self {
        true
    }
    fn bottom() -> Self {
        false
    }
}

impl BooleanAlgebra for bool {
    fn not(&self) -> Self {
        !*self
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitive_bool_ops() {
        assert_eq!(true.meet(&false), false);
        assert_eq!(true.join(&false), true);
        assert_eq!(true.not(), false);
        assert_eq!(bool::top(), true);
        assert_eq!(bool::bottom(), false);
    }

    #[test]
    fn primitive_bool_is_base_type() {
        assert_eq!(bool::schema().0, "primitive_bool");
        assert_eq!(
            true.validate().unwrap().validation_id,
            "V_PRIMITIVE_BOOL_BASETYPE"
        );
        assert_eq!(
            false.validate().unwrap().validation_id,
            "V_PRIMITIVE_BOOL_BASETYPE"
        );
    }
}
