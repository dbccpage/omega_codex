// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_primitive_scalars.rs bytes=4799 sha256=1e49485dd87a855174909ea98eeaeb0025cf2d6c0113bdb8731c21d9cbb7ee87
use serde::{Deserialize, Serialize};

use crate::obstruction_engine::algebra::scalars::primitive_zn::Zn;
use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::artifact::ValidationArtifact;
use crate::obstruction_engine::contracts::validation::validator::Validator;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PrimitiveScalarWitness {
    pub type_name: &'static str,
}

impl ValidationWitness for PrimitiveScalarWitness {
    fn property(&self) -> &'static str {
        "primitive_scalar_basetype"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum PrimitiveScalarViolation {
    NonFiniteF64,
    InvalidZnRepresentative,
}

impl ValidationViolation for PrimitiveScalarViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NonFiniteF64 => "NON_FINITE_F64",
            Self::InvalidZnRepresentative => "INVALID_ZN_REPRESENTATIVE",
        }
    }
}

pub struct BoolPrimitiveValidator;
impl Validator<bool> for BoolPrimitiveValidator {
    type Witness = PrimitiveScalarWitness;
    type Violation = PrimitiveScalarViolation;
    const VALIDATOR_ID: &'static str = "V_PRIMITIVE_BOOL_001";
    const SUBJECT_TYPE: &'static str = "bool";
    const PROPERTY: &'static str = "primitive_scalar_basetype";

    fn validate(_: &bool) -> ValidationArtifact<Self::Witness, Self::Violation> {
        ValidationArtifact::pass(
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            PrimitiveScalarWitness { type_name: "bool" },
        )
    }
}

pub struct F64PrimitiveValidator;
impl Validator<f64> for F64PrimitiveValidator {
    type Witness = PrimitiveScalarWitness;
    type Violation = PrimitiveScalarViolation;
    const VALIDATOR_ID: &'static str = "V_PRIMITIVE_F64_001";
    const SUBJECT_TYPE: &'static str = "f64";
    const PROPERTY: &'static str = "primitive_scalar_basetype";

    fn validate(subject: &f64) -> ValidationArtifact<Self::Witness, Self::Violation> {
        if subject.is_finite() {
            ValidationArtifact::pass(
                Self::VALIDATOR_ID,
                Self::SUBJECT_TYPE,
                Self::PROPERTY,
                PrimitiveScalarWitness { type_name: "f64" },
            )
        } else {
            ValidationArtifact::fail(
                Self::VALIDATOR_ID,
                Self::SUBJECT_TYPE,
                Self::PROPERTY,
                vec![PrimitiveScalarViolation::NonFiniteF64],
            )
        }
    }
}

pub struct I64PrimitiveValidator;
impl Validator<i64> for I64PrimitiveValidator {
    type Witness = PrimitiveScalarWitness;
    type Violation = PrimitiveScalarViolation;
    const VALIDATOR_ID: &'static str = "V_PRIMITIVE_I64_001";
    const SUBJECT_TYPE: &'static str = "i64";
    const PROPERTY: &'static str = "primitive_scalar_basetype";

    fn validate(_: &i64) -> ValidationArtifact<Self::Witness, Self::Violation> {
        ValidationArtifact::pass(
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            PrimitiveScalarWitness { type_name: "i64" },
        )
    }
}

pub fn validate_zn<const N: u64>(
    value: &Zn<N>,
) -> ValidationArtifact<PrimitiveScalarWitness, PrimitiveScalarViolation> {
    if N > 0 && value.val() < N {
        ValidationArtifact::pass(
            "V_PRIMITIVE_ZN_001",
            "Zn<N>",
            "primitive_scalar_basetype",
            PrimitiveScalarWitness { type_name: "Zn<N>" },
        )
    } else {
        ValidationArtifact::fail(
            "V_PRIMITIVE_ZN_001",
            "Zn<N>",
            "primitive_scalar_basetype",
            vec![PrimitiveScalarViolation::InvalidZnRepresentative],
        )
    }
}

crate::submit_validator!(BoolPrimitiveValidator, bool);
crate::submit_validator!(F64PrimitiveValidator, f64);
crate::submit_validator!(I64PrimitiveValidator, i64);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitive_validators_accept_valid_values() {
        assert!(BoolPrimitiveValidator::validate(&true).is_valid());
        assert!(F64PrimitiveValidator::validate(&1.0).is_valid());
        assert!(I64PrimitiveValidator::validate(&-7).is_valid());
        assert!(validate_zn(&Zn::<5>::new(12)).is_valid());
    }

    #[test]
    fn primitive_f64_rejects_non_finite_values() {
        assert!(!F64PrimitiveValidator::validate(&f64::NAN).is_valid());
        assert!(!F64PrimitiveValidator::validate(&f64::INFINITY).is_valid());
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_primitive_scalars.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_primitive_scalars.rs bytes=4699 sha256=ba2db039c3ddbb9b5bec2af03184a22db22a39b403581b9b06a182adc549744a
use serde::{Deserialize, Serialize};

use crate::algebra::scalars::primitive_zn::Zn;
use crate::contracts::base_contracts::witness::ValidationWitness;
use crate::contracts::validation::artifact::ValidationArtifact;
use crate::contracts::validation::validator::Validator;
use crate::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PrimitiveScalarWitness {
    pub type_name: &'static str,
}

impl ValidationWitness for PrimitiveScalarWitness {
    fn property(&self) -> &'static str {
        "primitive_scalar_basetype"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum PrimitiveScalarViolation {
    NonFiniteF64,
    InvalidZnRepresentative,
}

impl ValidationViolation for PrimitiveScalarViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NonFiniteF64 => "NON_FINITE_F64",
            Self::InvalidZnRepresentative => "INVALID_ZN_REPRESENTATIVE",
        }
    }
}

pub struct BoolPrimitiveValidator;
impl Validator<bool> for BoolPrimitiveValidator {
    type Witness = PrimitiveScalarWitness;
    type Violation = PrimitiveScalarViolation;
    const VALIDATOR_ID: &'static str = "V_PRIMITIVE_BOOL_001";
    const SUBJECT_TYPE: &'static str = "bool";
    const PROPERTY: &'static str = "primitive_scalar_basetype";

    fn validate(_: &bool) -> ValidationArtifact<Self::Witness, Self::Violation> {
        ValidationArtifact::pass(
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            PrimitiveScalarWitness { type_name: "bool" },
        )
    }
}

pub struct F64PrimitiveValidator;
impl Validator<f64> for F64PrimitiveValidator {
    type Witness = PrimitiveScalarWitness;
    type Violation = PrimitiveScalarViolation;
    const VALIDATOR_ID: &'static str = "V_PRIMITIVE_F64_001";
    const SUBJECT_TYPE: &'static str = "f64";
    const PROPERTY: &'static str = "primitive_scalar_basetype";

    fn validate(subject: &f64) -> ValidationArtifact<Self::Witness, Self::Violation> {
        if subject.is_finite() {
            ValidationArtifact::pass(
                Self::VALIDATOR_ID,
                Self::SUBJECT_TYPE,
                Self::PROPERTY,
                PrimitiveScalarWitness { type_name: "f64" },
            )
        } else {
            ValidationArtifact::fail(
                Self::VALIDATOR_ID,
                Self::SUBJECT_TYPE,
                Self::PROPERTY,
                vec![PrimitiveScalarViolation::NonFiniteF64],
            )
        }
    }
}

pub struct I64PrimitiveValidator;
impl Validator<i64> for I64PrimitiveValidator {
    type Witness = PrimitiveScalarWitness;
    type Violation = PrimitiveScalarViolation;
    const VALIDATOR_ID: &'static str = "V_PRIMITIVE_I64_001";
    const SUBJECT_TYPE: &'static str = "i64";
    const PROPERTY: &'static str = "primitive_scalar_basetype";

    fn validate(_: &i64) -> ValidationArtifact<Self::Witness, Self::Violation> {
        ValidationArtifact::pass(
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            PrimitiveScalarWitness { type_name: "i64" },
        )
    }
}

pub fn validate_zn<const N: u64>(
    value: &Zn<N>,
) -> ValidationArtifact<PrimitiveScalarWitness, PrimitiveScalarViolation> {
    if N > 0 && value.val() < N {
        ValidationArtifact::pass(
            "V_PRIMITIVE_ZN_001",
            "Zn<N>",
            "primitive_scalar_basetype",
            PrimitiveScalarWitness { type_name: "Zn<N>" },
        )
    } else {
        ValidationArtifact::fail(
            "V_PRIMITIVE_ZN_001",
            "Zn<N>",
            "primitive_scalar_basetype",
            vec![PrimitiveScalarViolation::InvalidZnRepresentative],
        )
    }
}

crate::submit_validator!(BoolPrimitiveValidator, bool);
crate::submit_validator!(F64PrimitiveValidator, f64);
crate::submit_validator!(I64PrimitiveValidator, i64);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitive_validators_accept_valid_values() {
        assert!(BoolPrimitiveValidator::validate(&true).is_valid());
        assert!(F64PrimitiveValidator::validate(&1.0).is_valid());
        assert!(I64PrimitiveValidator::validate(&-7).is_valid());
        assert!(validate_zn(&Zn::<5>::new(12)).is_valid());
    }

    #[test]
    fn primitive_f64_rejects_non_finite_values() {
        assert!(!F64PrimitiveValidator::validate(&f64::NAN).is_valid());
        assert!(!F64PrimitiveValidator::validate(&f64::INFINITY).is_valid());
    }
}
// --- end source: omega_engine_v0.0.1__validation__types__validation_primitive_scalars.rs
