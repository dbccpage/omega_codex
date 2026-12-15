use std::collections::{HashMap, HashSet};

use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum AlgebraicLiftError {
    #[error("duplicate operation `{0}`")]
    DuplicateOperation(String),
    #[error("operation `{0}` arity does not match its input type count")]
    ArityInputTypeMismatch(String),
    #[error("identity `{identity}` references unknown operation `{operation}`")]
    UnknownOperation { identity: String, operation: String },
    #[error("identity `{identity}` uses operation `{operation}` with {got} arguments, expected {expected}")]
    ArityMismatch {
        identity: String,
        operation: String,
        expected: usize,
        got: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum AlgebraicType {
    Carrier(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Term {
    Var(String),
    Op(String, Vec<Term>),
}

impl Term {
    fn validate(
        &self,
        identity: &str,
        operations: &HashMap<&str, &OperationSignature>,
    ) -> Result<(), AlgebraicLiftError> {
        match self {
            Self::Var(_) => Ok(()),
            Self::Op(name, args) => {
                let operation = operations.get(name.as_str()).ok_or_else(|| {
                    AlgebraicLiftError::UnknownOperation {
                        identity: identity.to_string(),
                        operation: name.clone(),
                    }
                })?;
                let expected = operation.arity as usize;
                let got = args.len();
                if got != expected {
                    return Err(AlgebraicLiftError::ArityMismatch {
                        identity: identity.to_string(),
                        operation: name.clone(),
                        expected,
                        got,
                    });
                }
                args.iter()
                    .try_for_each(|term| term.validate(identity, operations))
            }
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AlgebraicLiftResult {
    pub structure_type: AlgebraicStructure,
    pub signature: Vec<OperationSignature>,
    pub identities: Vec<AlgebraicIdentity>,
}

impl Sealed for AlgebraicLiftResult {}
impl BaseType for AlgebraicLiftResult {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl AlgebraicLiftResult {
    pub fn new(
        structure_type: AlgebraicStructure,
        signature: Vec<OperationSignature>,
        identities: Vec<AlgebraicIdentity>,
    ) -> Result<Self, AlgebraicLiftError> {
        validate_signature(&signature)?;
        validate_identities(&signature, &identities)?;

        Ok(Self {
            structure_type,
            signature,
            identities,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum AlgebraicStructure {
    Magma,
    Semigroup,
    Monoid,
    Group,
    AbelianGroup,
    Ring,
    CommutativeRing,
    Field,
    Module,
    VectorSpace,
    Algebra,
    LieAlgebra,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OperationSignature {
    pub name: String,
    pub arity: u32,
    pub symbol: String,
    pub input_types: Vec<AlgebraicType>,
    pub output_type: AlgebraicType,
}

impl Sealed for OperationSignature {}
impl BaseType for OperationSignature {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AlgebraicIdentity {
    pub name: String,
    pub lhs: Term,
    pub rhs: Term,
}

fn validate_signature(signature: &[OperationSignature]) -> Result<(), AlgebraicLiftError> {
    let mut seen = HashSet::new();
    for operation in signature {
        if !seen.insert(operation.name.as_str()) {
            return Err(AlgebraicLiftError::DuplicateOperation(
                operation.name.clone(),
            ));
        }
        if operation.arity as usize != operation.input_types.len() {
            return Err(AlgebraicLiftError::ArityInputTypeMismatch(
                operation.name.clone(),
            ));
        }
    }
    Ok(())
}

fn validate_identities(
    signature: &[OperationSignature],
    identities: &[AlgebraicIdentity],
) -> Result<(), AlgebraicLiftError> {
    let operations = signature
        .iter()
        .map(|operation| (operation.name.as_str(), operation))
        .collect::<HashMap<_, _>>();

    for identity in identities {
        identity.lhs.validate(&identity.name, &operations)?;
        identity.rhs.validate(&identity.name, &operations)?;
    }

    Ok(())
}
