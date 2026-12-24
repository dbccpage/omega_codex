// Validation: DSL Signatures (Functors) â€” validation/algebra/dsl/validation_dsl_signatures.rs
//
// Exposes explicit struct types tying runtime states to `ALG_DSL_002` laws.

use crate::contracts::base_contracts::witness::ValidationWitness;
use crate::contracts::validation::violation::ValidationViolation;
use serde::{Deserialize, Serialize};

/// Witness proving a Signature structure obeyed categorical Functor laws over mapping.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DslSignatureWitness {
    pub functor_identity_preserved: bool,
    pub functor_composition_preserved: bool,
}

impl ValidationWitness for DslSignatureWitness {
    fn property(&self) -> &'static str {
        "dsl_signature_functor"
    }
}

/// Violations representing broken functor mapping contracts.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum DslSignatureViolation {
    IdentityLawFailed,
    CompositionLawFailed,
}

impl ValidationViolation for DslSignatureViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::IdentityLawFailed => "IDENTITY_LAW_FAILED",
            Self::CompositionLawFailed => "COMPOSITION_LAW_FAILED",
        }
    }
}

// â”€â”€â”€ Validator â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

/// Validates a DSL Signature witness for functor law compliance.
pub fn validate_dsl_signatures(witness: &DslSignatureWitness) -> Result<(), DslSignatureViolation> {
    if !witness.functor_identity_preserved {
        return Err(DslSignatureViolation::IdentityLawFailed);
    }
    if !witness.functor_composition_preserved {
        return Err(DslSignatureViolation::CompositionLawFailed);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_compliance_passes() {
        let w = DslSignatureWitness {
            functor_identity_preserved: true,
            functor_composition_preserved: true,
        };
        validate_dsl_signatures(&w).expect("should pass");
    }

    #[test]
    fn identity_law_failure() {
        let w = DslSignatureWitness {
            functor_identity_preserved: false,
            functor_composition_preserved: true,
        };
        let err = validate_dsl_signatures(&w).unwrap_err();
        assert_eq!(err, DslSignatureViolation::IdentityLawFailed);
    }

    #[test]
    fn composition_law_failure() {
        let w = DslSignatureWitness {
            functor_identity_preserved: true,
            functor_composition_preserved: false,
        };
        let err = validate_dsl_signatures(&w).unwrap_err();
        assert_eq!(err, DslSignatureViolation::CompositionLawFailed);
    }
}
