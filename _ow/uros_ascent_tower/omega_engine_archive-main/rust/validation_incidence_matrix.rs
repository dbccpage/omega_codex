// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_incidence_matrix.rs bytes=3849 sha256=00926606d303e10e7a829d02aeb4cb457b741f1ad657e2753654ab23007f277a
use nalgebra::DMatrix;
use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IncidenceMatrixValidityWitness {
    pub num_rows: usize,
    pub num_cols: usize,
}

impl ValidationWitness for IncidenceMatrixValidityWitness {
    fn property(&self) -> &'static str {
        "incidence_matrix_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum IncidenceMatrixValidityViolation {
    RowCountMismatch,
    ColumnCountMismatch,
    InvalidEntry { row: usize, col: usize, value: f64 },
    InvalidRowStructure { row: usize, sum: f64 },
}

impl ValidationViolation for IncidenceMatrixValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::RowCountMismatch => "ROW_COUNT_MISMATCH",
            Self::ColumnCountMismatch => "COLUMN_COUNT_MISMATCH",
            Self::InvalidEntry { .. } => "INVALID_ENTRY",
            Self::InvalidRowStructure { .. } => "INVALID_ROW_STRUCTURE",
        }
    }
}

pub struct IncidenceMatrixValidator;

impl Validator<DMatrix<f64>> for IncidenceMatrixValidator {
    type Witness = IncidenceMatrixValidityWitness;
    type Violation = IncidenceMatrixValidityViolation;

    const VALIDATOR_ID: &'static str = "V_INCIDENCE_MATRIX_001";
    const SUBJECT_TYPE: &'static str = "DMatrix<f64>";
    const PROPERTY: &'static str = "incidence_matrix_validity";

    fn validate(matrix: &DMatrix<f64>) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut violations = Vec::new();

        for row in 0..matrix.nrows() {
            let mut sum = 0.0;
            let mut has_boundary = false;
            for col in 0..matrix.ncols() {
                let val = matrix[(row, col)];
                if val.abs() > 1e-10 {
                    if (val - 1.0).abs() > 1e-10 && (val + 1.0).abs() > 1e-10 {
                        violations.push(IncidenceMatrixValidityViolation::InvalidEntry {
                            row,
                            col,
                            value: val,
                        });
                    }
                    sum += val;
                    has_boundary = true;
                }
            }
            if has_boundary && sum.abs() > 1e-10 {
                violations.push(IncidenceMatrixValidityViolation::InvalidRowStructure { row, sum });
            }
        }

        if violations.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(IncidenceMatrixValidityWitness {
                    num_rows: matrix.nrows(),
                    num_cols: matrix.ncols(),
                }),
            }
        } else {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Invalid,
                payload: ValidationWitnessOrViolationSet::Violations(violations),
            }
        }
    }
}

crate::submit_validator!(IncidenceMatrixValidator, DMatrix<f64>);
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_incidence_matrix.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_incidence_matrix.rs bytes=3740 sha256=addd794a5d6a80b07a3ba88f9b5b9b29087d9b0234542e4a50960e14444b909c
use nalgebra::DMatrix;
use serde::{Deserialize, Serialize};

use crate::contracts::base_contracts::witness::ValidationWitness;
use crate::contracts::validation::artifact::{ValidationArtifact, ValidationWitnessOrViolationSet};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;
use crate::contracts::validation::violation::ValidationViolation;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IncidenceMatrixValidityWitness {
    pub num_rows: usize,
    pub num_cols: usize,
}

impl ValidationWitness for IncidenceMatrixValidityWitness {
    fn property(&self) -> &'static str {
        "incidence_matrix_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum IncidenceMatrixValidityViolation {
    RowCountMismatch,
    ColumnCountMismatch,
    InvalidEntry { row: usize, col: usize, value: f64 },
    InvalidRowStructure { row: usize, sum: f64 },
}

impl ValidationViolation for IncidenceMatrixValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::RowCountMismatch => "ROW_COUNT_MISMATCH",
            Self::ColumnCountMismatch => "COLUMN_COUNT_MISMATCH",
            Self::InvalidEntry { .. } => "INVALID_ENTRY",
            Self::InvalidRowStructure { .. } => "INVALID_ROW_STRUCTURE",
        }
    }
}

pub struct IncidenceMatrixValidator;

impl Validator<DMatrix<f64>> for IncidenceMatrixValidator {
    type Witness = IncidenceMatrixValidityWitness;
    type Violation = IncidenceMatrixValidityViolation;

    const VALIDATOR_ID: &'static str = "V_INCIDENCE_MATRIX_001";
    const SUBJECT_TYPE: &'static str = "DMatrix<f64>";
    const PROPERTY: &'static str = "incidence_matrix_validity";

    fn validate(matrix: &DMatrix<f64>) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut violations = Vec::new();

        for row in 0..matrix.nrows() {
            let mut sum = 0.0;
            let mut has_boundary = false;
            for col in 0..matrix.ncols() {
                let val = matrix[(row, col)];
                if val.abs() > 1e-10 {
                    if (val - 1.0).abs() > 1e-10 && (val + 1.0).abs() > 1e-10 {
                        violations.push(IncidenceMatrixValidityViolation::InvalidEntry {
                            row,
                            col,
                            value: val,
                        });
                    }
                    sum += val;
                    has_boundary = true;
                }
            }
            if has_boundary && sum.abs() > 1e-10 {
                violations.push(IncidenceMatrixValidityViolation::InvalidRowStructure { row, sum });
            }
        }

        if violations.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(IncidenceMatrixValidityWitness {
                    num_rows: matrix.nrows(),
                    num_cols: matrix.ncols(),
                }),
            }
        } else {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Invalid,
                payload: ValidationWitnessOrViolationSet::Violations(violations),
            }
        }
    }
}

crate::submit_validator!(IncidenceMatrixValidator, DMatrix<f64>);
// --- end source: omega_engine_v0.0.1__validation__types__validation_incidence_matrix.rs
