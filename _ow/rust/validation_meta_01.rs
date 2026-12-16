// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__metas__validation_meta_01.rs bytes=3037 sha256=8ad5ce1fd4e1c01d4b85105bd9302b7a829fa7693b5472ccafa6b74a1b60b7ba
// # Meta-01 Validation: Cycle Lift Structural Checks

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Meta01ValidationWitness;
impl ValidationWitness for Meta01ValidationWitness {
    fn property(&self) -> &'static str {
        "meta_01_structural_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Meta01ValidationViolation {
    EmptyCycle,
    CycleTooShort { length: usize },
    NonFiniteLiftScale,
    UnknownNodeIndex { index: usize, node_count: usize },
    DuplicateCycleIndex { index: usize },
    DuplicateNodeName,
    MissingSectionValue,
}

impl ValidationViolation for Meta01ValidationViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::EmptyCycle => "EMPTY_CYCLE",
            Self::CycleTooShort { .. } => "CYCLE_TOO_SHORT",
            Self::NonFiniteLiftScale => "NON_FINITE_LIFT_SCALE",
            Self::UnknownNodeIndex { .. } => "UNKNOWN_NODE_INDEX",
            Self::DuplicateCycleIndex { .. } => "DUPLICATE_CYCLE_INDEX",
            Self::DuplicateNodeName => "DUPLICATE_NODE_NAME",
            Self::MissingSectionValue => "MISSING_SECTION_VALUE",
        }
    }
}

pub fn validate_cycle_lift_spec(
    cycle_len: usize,
    lift_scale: f64,
    node_count: usize,
    cycle_indices: &[usize],
) -> Result<(), Meta01ValidationViolation> {
    (cycle_len > 0)
        .then_some(())
        .ok_or(Meta01ValidationViolation::EmptyCycle)?;
    (cycle_len >= 3)
        .then_some(())
        .ok_or(Meta01ValidationViolation::CycleTooShort { length: cycle_len })?;
    lift_scale
        .is_finite()
        .then_some(())
        .ok_or(Meta01ValidationViolation::NonFiniteLiftScale)?;

    cycle_indices.iter().try_for_each(|&idx| {
        (idx < node_count)
            .then_some(())
            .ok_or(Meta01ValidationViolation::UnknownNodeIndex {
                index: idx,
                node_count,
            })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_spec_passes() {
        assert!(validate_cycle_lift_spec(3, 1.0, 5, &[0, 1, 2]).is_ok());
    }

    #[test]
    fn empty_cycle_fails() {
        assert_eq!(
            validate_cycle_lift_spec(0, 1.0, 5, &[]),
            Err(Meta01ValidationViolation::EmptyCycle)
        );
    }

    #[test]
    fn short_cycle_fails() {
        assert!(matches!(
            validate_cycle_lift_spec(2, 1.0, 5, &[0, 1]),
            Err(Meta01ValidationViolation::CycleTooShort { .. })
        ));
    }

    #[test]
    fn non_finite_scale_fails() {
        assert_eq!(
            validate_cycle_lift_spec(3, f64::NAN, 5, &[0, 1, 2]),
            Err(Meta01ValidationViolation::NonFiniteLiftScale)
        );
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__metas__validation_meta_01.rs
// --- begin source: omega_engine_v0.0.1__validation__metas__validation_meta_01.rs bytes=2997 sha256=7ba3a455530102d4b35f6d7f539897615b075433f61645979c1193020ffcf52f
// # Meta-01 Validation: Cycle Lift Structural Checks

use crate::contracts::base_contracts::witness::ValidationWitness;
use crate::contracts::validation::violation::ValidationViolation;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Meta01ValidationWitness;
impl ValidationWitness for Meta01ValidationWitness {
    fn property(&self) -> &'static str {
        "meta_01_structural_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Meta01ValidationViolation {
    EmptyCycle,
    CycleTooShort { length: usize },
    NonFiniteLiftScale,
    UnknownNodeIndex { index: usize, node_count: usize },
    DuplicateCycleIndex { index: usize },
    DuplicateNodeName,
    MissingSectionValue,
}

impl ValidationViolation for Meta01ValidationViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::EmptyCycle => "EMPTY_CYCLE",
            Self::CycleTooShort { .. } => "CYCLE_TOO_SHORT",
            Self::NonFiniteLiftScale => "NON_FINITE_LIFT_SCALE",
            Self::UnknownNodeIndex { .. } => "UNKNOWN_NODE_INDEX",
            Self::DuplicateCycleIndex { .. } => "DUPLICATE_CYCLE_INDEX",
            Self::DuplicateNodeName => "DUPLICATE_NODE_NAME",
            Self::MissingSectionValue => "MISSING_SECTION_VALUE",
        }
    }
}

pub fn validate_cycle_lift_spec(
    cycle_len: usize,
    lift_scale: f64,
    node_count: usize,
    cycle_indices: &[usize],
) -> Result<(), Meta01ValidationViolation> {
    (cycle_len > 0)
        .then_some(())
        .ok_or(Meta01ValidationViolation::EmptyCycle)?;
    (cycle_len >= 3)
        .then_some(())
        .ok_or(Meta01ValidationViolation::CycleTooShort { length: cycle_len })?;
    lift_scale
        .is_finite()
        .then_some(())
        .ok_or(Meta01ValidationViolation::NonFiniteLiftScale)?;

    cycle_indices.iter().try_for_each(|&idx| {
        (idx < node_count)
            .then_some(())
            .ok_or(Meta01ValidationViolation::UnknownNodeIndex {
                index: idx,
                node_count,
            })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_spec_passes() {
        assert!(validate_cycle_lift_spec(3, 1.0, 5, &[0, 1, 2]).is_ok());
    }

    #[test]
    fn empty_cycle_fails() {
        assert_eq!(
            validate_cycle_lift_spec(0, 1.0, 5, &[]),
            Err(Meta01ValidationViolation::EmptyCycle)
        );
    }

    #[test]
    fn short_cycle_fails() {
        assert!(matches!(
            validate_cycle_lift_spec(2, 1.0, 5, &[0, 1]),
            Err(Meta01ValidationViolation::CycleTooShort { .. })
        ));
    }

    #[test]
    fn non_finite_scale_fails() {
        assert_eq!(
            validate_cycle_lift_spec(3, f64::NAN, 5, &[0, 1, 2]),
            Err(Meta01ValidationViolation::NonFiniteLiftScale)
        );
    }
}
// --- end source: omega_engine_v0.0.1__validation__metas__validation_meta_01.rs
