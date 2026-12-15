// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_series_shift.rs bytes=1845 sha256=3e08cf8c713a8acfa75bfa7888b9e4f59348302dc20fd929dcc97e464ee691b4
use crate::obstruction_engine::operators::transforms::transform_series_shift::SeriesShiftTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SeriesShiftAdmissibilityViolation {
    /// Shift of 0 produces degenerate identity transform.
    ZeroShift,
    /// Shift exceeds or equals the input length — would produce empty output.
    ShiftExceedsLength { shift: usize, length: usize },
}

/// Explicit validator for SeriesShiftTransform structural admissibility.
pub fn validate_series_shift_structural_admissibility(
    op: &SeriesShiftTransform,
    input_length: usize,
) -> Result<(), SeriesShiftAdmissibilityViolation> {
    (op.shift > 0)
        .then_some(())
        .ok_or(SeriesShiftAdmissibilityViolation::ZeroShift)?;

    (op.shift < input_length)
        .then_some(())
        .ok_or(SeriesShiftAdmissibilityViolation::ShiftExceedsLength {
            shift: op.shift,
            length: input_length,
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_shift_passes() {
        let op = SeriesShiftTransform { shift: 2 };
        assert!(validate_series_shift_structural_admissibility(&op, 5).is_ok());
    }

    #[test]
    fn rejects_zero_shift() {
        let op = SeriesShiftTransform { shift: 0 };
        assert_eq!(
            validate_series_shift_structural_admissibility(&op, 5),
            Err(SeriesShiftAdmissibilityViolation::ZeroShift)
        );
    }

    #[test]
    fn rejects_shift_exceeding_length() {
        let op = SeriesShiftTransform { shift: 10 };
        assert_eq!(
            validate_series_shift_structural_admissibility(&op, 5),
            Err(SeriesShiftAdmissibilityViolation::ShiftExceedsLength {
                shift: 10,
                length: 5,
            })
        );
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_series_shift.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_series_shift.rs bytes=1830 sha256=30dee1ed5a7aeb0592348f2e7d80ce4b5967ee5459aa59e89a18633339f2dff4
use crate::operators::transforms::transform_series_shift::SeriesShiftTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SeriesShiftAdmissibilityViolation {
    /// Shift of 0 produces degenerate identity transform.
    ZeroShift,
    /// Shift exceeds or equals the input length â€” would produce empty output.
    ShiftExceedsLength { shift: usize, length: usize },
}

/// Explicit validator for SeriesShiftTransform structural admissibility.
pub fn validate_series_shift_structural_admissibility(
    op: &SeriesShiftTransform,
    input_length: usize,
) -> Result<(), SeriesShiftAdmissibilityViolation> {
    (op.shift > 0)
        .then_some(())
        .ok_or(SeriesShiftAdmissibilityViolation::ZeroShift)?;

    (op.shift < input_length)
        .then_some(())
        .ok_or(SeriesShiftAdmissibilityViolation::ShiftExceedsLength {
            shift: op.shift,
            length: input_length,
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_shift_passes() {
        let op = SeriesShiftTransform { shift: 2 };
        assert!(validate_series_shift_structural_admissibility(&op, 5).is_ok());
    }

    #[test]
    fn rejects_zero_shift() {
        let op = SeriesShiftTransform { shift: 0 };
        assert_eq!(
            validate_series_shift_structural_admissibility(&op, 5),
            Err(SeriesShiftAdmissibilityViolation::ZeroShift)
        );
    }

    #[test]
    fn rejects_shift_exceeding_length() {
        let op = SeriesShiftTransform { shift: 10 };
        assert_eq!(
            validate_series_shift_structural_admissibility(&op, 5),
            Err(SeriesShiftAdmissibilityViolation::ShiftExceedsLength {
                shift: 10,
                length: 5,
            })
        );
    }
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_series_shift.rs
