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
