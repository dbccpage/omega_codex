// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__reducers__validation_series_truncate.rs bytes=1960 sha256=cfc628a94f6df751fc83407737798739e01dc11bb716d96bd506486a6f050386
use crate::obstruction_engine::operators::reducers::reducer_series_truncate::SeriesTruncateReducer;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SeriesTruncateAdmissibilityViolation {
    /// max_terms == 0 collapses all series to empty (terminal collapse).
    ZeroMaxTerms,
    /// max_terms >= input length produces degenerate identity (no reduction).
    MaxTermsExceedsLength { max_terms: usize, length: usize },
}

/// Explicit validator for SeriesTruncateReducer structural admissibility.
pub fn validate_series_truncate_structural_admissibility(
    op: &SeriesTruncateReducer,
    input_length: usize,
) -> Result<(), SeriesTruncateAdmissibilityViolation> {
    (op.max_terms > 0)
        .then_some(())
        .ok_or(SeriesTruncateAdmissibilityViolation::ZeroMaxTerms)?;

    (op.max_terms < input_length)
        .then_some(())
        .ok_or(SeriesTruncateAdmissibilityViolation::MaxTermsExceedsLength {
            max_terms: op.max_terms,
            length: input_length,
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_truncation_passes() {
        let op = SeriesTruncateReducer { max_terms: 3 };
        assert!(validate_series_truncate_structural_admissibility(&op, 5).is_ok());
    }

    #[test]
    fn rejects_zero_max_terms() {
        let op = SeriesTruncateReducer { max_terms: 0 };
        assert_eq!(
            validate_series_truncate_structural_admissibility(&op, 5),
            Err(SeriesTruncateAdmissibilityViolation::ZeroMaxTerms)
        );
    }

    #[test]
    fn rejects_max_terms_exceeding_length() {
        let op = SeriesTruncateReducer { max_terms: 10 };
        assert_eq!(
            validate_series_truncate_structural_admissibility(&op, 5),
            Err(SeriesTruncateAdmissibilityViolation::MaxTermsExceedsLength {
                max_terms: 10,
                length: 5,
            })
        );
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__reducers__validation_series_truncate.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__reducers__validation_series_truncate.rs bytes=1940 sha256=797c087005afe34cacf62d2d8d09345d9b6e12a53336e2826a8db9705419a2b9
use crate::operators::reducers::reducer_series_truncate::SeriesTruncateReducer;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SeriesTruncateAdmissibilityViolation {
    /// max_terms == 0 collapses all series to empty (terminal collapse).
    ZeroMaxTerms,
    /// max_terms >= input length produces degenerate identity (no reduction).
    MaxTermsExceedsLength { max_terms: usize, length: usize },
}

/// Explicit validator for SeriesTruncateReducer structural admissibility.
pub fn validate_series_truncate_structural_admissibility(
    op: &SeriesTruncateReducer,
    input_length: usize,
) -> Result<(), SeriesTruncateAdmissibilityViolation> {
    (op.max_terms > 0)
        .then_some(())
        .ok_or(SeriesTruncateAdmissibilityViolation::ZeroMaxTerms)?;

    (op.max_terms < input_length)
        .then_some(())
        .ok_or(SeriesTruncateAdmissibilityViolation::MaxTermsExceedsLength {
            max_terms: op.max_terms,
            length: input_length,
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_truncation_passes() {
        let op = SeriesTruncateReducer { max_terms: 3 };
        assert!(validate_series_truncate_structural_admissibility(&op, 5).is_ok());
    }

    #[test]
    fn rejects_zero_max_terms() {
        let op = SeriesTruncateReducer { max_terms: 0 };
        assert_eq!(
            validate_series_truncate_structural_admissibility(&op, 5),
            Err(SeriesTruncateAdmissibilityViolation::ZeroMaxTerms)
        );
    }

    #[test]
    fn rejects_max_terms_exceeding_length() {
        let op = SeriesTruncateReducer { max_terms: 10 };
        assert_eq!(
            validate_series_truncate_structural_admissibility(&op, 5),
            Err(SeriesTruncateAdmissibilityViolation::MaxTermsExceedsLength {
                max_terms: 10,
                length: 5,
            })
        );
    }
}
// --- end source: omega_engine_v0.0.1__validation__operators__reducers__validation_series_truncate.rs
