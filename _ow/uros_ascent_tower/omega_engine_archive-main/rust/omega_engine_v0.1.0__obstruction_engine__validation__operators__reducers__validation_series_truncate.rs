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
