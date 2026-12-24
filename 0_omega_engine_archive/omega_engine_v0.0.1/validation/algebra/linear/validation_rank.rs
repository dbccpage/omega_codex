// Validation: Rank â€” linear/validation_rank.rs
//
// Validates rank computation properties.

use crate::algebra::linear::rank::compute_rank;
use nalgebra::DMatrix;

// â”€â”€â”€ Violation types â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

#[derive(Debug, Clone, PartialEq)]
pub enum RankViolation {
    GenericViolation(String),
}

// â”€â”€â”€ Validators â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

pub fn validate_rank_laws() -> Result<(), RankViolation> {
    let empty: DMatrix<f64> = DMatrix::zeros(0, 0);
    if compute_rank(&empty, 1e-10) != 0 {
        return Err(RankViolation::GenericViolation(
            "Empty matrix rank not zero".into(),
        ));
    }

    let mut mat = DMatrix::from_diagonal_element(2, 2, 1.0);
    if compute_rank(&mat, 1e-10) != 2 {
        return Err(RankViolation::GenericViolation(
            "Full rank matrix rank is deficient".into(),
        ));
    }

    mat[(1, 1)] = 0.0;
    if compute_rank(&mat, 1e-10) != 1 {
        return Err(RankViolation::GenericViolation(
            "Deficient matrix rank is incorrect".into(),
        ));
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rank_validation() {
        assert!(validate_rank_laws().is_ok());
    }
}
