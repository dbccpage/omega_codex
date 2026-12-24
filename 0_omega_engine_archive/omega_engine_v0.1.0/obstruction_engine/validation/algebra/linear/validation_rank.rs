// Validation: Rank — linear/validation_rank.rs
//
// Validates rank computation properties.

use nalgebra::DMatrix;
use crate::obstruction_engine::algebra::linear::rank::compute_rank;

// ─── Violation types ─────────────────────────────────────────

#[derive(Debug, Clone, PartialEq)]
pub enum RankViolation {
    GenericViolation(String),
}

// ─── Validators ──────────────────────────────────────────────

pub fn validate_rank_laws() -> Result<(), RankViolation> {
    let empty: DMatrix<f64> = DMatrix::zeros(0, 0);
    if compute_rank(&empty, 1e-10) != 0 {
        return Err(RankViolation::GenericViolation("Empty matrix rank not zero".into()));
    }
    
    let mut mat = DMatrix::from_diagonal_element(2, 2, 1.0);
    if compute_rank(&mat, 1e-10) != 2 {
        return Err(RankViolation::GenericViolation("Full rank matrix rank is deficient".into()));
    }
    
    mat[(1, 1)] = 0.0;
    if compute_rank(&mat, 1e-10) != 1 {
        return Err(RankViolation::GenericViolation("Deficient matrix rank is incorrect".into()));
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
