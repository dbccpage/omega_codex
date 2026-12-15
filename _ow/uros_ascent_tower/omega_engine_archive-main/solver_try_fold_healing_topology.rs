/// Exact Phi descent certificate for a proposed topological fold.
///
/// This solver module only computes the numerical descent witness. Applying
/// candidates, rolling them back, or scheduling additional folds belongs to
/// search/evaluator orchestration.
#[derive(Debug, Clone, PartialEq)]
pub struct PhiDescentCertificate {
    pub phi_old: f64,
    pub phi_new: f64,
    pub eps: f64,
    pub delta_phi: f64,
    pub improvement_margin: f64,
}

pub struct TryFoldHealingTopology;

impl TryFoldHealingTopology {
    pub fn compute_descent_certificate(
        phi_old: f64,
        phi_new: f64,
        eps: f64,
    ) -> Result<PhiDescentCertificate, String> {
        if !phi_old.is_finite() || !phi_new.is_finite() || !eps.is_finite() {
            return Err("phi descent certificate received non-finite input".to_string());
        }
        if eps < 0.0 {
            return Err("phi descent tolerance must be non-negative".to_string());
        }

        let delta_phi = phi_old - phi_new;
        Ok(PhiDescentCertificate {
            phi_old,
            phi_new,
            eps,
            delta_phi,
            improvement_margin: delta_phi - eps,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn computes_exact_phi_margin() {
        let certificate =
            TryFoldHealingTopology::compute_descent_certificate(10.0, 7.5, 0.25).unwrap();

        assert_eq!(certificate.delta_phi, 2.5);
        assert_eq!(certificate.improvement_margin, 2.25);
    }

    #[test]
    fn rejects_nonfinite_phi_input() {
        let result = TryFoldHealingTopology::compute_descent_certificate(f64::NAN, 1.0, 0.0);
        assert!(result.is_err());
    }
}
