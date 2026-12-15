

pub struct DiscreteDynamics;

impl DiscreteDynamics {
    pub fn exponential_contraction_discrete(
        initial_discrete_divergence: usize,
        markov_step: usize,
        contraction_rate: f64,
    ) -> f64 {
        let initial_val = initial_discrete_divergence as f64;

        initial_val * (-contraction_rate * markov_step as f64).exp()
    }

    pub fn is_structurally_obstructed(
        continuous_energy_gap: f64,
        discrete_lattice_obstruction: f64,
    ) -> bool {
        discrete_lattice_obstruction > continuous_energy_gap
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exponential_contraction_at_step_zero() {
        let result = DiscreteDynamics::exponential_contraction_discrete(10, 0, 0.5);
        assert!(
            (result - 10.0).abs() < 1e-10,
            "At step 0, divergence should remain unchanged"
        );
    }

    #[test]
    fn test_exponential_contraction_decays() {
        let step0 = DiscreteDynamics::exponential_contraction_discrete(100, 0, 0.1);
        let step5 = DiscreteDynamics::exponential_contraction_discrete(100, 5, 0.1);
        let step10 = DiscreteDynamics::exponential_contraction_discrete(100, 10, 0.1);
        assert!(step5 < step0, "Divergence should decay over steps");
        assert!(step10 < step5, "Divergence should continue decaying");
        assert!(step10 > 0.0, "Divergence should remain positive");
    }

    #[test]
    fn test_exponential_contraction_rate_sensitivity() {
        let slow = DiscreteDynamics::exponential_contraction_discrete(100, 5, 0.1);
        let fast = DiscreteDynamics::exponential_contraction_discrete(100, 5, 1.0);
        assert!(
            fast < slow,
            "Higher contraction rate should produce faster decay"
        );
    }

    #[test]
    fn test_is_structurally_obstructed_true() {
        assert!(DiscreteDynamics::is_structurally_obstructed(0.5, 1.0));
    }

    #[test]
    fn test_is_structurally_obstructed_false() {
        assert!(!DiscreteDynamics::is_structurally_obstructed(1.0, 0.5));
    }

    #[test]
    fn test_is_structurally_obstructed_equal_boundary() {
        assert!(
            !DiscreteDynamics::is_structurally_obstructed(1.0, 1.0),
            "Equal values should not be obstructed (strict inequality)"
        );
    }
}
