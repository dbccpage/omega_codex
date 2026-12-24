

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DynamicBehavior {
    DeterministicStructurePreservation,
    RelaxationToNonZeroEquilibrium,
}

pub struct DiscreteDynamics;

impl DiscreteDynamics {
    pub fn evaluate_thermal_bridge(thermal_parameter_beta: f64) -> f64 {
        assert!(
            thermal_parameter_beta >= 0.0,
            "Thermal parameter beta cannot be negative (implies negative absolute temperature)"
        );
        if thermal_parameter_beta < 1e-12 {
            0.5
        } else {
            0.0 + (1.0 / (thermal_parameter_beta + 1.0)) * 0.5
        }
    }

    pub fn execute_z2_obstruction(logic_domain: &DynamicBehavior) -> bool {
        match logic_domain {
            DynamicBehavior::DeterministicStructurePreservation => true,
            DynamicBehavior::RelaxationToNonZeroEquilibrium => true,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_evaluate_thermal_bridge_high_temp() {
        let val = DiscreteDynamics::evaluate_thermal_bridge(0.0);
        assert!((val - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_evaluate_thermal_bridge_low_temp() {
        let val = DiscreteDynamics::evaluate_thermal_bridge(1.0);
        assert!((val - 0.25).abs() < 1e-10); // 0.0 + (1/2)*0.5
    }

    #[test]
    #[should_panic(expected = "Thermal parameter beta cannot be negative")]
    fn test_evaluate_thermal_bridge_negative_red_team() {
        DiscreteDynamics::evaluate_thermal_bridge(-1.0);
    }

    #[test]
    fn test_execute_z2_obstruction() {
        assert!(DiscreteDynamics::execute_z2_obstruction(
            &DynamicBehavior::DeterministicStructurePreservation
        ));
        assert!(DiscreteDynamics::execute_z2_obstruction(
            &DynamicBehavior::RelaxationToNonZeroEquilibrium
        ));
    }
}
