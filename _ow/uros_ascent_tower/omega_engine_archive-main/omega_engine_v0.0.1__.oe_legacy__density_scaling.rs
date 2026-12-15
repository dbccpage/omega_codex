

pub struct DensityScaling;

impl DensityScaling {
    pub fn velocity_bound(coupling_norm: f64, coordination: f64) -> f64 {
        assert!(coupling_norm >= 0.0, "Coupling norm cannot be negative");
        assert!(
            coordination >= 0.0,
            "Coordination number cannot be negative"
        );
        coupling_norm * coordination
    }

    pub fn finite_time_scale_bound(velocity: f64, time: f64, dist: f64) -> bool {
        assert!(
            velocity > 0.0,
            "Velocity must be strictly positive to avoid division by zero"
        );
        assert!(time >= 0.0, "Time cannot be negative");
        assert!(dist >= 0.0, "Distance cannot be negative");
        time < dist / velocity
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_velocity_bound() {
        assert_eq!(DensityScaling::velocity_bound(2.0, 3.0), 6.0);
    }

    #[test]
    #[should_panic(expected = "Coupling norm cannot be negative")]
    fn test_velocity_bound_negative_coupling() {
        DensityScaling::velocity_bound(-2.0, 3.0);
    }

    #[test]
    #[should_panic(expected = "Coordination number cannot be negative")]
    fn test_velocity_bound_negative_coord() {
        DensityScaling::velocity_bound(2.0, -3.0);
    }

    #[test]
    fn test_finite_time_scale_bound() {
        assert!(DensityScaling::finite_time_scale_bound(2.0, 1.0, 10.0));
        assert!(!DensityScaling::finite_time_scale_bound(2.0, 6.0, 10.0));
    }

    #[test]
    #[should_panic(expected = "Velocity must be strictly positive to avoid division by zero")]
    fn test_finite_time_scale_bound_zero_velocity() {
        DensityScaling::finite_time_scale_bound(0.0, 1.0, 10.0);
    }
}
