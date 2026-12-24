
#[derive(Debug, Clone)]
pub struct StressState {
    pub sigma_normal: f64,
    pub tau_shear: f64,
}

#[derive(Debug, Clone)]
pub struct MohrCoulombEnvelope {
    pub cohesion: f64,
    pub friction_angle_rad: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum FailureVerdict {
    Stable { margin: f64 },
    Failed { excess: f64 },
}

pub fn mohr_coulomb_check(stress: &StressState, envelope: &MohrCoulombEnvelope) -> FailureVerdict {
    let yield_limit = envelope.cohesion + stress.sigma_normal * envelope.friction_angle_rad.tan();
    let margin = yield_limit - stress.tau_shear;
    match margin >= 0.0 {
        true => FailureVerdict::Stable { margin },
        false => FailureVerdict::Failed { excess: -margin },
    }
}

pub fn mohr_coulomb_field(
    field: &[StressState],
    envelope: &MohrCoulombEnvelope,
) -> Vec<FailureVerdict> {
    field
        .iter()
        .map(|s| mohr_coulomb_check(s, envelope))
        .collect()
}

pub fn failure_count(verdicts: &[FailureVerdict]) -> usize {
    verdicts
        .iter()
        .filter(|v| matches!(v, FailureVerdict::Failed { .. }))
        .count()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mohr_coulomb_stable() {
        let stress = StressState {
            sigma_normal: 100.0,
            tau_shear: 50.0,
        };
        let envelope = MohrCoulombEnvelope {
            cohesion: 20.0,
            friction_angle_rad: 0.5236,
        }; // 30 degrees
        let verdict = mohr_coulomb_check(&stress, &envelope);
        assert!(matches!(verdict, FailureVerdict::Stable { .. }));
    }

    #[test]
    fn test_mohr_coulomb_failed() {
        let stress = StressState {
            sigma_normal: 10.0,
            tau_shear: 100.0,
        };
        let envelope = MohrCoulombEnvelope {
            cohesion: 20.0,
            friction_angle_rad: 0.5236,
        };
        let verdict = mohr_coulomb_check(&stress, &envelope);
        assert!(matches!(verdict, FailureVerdict::Failed { .. }));
    }

    #[test]
    fn test_failure_count() {
        let verdicts = vec![
            FailureVerdict::Stable { margin: 10.0 },
            FailureVerdict::Failed { excess: 5.0 },
            FailureVerdict::Stable { margin: 20.0 },
            FailureVerdict::Failed { excess: 15.0 },
        ];
        assert_eq!(failure_count(&verdicts), 2);
    }
}
