// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__topological_geology__stress.rs bytes=3856 sha256=fbd0ebe1e20de91fa0a9a2a0b4433c878000dbcb4731cdf0ba435c13cae87463
//! Stress analysis and failure criteria
//!
//! Problem 21: Mohr-Coulomb Failure as a Sheaf Boundary Condition

/// A stress state at a point in a rock mass.
/// sigma_n = normal stress, tau = shear stress on a candidate failure plane.
#[derive(Debug, Clone)]
pub struct StressState {
    pub sigma_normal: f64,
    pub tau_shear: f64,
}

/// Material cohesion and friction angle defining the Mohr-Coulomb envelope.
#[derive(Debug, Clone)]
pub struct MohrCoulombEnvelope {
    pub cohesion: f64,
    pub friction_angle_rad: f64,
}

/// Whether the stress state violates the yield surface (sheaf boundary).
#[derive(Debug, Clone, PartialEq)]
pub enum FailureVerdict {
    /// Stress lies within the elastic presheaf (section is well-defined).
    Stable { margin: f64 },
    /// Stress has breached the yield surface (section tears -- H1 obstruction).
    Failed { excess: f64 },
}

// ============================================================================
// Problem 21: Mohr-Coulomb Failure as a Sheaf Boundary Condition
// ============================================================================

/// Mohr-Coulomb criterion: tau <= c + sigma_n tan(phi).
///
/// Morphism: `(StressState, MohrCoulombEnvelope) -> FailureVerdict`
///
/// The yield surface is the **boundary of the presheaf of admissible
/// stress sections**. A section (stress field) that globally satisfies
/// tau <= c + sigma_n.tan(phi) glues into the sheaf. Failure = section tear.
pub fn mohr_coulomb_check(stress: &StressState, envelope: &MohrCoulombEnvelope) -> FailureVerdict {
    let yield_limit = envelope.cohesion + stress.sigma_normal * envelope.friction_angle_rad.tan();
    let margin = yield_limit - stress.tau_shear;
    match margin >= 0.0 {
        true => FailureVerdict::Stable { margin },
        false => FailureVerdict::Failed { excess: -margin },
    }
}

/// Batch morphism: classify an entire stress field across a rock mass.
///
/// ```text
/// mohr_coulomb_field: (&[StressState], &MohrCoulombEnvelope) -> Vec<FailureVerdict>
/// ```
pub fn mohr_coulomb_field(
    field: &[StressState],
    envelope: &MohrCoulombEnvelope,
) -> Vec<FailureVerdict> {
    field
        .iter()
        .map(|s| mohr_coulomb_check(s, envelope))
        .collect()
}

/// Count the number of failed sections (H1 obstructions) in the field.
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__topological_geology__stress.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__stress.rs bytes=2452 sha256=ede7fc929bf42459dcb5710bfdbc0dcfcbefbcc6d9fc3bdfaf3cb7e582d2a243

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__stress.rs
