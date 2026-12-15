// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__linear__validation_operator_distance.rs bytes=2177 sha256=1b79d450e0eacbc20e0b2522813eab0975f0859b34ee79584c2d2e2fda55410d
// Validation: Operator Distance — metric space constraints.

use crate::obstruction_engine::types::operator_signature::OperatorSignature;
use crate::obstruction_engine::algebra::linear::operator_distance::operator_distance;

#[derive(Debug, Clone, PartialEq)]
pub enum MetricViolation {
    IdentityFailed,
    SymmetryFailed(usize, usize),
    TriangleInequalityFailed,
}

pub fn validate_metric_laws(sigs: &[OperatorSignature]) -> Result<(), MetricViolation> {
    sigs.iter().try_for_each(|x| {
        let d = operator_distance(x, x);
        (d.abs() < 1e-12)
            .then_some(())
            .ok_or(MetricViolation::IdentityFailed)
    })?;

    sigs.iter().enumerate().try_for_each(|(i, x)| {
        sigs.iter().enumerate().try_for_each(|(j, y)| {
            let dxy = operator_distance(x, y);
            let dyx = operator_distance(y, x);
            ((dxy - dyx).abs() < 1e-12)
                .then_some(())
                .ok_or(MetricViolation::SymmetryFailed(i, j))
        })
    })?;

    sigs.iter().try_for_each(|x| {
        sigs.iter().try_for_each(|y| {
            sigs.iter().try_for_each(|z| {
                let dxy = operator_distance(x, y);
                let dyz = operator_distance(y, z);
                let dxz = operator_distance(x, z);
                
                (dxz <= dxy + dyz + 1e-12)
                    .then_some(())
                    .ok_or(MetricViolation::TriangleInequalityFailed)
            })
        })
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_distance_passes() {
        let s1 = OperatorSignature { phi_profile: vec![0.1, 0.2], feature_flags: 1, tensor_dim: 2 };
        let s2 = OperatorSignature { phi_profile: vec![0.3, 0.2], feature_flags: 3, tensor_dim: 2 };
        let s3 = OperatorSignature { phi_profile: vec![0.1, 0.9], feature_flags: 2, tensor_dim: 2 };
        
        let sigs = vec![s1, s2, s3];
        assert!(validate_metric_laws(&sigs).is_ok());
    }

    // Broken mock (we test logic directly by passing a broken function inside if needed, or rely on actual logic)
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__linear__validation_operator_distance.rs
// --- begin source: omega_engine_v0.0.1__validation__algebra__linear__validation_operator_distance.rs bytes=2142 sha256=798276bc1abd2417282ee1c69dc1d1fa281506adfcaf24790020b788125f71b1
// Validation: Operator Distance â€” metric space constraints.

use crate::types::operator_signature::OperatorSignature;
use crate::algebra::linear::operator_distance::operator_distance;

#[derive(Debug, Clone, PartialEq)]
pub enum MetricViolation {
    IdentityFailed,
    SymmetryFailed(usize, usize),
    TriangleInequalityFailed,
}

pub fn validate_metric_laws(sigs: &[OperatorSignature]) -> Result<(), MetricViolation> {
    sigs.iter().try_for_each(|x| {
        let d = operator_distance(x, x);
        (d.abs() < 1e-12)
            .then_some(())
            .ok_or(MetricViolation::IdentityFailed)
    })?;

    sigs.iter().enumerate().try_for_each(|(i, x)| {
        sigs.iter().enumerate().try_for_each(|(j, y)| {
            let dxy = operator_distance(x, y);
            let dyx = operator_distance(y, x);
            ((dxy - dyx).abs() < 1e-12)
                .then_some(())
                .ok_or(MetricViolation::SymmetryFailed(i, j))
        })
    })?;

    sigs.iter().try_for_each(|x| {
        sigs.iter().try_for_each(|y| {
            sigs.iter().try_for_each(|z| {
                let dxy = operator_distance(x, y);
                let dyz = operator_distance(y, z);
                let dxz = operator_distance(x, z);
                
                (dxz <= dxy + dyz + 1e-12)
                    .then_some(())
                    .ok_or(MetricViolation::TriangleInequalityFailed)
            })
        })
    })?;

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_distance_passes() {
        let s1 = OperatorSignature { phi_profile: vec![0.1, 0.2], feature_flags: 1, tensor_dim: 2 };
        let s2 = OperatorSignature { phi_profile: vec![0.3, 0.2], feature_flags: 3, tensor_dim: 2 };
        let s3 = OperatorSignature { phi_profile: vec![0.1, 0.9], feature_flags: 2, tensor_dim: 2 };
        
        let sigs = vec![s1, s2, s3];
        assert!(validate_metric_laws(&sigs).is_ok());
    }

    // Broken mock (we test logic directly by passing a broken function inside if needed, or rely on actual logic)
}
// --- end source: omega_engine_v0.0.1__validation__algebra__linear__validation_operator_distance.rs
// --- begin source: omega_engine_v0.0.1__validation__missing__validation_operator_distance.rs bytes=153 sha256=e85df5803c7f673e96f827f3cc4d58d551a9089eae5e06a3675ffe04cd558a66
// STUB: needs implementation
//! Missing validation for operator distance
pub struct OperatorDistanceWitness;
pub struct OperatorDistanceViolation;
// --- end source: omega_engine_v0.0.1__validation__missing__validation_operator_distance.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__missing__validation_operator_distance.rs bytes=122 sha256=4c40cde2a18af25d5d76c6d8f72043a6449f5556588a1d11564dee5c3eaf9608
//! Missing validation for operator distance
pub struct OperatorDistanceWitness;
pub struct OperatorDistanceViolation;
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__missing__validation_operator_distance.rs
