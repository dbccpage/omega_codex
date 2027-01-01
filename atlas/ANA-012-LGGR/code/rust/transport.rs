//! Commuting-square transport and chain-retraction checks.
//!
//! A verified retraction needs a forward chain map and a left inverse.
//! AuthorityEffect: None.

use num_rational::BigRational;
use thiserror::Error;

use crate::linear::{matmul, matrix_i64, matrix_is_zero, LinearError, Matrix};

#[derive(Debug, Error, PartialEq, Eq)]
pub enum TransportError {
    #[error("Supply both G0 and G1, or neither")]
    OneSidedRetraction,
    #[error("{0} has the wrong shape")]
    Shape(&'static str),
    #[error(transparent)]
    Linear(#[from] LinearError),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TransportStatus {
    InvalidTransport,
    CommutingTransportVerified,
    RetractionVerified,
    RetractionRejected,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransportCertificate {
    pub forward_commutes: bool,
    pub nonrepairability_reflection_verified: bool,
    pub forward_defect: Matrix,
    pub backward_defect: Matrix,
    pub left_inverse_c0_defect: Matrix,
    pub left_inverse_c1_defect: Matrix,
    status: TransportStatus,
}

impl TransportCertificate {
    pub const fn schema(&self) -> &'static str {
        "lggr.transport.v1"
    }

    pub const fn authority_effect(&self) -> &'static str {
        "None"
    }

    pub const fn status(&self) -> &'static str {
        match self.status {
            TransportStatus::InvalidTransport => "INVALID_TRANSPORT",
            TransportStatus::CommutingTransportVerified => "COMMUTING_TRANSPORT_VERIFIED",
            TransportStatus::RetractionVerified => "RETRACTION_VERIFIED",
            TransportStatus::RetractionRejected => "RETRACTION_REJECTED",
        }
    }
}

fn expect_shape(
    matrix: &Matrix,
    rows: usize,
    columns: usize,
    name: &'static str,
) -> Result<(), TransportError> {
    let width = matrix.first().map(Vec::len).unwrap_or(0);
    if matrix.len() != rows || width != columns || matrix.iter().any(|row| row.len() != columns) {
        return Err(TransportError::Shape(name));
    }
    Ok(())
}

fn identity(size: usize) -> Matrix {
    (0..size)
        .map(|row| {
            (0..size)
                .map(|column| BigRational::from_integer(i64::from(row == column).into()))
                .collect()
        })
        .collect()
}

fn subtract(left: &Matrix, right: &Matrix) -> Result<Matrix, TransportError> {
    if left.len() != right.len()
        || left.first().map(Vec::len) != right.first().map(Vec::len)
        || left.iter().zip(right).any(|(a, b)| a.len() != b.len())
    {
        return Err(TransportError::Shape("subtract"));
    }
    Ok(left
        .iter()
        .zip(right)
        .map(|(row, other)| {
            row.iter()
                .zip(other)
                .map(|(left_entry, right_entry)| left_entry - right_entry)
                .collect()
        })
        .collect())
}

/// Check `F1 D_source = D_target F0`, and a left inverse when both `G0` and `G1` are supplied.
pub fn verify_transport(
    d_source: &[&[i64]],
    d_target: &[&[i64]],
    f0: &[&[i64]],
    f1: &[&[i64]],
    g0: Option<&[&[i64]]>,
    g1: Option<&[&[i64]]>,
) -> Result<TransportCertificate, TransportError> {
    let source = matrix_i64(d_source, "D_source")?;
    let target = matrix_i64(d_target, "D_target")?;
    let forward0 = matrix_i64(f0, "F0")?;
    let forward1 = matrix_i64(f1, "F1")?;
    let (source_rows, source_columns) = (source.len(), source[0].len());
    let (target_rows, target_columns) = (target.len(), target[0].len());
    expect_shape(&forward0, target_columns, source_columns, "F0")?;
    expect_shape(&forward1, target_rows, source_rows, "F1")?;
    if g0.is_some() != g1.is_some() {
        return Err(TransportError::OneSidedRetraction);
    }
    let forward_defect = subtract(&matmul(&forward1, &source)?, &matmul(&target, &forward0)?)?;
    let forward_commutes = matrix_is_zero(&forward_defect);
    let (backward_defect, left_inverse_c0_defect, left_inverse_c1_defect, reflected) =
        if let (Some(g0), Some(g1)) = (g0, g1) {
            let back0 = matrix_i64(g0, "G0")?;
            let back1 = matrix_i64(g1, "G1")?;
            expect_shape(&back0, source_columns, target_columns, "G0")?;
            expect_shape(&back1, source_rows, target_rows, "G1")?;
            let backward = subtract(&matmul(&back1, &target)?, &matmul(&source, &back0)?)?;
            let left0 = subtract(&matmul(&back0, &forward0)?, &identity(source_columns))?;
            let left1 = subtract(&matmul(&back1, &forward1)?, &identity(source_rows))?;
            let reflected = forward_commutes
                && matrix_is_zero(&backward)
                && matrix_is_zero(&left0)
                && matrix_is_zero(&left1);
            (backward, left0, left1, reflected)
        } else {
            (Vec::new(), Vec::new(), Vec::new(), false)
        };
    let status = if !forward_commutes {
        TransportStatus::InvalidTransport
    } else if g0.is_some() && !reflected {
        TransportStatus::RetractionRejected
    } else if reflected {
        TransportStatus::RetractionVerified
    } else {
        TransportStatus::CommutingTransportVerified
    };
    Ok(TransportCertificate {
        forward_commutes,
        nonrepairability_reflection_verified: reflected,
        forward_defect,
        backward_defect,
        left_inverse_c0_defect,
        left_inverse_c1_defect,
        status,
    })
}

#[cfg(test)]
mod tests {
    use super::{verify_transport, TransportError};
    use num_traits::Zero;

    fn triangle() -> [&'static [i64]; 3] {
        [&[-1, 1, 0], &[0, -1, 1], &[-1, 0, 1]]
    }

    #[test]
    fn faithful_triangle_transport_retracts() {
        let source = triangle();
        let target = [source[1], source[0], source[2]];
        let identity: [&[i64]; 3] = [&[1, 0, 0], &[0, 1, 0], &[0, 0, 1]];
        let swap: [&[i64]; 3] = [&[0, 1, 0], &[1, 0, 0], &[0, 0, 1]];
        let cert = verify_transport(
            &source,
            &target,
            &identity,
            &swap,
            Some(&identity),
            Some(&swap),
        )
        .expect("faithful retraction");
        assert_eq!(cert.schema(), "lggr.transport.v1");
        assert_eq!(cert.authority_effect(), "None");
        assert_eq!(cert.status(), "RETRACTION_VERIFIED");
        assert!(cert.forward_commutes);
        assert!(cert.nonrepairability_reflection_verified);
        for defect in [
            &cert.forward_defect,
            &cert.backward_defect,
            &cert.left_inverse_c0_defect,
            &cert.left_inverse_c1_defect,
        ] {
            assert!(defect.iter().all(|row| row.iter().all(Zero::is_zero)));
        }

        let missing_g1 =
            verify_transport(&source, &target, &identity, &swap, Some(&identity), None);
        assert!(matches!(
            missing_g1,
            Err(TransportError::OneSidedRetraction)
        ));
        let missing_g0 = verify_transport(&source, &target, &identity, &swap, None, Some(&swap));
        assert!(matches!(
            missing_g0,
            Err(TransportError::OneSidedRetraction)
        ));
    }
}
