//! Four named rational entries on the wire, checked by the native holonomy matrix.
use crate::matrix::ExactMatrix;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum MatrixPathError {
    #[error("Invalid input: {detail}")]
    InvalidInput { detail: String },
    #[error("Graph carrier refusal: {0}")]
    GraphCarrier(#[from] engine_homology::finite_directed_graph::NamedEdgeResolutionError),
    #[error("Holonomy refusal: {0}")]
    Holonomy(#[from] crate::HolonomyError),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RationalMatrix2x2 {
    pub m00: BigRational,
    pub m01: BigRational,
    pub m10: BigRational,
    pub m11: BigRational,
}

impl RationalMatrix2x2 {
    pub fn identity() -> Self {
        Self {
            m00: BigRational::one(),
            m01: BigRational::zero(),
            m10: BigRational::zero(),
            m11: BigRational::one(),
        }
    }

    pub fn new(m00: BigRational, m01: BigRational, m10: BigRational, m11: BigRational) -> Self {
        Self { m00, m01, m10, m11 }
    }

    fn to_native(&self) -> Result<ExactMatrix<BigRational>, MatrixPathError> {
        let values = [&self.m00, &self.m01, &self.m10, &self.m11];
        if values.iter().any(|q| q.denom().is_zero()) {
            return Err(MatrixPathError::InvalidInput {
                detail: "matrix entry has zero rational denominator".into(),
            });
        }
        Ok(ExactMatrix::try_new(
            2,
            2,
            values.iter().map(|q| q.reduced()).collect(),
        )?)
    }

    /// Normalize all four rational entries through the validated holonomy carrier.
    pub fn canonicalized(&self) -> Result<Self, MatrixPathError> {
        Self::from_native(&self.to_native()?)
    }

    fn from_native(matrix: &ExactMatrix<BigRational>) -> Result<Self, MatrixPathError> {
        Ok(Self {
            m00: matrix.get(0, 0)?.clone(),
            m01: matrix.get(0, 1)?.clone(),
            m10: matrix.get(1, 0)?.clone(),
            m11: matrix.get(1, 1)?.clone(),
        })
    }

    pub fn multiply(&self, other: &Self) -> Result<Self, MatrixPathError> {
        Self::from_native(&self.to_native()?.matmul(&other.to_native()?)?)
    }

    pub fn determinant(&self) -> Result<BigRational, MatrixPathError> {
        Ok(self.to_native()?.determinant()?)
    }

    pub fn l1_norm(&self) -> Result<BigRational, MatrixPathError> {
        let native = self.to_native()?;
        let rows = (0..2)
            .map(|i| (0..2).map(|j| native.get(i, j).cloned()).collect::<Result<Vec<_>, _>>())
            .collect::<Result<Vec<_>, _>>()?;
        engine_functional::residual_splitting::weighted_l1_operator_norm(
            &rows,
            &[BigRational::one(), BigRational::one()],
        )
        .map_err(|error| MatrixPathError::InvalidInput {
            detail: error.to_string(),
        })
    }

    /// Operator L1 distance between two rational transports.
    pub fn l1_distance(&self, other: &Self) -> Result<BigRational, MatrixPathError> {
        let left = self.to_native()?;
        let right = other.to_native()?;
        Self::new(
            left.get(0, 0)? - right.get(0, 0)?,
            left.get(0, 1)? - right.get(0, 1)?,
            left.get(1, 0)? - right.get(1, 0)?,
            left.get(1, 1)? - right.get(1, 1)?,
        ).l1_norm()
    }

    pub fn deviation_from_identity(&self) -> Result<BigRational, MatrixPathError> {
        self.l1_distance(&Self::identity())
    }
}
