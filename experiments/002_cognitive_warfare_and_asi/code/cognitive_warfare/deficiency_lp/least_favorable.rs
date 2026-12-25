use super::{Certificate, CertificateError, CertifiedDeficiency, DeficiencyLp, ProblemError};
use crate::BigInt;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PriorCertificateError {
    ExpectedUniformProblem,
    InvalidUniformCertificate(CertificateError),
    InvalidPrior,
    WeightedProblem(ProblemError),
    WeightedCertificate(CertificateError),
    ValueMismatch,
}

/// A prior attaining uniform deficiency, with a certificate for its weighted LP.
pub struct LeastFavorablePrior {
    weights: Vec<BigInt>,
    primal: Vec<BigInt>,
    primal_denominator: BigInt,
    dual: Vec<BigInt>,
    dual_denominator: BigInt,
    pub optimum: CertifiedDeficiency,
}

impl LeastFavorablePrior {
    /// Unnormalized prior weights in the original parameter order.
    pub fn weights(&self) -> &[BigInt] {
        &self.weights
    }

    /// The certificate applies to the weighted LP with these weights.
    pub fn certificate(&self) -> Certificate<'_> {
        Certificate {
            primal: &self.primal,
            primal_denominator: &self.primal_denominator,
            dual: &self.dual,
            dual_denominator: &self.dual_denominator,
        }
    }
}

impl DeficiencyLp<'_> {
    /// Lift a verified uniform optimum to a verified fixed-prior optimum without another search.
    pub fn least_favorable_prior(
        &self,
        uniform: Certificate<'_>,
    ) -> Result<LeastFavorablePrior, PriorCertificateError> {
        if self.prior.is_some() {
            return Err(PriorCertificateError::ExpectedUniformProblem);
        }
        let original = self
            .verify(Certificate { ..uniform })
            .map_err(PriorCertificateError::InvalidUniformCertificate)?;
        let budget_row = 2 * self.outputs;
        let mut weights = uniform.dual[self.inputs..]
            .chunks_exact(budget_row + 1)
            .map(|block| -&block[budget_row] * 2_i32)
            .collect::<Vec<_>>();
        let padding = uniform.dual_denominator - weights.iter().sum::<BigInt>();
        if padding < BigInt::ZERO || weights.iter().any(|weight| *weight < BigInt::ZERO) {
            return Err(PriorCertificateError::InvalidPrior);
        }
        weights[0] += padding;

        let problem = DeficiencyLp::with_prior(self.source, self.target, &weights)
            .map_err(PriorCertificateError::WeightedProblem)?;
        let mut primal = Vec::with_capacity(problem.columns());
        let error_column = self.error_column();
        primal.extend_from_slice(&uniform.primal[..error_column]);
        primal.push(&uniform.primal[error_column] * uniform.dual_denominator);
        let budget_column = 3 * self.outputs;
        let mut weighted_surplus = BigInt::ZERO;
        for (block, weight) in uniform.primal[error_column + 1..]
            .chunks_exact(budget_column + 1)
            .zip(&weights)
        {
            primal.extend_from_slice(&block[..budget_column]);
            weighted_surplus += &block[budget_column] * weight;
        }
        primal.push(weighted_surplus);

        let mut dual = Vec::with_capacity(problem.rows().len());
        dual.extend(
            uniform.dual[..self.inputs]
                .iter()
                .map(|price| price * 2_i32),
        );
        for block in uniform.dual[self.inputs..].chunks_exact(budget_row + 1) {
            dual.extend(block[..budget_row].iter().map(|price| price * 2_i32));
        }
        dual.push((-1).into());
        let primal_denominator = uniform.primal_denominator.clone();
        let dual_denominator = BigInt::from(2);
        let optimum = problem
            .verify(Certificate {
                primal: &primal,
                primal_denominator: &primal_denominator,
                dual: &dual,
                dual_denominator: &dual_denominator,
            })
            .map_err(PriorCertificateError::WeightedCertificate)?;
        if &optimum.numerator * &original.denominator != original.numerator * &optimum.denominator {
            return Err(PriorCertificateError::ValueMismatch);
        }
        Ok(LeastFavorablePrior {
            weights,
            primal,
            primal_denominator,
            dual,
            dual_denominator,
            optimum,
        })
    }
}
