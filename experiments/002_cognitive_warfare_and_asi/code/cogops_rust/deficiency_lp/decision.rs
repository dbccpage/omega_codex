use super::{Certificate, CertificateError, DeficiencyLp};
use crate::BigInt;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DecisionWitnessError {
    Certificate(CertificateError),
    InvalidPayoff,
    GapMismatch,
}

/// A prior and payoff problem with the target alphabet as its action set.
///
/// The prior for parameter t is weights[t] / prior_denominator. A positive
/// weight gives payoff weighted_payoffs[t][j] / weights[t] for action j.
/// At a zero-weight parameter, take all payoffs to be zero.
pub struct DecisionWitness {
    pub weights: Vec<BigInt>,
    pub weighted_payoffs: Vec<Vec<BigInt>>,
    pub prior_denominator: BigInt,
    pub source_rule: Vec<usize>,
    pub target_rule: Vec<usize>,
    /// Both scores have denominator prior_denominator times the experiment mass.
    pub source_score: BigInt,
    pub target_score: BigInt,
    pub score_denominator: BigInt,
}

// Score rows can be probability masses or signed changes in mass.
pub(super) fn optimal_rule(
    experiment: &[Vec<BigInt>],
    payoffs: &[Vec<BigInt>],
) -> (Vec<usize>, BigInt) {
    let mut rule = Vec::with_capacity(experiment[0].len());
    let mut score = BigInt::ZERO;
    for observation in 0..experiment[0].len() {
        // Walk actions in reverse so a tie selects the least action index.
        let (action, value) = (0..payoffs[0].len())
            .rev()
            .map(|action| {
                let value = experiment
                    .iter()
                    .zip(payoffs)
                    .map(|(masses, row)| &masses[observation] * &row[action])
                    .sum::<BigInt>();
                (action, value)
            })
            .max_by(|(_, left), (_, right)| left.cmp(right))
            .expect("validated nonempty target alphabet");
        rule.push(action);
        score += value;
    }
    (rule, score)
}

impl DeficiencyLp<'_> {
    /// Extract a bounded Bayes decision problem from an independently checked LP dual.
    /// Its target advantage equals the certified deficiency for this LP's objective.
    pub fn decision_witness(
        &self,
        certificate: Certificate<'_>,
    ) -> Result<DecisionWitness, DecisionWitnessError> {
        let dual_scale = certificate.dual_denominator.clone();
        let dual = certificate.dual;
        let optimum = self
            .verify(certificate)
            .map_err(DecisionWitnessError::Certificate)?;
        let mut weights = Vec::with_capacity(self.source.len());
        let mut weighted_payoffs = Vec::with_capacity(self.source.len());
        let mut row_start = self.inputs;
        for parameter in 0..self.source.len() {
            let row_end = row_start + 2 * self.outputs;
            let (budget, weight) = match self.prior {
                Some(prior) => (
                    &dual[dual.len() - 1] * &prior[parameter],
                    &dual_scale * &prior[parameter],
                ),
                None => (dual[row_end].clone(), -&dual[row_end] * 2),
            };
            let row: Vec<_> = dual[row_start..row_end]
                .as_chunks::<2>()
                .0
                .iter()
                .map(|prices| &prices[0] - &prices[1] - &budget)
                .collect();
            if weight < BigInt::ZERO || row.iter().any(|v| *v < BigInt::ZERO || v > &weight) {
                return Err(DecisionWitnessError::InvalidPayoff);
            }
            weights.push(weight);
            weighted_payoffs.push(row);
            row_start = row_end + usize::from(self.prior.is_none());
        }
        let denominator = dual_scale * &self.prior_mass;
        if self.prior.is_none() {
            let unused_weight = &denominator - weights.iter().sum::<BigInt>();
            if unused_weight < BigInt::ZERO {
                return Err(DecisionWitnessError::InvalidPayoff);
            }
            // Unused prior weight can be allocated without changing weighted payoffs.
            weights[0] += unused_weight;
        }
        let (source_rule, source_score) = optimal_rule(self.source, &weighted_payoffs);
        let (target_rule, target_score) = optimal_rule(self.target, &weighted_payoffs);
        let score_denominator = &denominator * &self.mass_scale;
        if (&target_score - &source_score) * &optimum.denominator
            != &optimum.numerator * &score_denominator
        {
            return Err(DecisionWitnessError::GapMismatch);
        }
        Ok(DecisionWitness {
            weights,
            weighted_payoffs,
            prior_denominator: denominator,
            source_rule,
            target_rule,
            source_score,
            target_score,
            score_denominator,
        })
    }
}
