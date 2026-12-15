use crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::solve_l1_hodge;
use crate::obstruction_engine::types::failure_operator::OperatorFailure;
use crate::obstruction_engine::kernel::operator_trait::OperatorTrait;
use crate::obstruction_engine::contracts::traits::operator::Lambda;
use crate::obstruction_engine::types::Obstruction;

pub struct AutopoieticLambda {
    pub contraction_rate: f64,
}

impl AutopoieticLambda {
    pub fn new(contraction_rate: f64) -> Result<Self, OperatorFailure> {
        if !contraction_rate.is_finite() || contraction_rate <= 0.0 || contraction_rate >= 1.0 {
            return Err(OperatorFailure::InvalidInput);
        }
        Ok(Self { contraction_rate })
    }
}

impl OperatorTrait for AutopoieticLambda {
    fn apply(&self, obstruction: Obstruction) -> Result<Obstruction, OperatorFailure> {
        let hodge = solve_l1_hodge(obstruction.topology(), obstruction.delta())
            .map_err(|err| OperatorFailure::InvariantViolation(err.to_string()))?;

        let exact = &hodge.exact;
        let residual = &hodge.harmonic;

        let delta = exact
            .iter()
            .zip(residual.iter())
            .map(|(exact_value, residual_value)| self.contraction_rate * exact_value + residual_value)
            .collect();

        obstruction
            .with_delta(delta)
            .map_err(|err| OperatorFailure::InvariantViolation(err.to_string()))
    }
}

impl Lambda for AutopoieticLambda {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::contracts::operator_contract::obstruction_lambda_contract_ok;

    #[test]
    fn autopoietic_lambda_respects_contract() {
        let lambda = AutopoieticLambda::new(0.5).unwrap();
        let obstruction = Obstruction::new(vec![0.0, 0.0]).unwrap();
        assert!(obstruction_lambda_contract_ok(&lambda, &obstruction).is_ok());
    }

    #[test]
    fn autopoietic_lambda_is_deterministic() {
        let lambda = AutopoieticLambda::new(0.5).unwrap();
        let obstruction = Obstruction::new(vec![0.0, 0.0]).unwrap();
        let first = lambda.apply(obstruction.clone()).unwrap();
        let second = lambda.apply(obstruction).unwrap();
        assert_eq!(first, second);
    }
}
