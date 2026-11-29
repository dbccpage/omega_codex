//! General exact standard-form LP: min c.x with A x = b and x >= 0.
//! Two-phase Bland simplex proposes; independent primal/dual replay certifies.
//! Unlike free weighted-L1 projection, positivity constraints are retained.

use linear_algebra::exact_field::matrix;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use thiserror::Error;

#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum StandardLpError {
    #[error("LP dimensions or rational denominator are invalid")]
    InvalidInput,
    #[error("LP is infeasible")]
    Infeasible,
    #[error("LP objective is unbounded below")]
    Unbounded,
    #[error("declared simplex pivot budget exhausted")]
    BudgetExhausted,
    #[error("independent LP certificate verification failed")]
    CertificateMismatch,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StandardLp {
    costs: Vec<Q>,
    matrix: Vec<Vec<Q>>,
    rhs: Vec<Q>,
}

/// Untrusted candidate: equality of values alone is never sufficient.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StandardLpSolution {
    pub primal: Vec<Q>,
    pub dual: Vec<Q>,
    pub value: Q,
    pub pivots: usize,
}

fn canonical(value: Q) -> Result<Q, StandardLpError> {
    if value.denom().is_zero() {
        return Err(StandardLpError::InvalidInput);
    }
    Ok(Q::new(value.numer().clone(), value.denom().clone()))
}

fn pivot(tableau: &mut [Vec<Q>], row: usize, column: usize) {
    let scale = tableau[row][column].clone();
    for x in &mut tableau[row] {
        *x /= &scale;
    }
    let pivot_row = tableau[row].clone();
    for (i, other) in tableau.iter_mut().enumerate() {
        if i == row {
            continue;
        }
        let factor = other[column].clone();
        if !factor.is_zero() {
            for (x, y) in other.iter_mut().zip(&pivot_row) {
                *x -= &factor * y;
            }
        }
    }
}

fn simplex(
    tableau: &mut [Vec<Q>],
    basis: &mut [usize],
    eligible: usize,
    remaining: &mut usize,
) -> Result<(), StandardLpError> {
    let rhs = tableau[0].len() - 1;
    loop {
        let Some(entering) = (0..eligible).find(|&j| tableau[0][j].is_negative()) else {
            return Ok(());
        };
        let leaving = (1..tableau.len())
            .filter(|&i| tableau[i][entering].is_positive())
            .min_by_key(|&i| (&tableau[i][rhs] / &tableau[i][entering], basis[i - 1]));
        let Some(leaving) = leaving else {
            return Err(StandardLpError::Unbounded);
        };
        if *remaining == 0 {
            return Err(StandardLpError::BudgetExhausted);
        }
        *remaining -= 1;
        pivot(tableau, leaving, entering);
        basis[leaving - 1] = entering;
    }
}

impl StandardLp {
    pub fn new(costs: Vec<Q>, matrix: Vec<Vec<Q>>, rhs: Vec<Q>) -> Result<Self, StandardLpError> {
        if matrix.len() != rhs.len() || matrix.iter().any(|r| r.len() != costs.len()) {
            return Err(StandardLpError::InvalidInput);
        }
        Ok(Self {
            costs: costs.into_iter().map(canonical).collect::<Result<_, _>>()?,
            matrix: matrix
                .into_iter()
                .map(|row| row.into_iter().map(canonical).collect())
                .collect::<Result<_, _>>()?,
            rhs: rhs.into_iter().map(canonical).collect::<Result<_, _>>()?,
        })
    }

    pub fn costs(&self) -> &[Q] {
        &self.costs
    }
    pub fn matrix(&self) -> &[Vec<Q>] {
        &self.matrix
    }
    pub fn rhs(&self) -> &[Q] {
        &self.rhs
    }

    pub fn verify(&self, candidate: &StandardLpSolution) -> bool {
        let n = self.costs.len();
        let m = self.rhs.len();
        if candidate.primal.len() != n
            || candidate.dual.len() != m
            || candidate
                .primal
                .iter()
                .chain(&candidate.dual)
                .chain([&candidate.value])
                .any(|x| !x.denom().is_positive())
            || candidate.primal.iter().any(|x| x.is_negative())
        {
            return false;
        }
        self.matrix
            .iter()
            .zip(&self.rhs)
            .all(|(r, b)| matrix::dot(r, &candidate.primal).is_ok_and(|value| value == *b))
            && (0..n).all(|j| {
                let column: Vec<_> = self.matrix.iter().map(|r| r[j].clone()).collect();
                matrix::dot(&column, &candidate.dual).is_ok_and(|pairing| pairing <= self.costs[j])
            })
            && matrix::dot(&self.costs, &candidate.primal)
                .is_ok_and(|value| value == candidate.value)
            && matrix::dot(&self.rhs, &candidate.dual)
                .is_ok_and(|value| value == candidate.value)
    }

    fn build_phase_one_tableau(&self, signs: &[Q]) -> (Vec<Vec<Q>>, Vec<usize>) {
        let (m, n) = (self.rhs.len(), self.costs.len());
        let mut tableau = vec![vec![Q::zero(); n + m + 1]; m + 1];
        for i in 0..m {
            for j in 0..n {
                tableau[i + 1][j] = &signs[i] * &self.matrix[i][j];
            }
            tableau[i + 1][n + i] = Q::one();
            tableau[i + 1][n + m] = &signs[i] * &self.rhs[i];
        }
        for j in 0..n {
            tableau[0][j] = -(1..=m).map(|i| tableau[i][j].clone()).sum::<Q>();
        }
        tableau[0][n + m] = -(1..=m).map(|i| tableau[i][n + m].clone()).sum::<Q>();
        let basis: Vec<usize> = (n..n + m).collect();
        (tableau, basis)
    }

    fn pivot_out_artificials(
        tableau: &mut [Vec<Q>],
        basis: &mut [usize],
        m: usize,
        n: usize,
        remaining: &mut usize,
    ) -> Result<(), StandardLpError> {
        for i in 1..=m {
            if basis[i - 1] >= n {
                if let Some(j) = (0..n).find(|&j| !tableau[i][j].is_zero()) {
                    if *remaining == 0 {
                        return Err(StandardLpError::BudgetExhausted);
                    }
                    *remaining -= 1;
                    pivot(tableau, i, j);
                    basis[i - 1] = j;
                }
            }
        }
        Ok(())
    }

    fn build_phase_two_tableau(
        &self,
        tableau: &[Vec<Q>],
        basis: &[usize],
    ) -> (Vec<Vec<Q>>, Vec<usize>) {
        let (m, n) = (self.rhs.len(), self.costs.len());
        let mut phase_two = vec![self.costs.clone()];
        phase_two[0].extend(vec![Q::zero(); m + 1]);
        let mut basis_two = Vec::new();
        for i in 1..=m {
            if basis[i - 1] < n {
                phase_two.push(tableau[i].clone());
                basis_two.push(basis[i - 1]);
            }
        }
        for (i, &variable) in basis_two.iter().enumerate() {
            let cost = phase_two[0][variable].clone();
            let row = phase_two[i + 1].clone();
            for (x, y) in phase_two[0].iter_mut().zip(row) {
                *x -= &cost * y;
            }
        }
        (phase_two, basis_two)
    }

    pub fn solve(&self, max_pivots: usize) -> Result<StandardLpSolution, StandardLpError> {
        let (m, n) = (self.rhs.len(), self.costs.len());
        let signs: Vec<Q> = self
            .rhs
            .iter()
            .map(|b| if b.is_negative() { -Q::one() } else { Q::one() })
            .collect();
        let (mut tableau, mut basis) = self.build_phase_one_tableau(&signs);
        let mut remaining = max_pivots;
        simplex(&mut tableau, &mut basis, n, &mut remaining)?;
        if !tableau[0][n + m].is_zero() {
            return Err(StandardLpError::Infeasible);
        }
        Self::pivot_out_artificials(&mut tableau, &mut basis, m, n, &mut remaining)?;
        let (mut phase_two, mut basis_two) = self.build_phase_two_tableau(&tableau, &basis);
        simplex(&mut phase_two, &mut basis_two, n, &mut remaining)?;
        let mut primal = vec![Q::zero(); n];
        for (i, &variable) in basis_two.iter().enumerate() {
            primal[variable] = phase_two[i + 1][n + m].clone();
        }
        let dual = (0..m).map(|i| -&signs[i] * &phase_two[0][n + i]).collect();
        let candidate = StandardLpSolution {
            primal,
            dual,
            value: -phase_two[0][n + m].clone(),
            pivots: max_pivots - remaining,
        };
        if !self.verify(&candidate) {
            return Err(StandardLpError::CertificateMismatch);
        }
        Ok(candidate)
    }
}

// Origin: code/rust/src/engine/engine_solvers/src/solver_lp_standard_form.rs
// Claim: urn:omega:crates_rs:omega-solvers:solver-lp-standard-form:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;
    fn q(n: i64) -> Q {
        Q::from_integer(n.into())
    }
    #[test]
    fn exact_certificate_and_forged_dual() {
        let lp = StandardLp::new(vec![q(1), q(2)], vec![vec![q(1), q(1)]], vec![q(1)]).unwrap();
        let solution = lp.solve(100).unwrap();
        assert_eq!(solution.value, q(1));
        assert!(lp.verify(&solution));
        let mut forged = solution;
        forged.dual[0] = q(2);
        assert!(!lp.verify(&forged));
        forged.dual[0] = q(1);
        forged.value = Q::new_raw((-1).into(), (-1).into());
        assert!(!lp.verify(&forged));
    }
    #[test]
    fn infeasible_unbounded_and_budget_are_distinct() {
        let lp = StandardLp::new(vec![q(1)], vec![vec![q(1)]], vec![q(-1)]).unwrap();
        assert_eq!(lp.solve(10), Err(StandardLpError::Infeasible));
        let lp = StandardLp::new(vec![q(-1)], vec![], vec![]).unwrap();
        assert_eq!(lp.solve(10), Err(StandardLpError::Unbounded));
        let lp = StandardLp::new(vec![q(1)], vec![vec![q(1)]], vec![q(1)]).unwrap();
        assert_eq!(lp.solve(0), Err(StandardLpError::BudgetExhausted));
    }
    #[test]
    fn redundant_negative_rows_and_empty_program() {
        let lp = StandardLp::new(
            vec![q(3)],
            vec![vec![q(-1)], vec![q(2)], vec![q(0)]],
            vec![q(-2), q(4), q(0)],
        )
        .unwrap();
        let solution = lp.solve(100).unwrap();
        assert_eq!(solution.primal, vec![q(2)]);
        assert_eq!(solution.value, q(6));
        assert!(lp.verify(&solution));
        assert_eq!(
            StandardLp::new(vec![], vec![], vec![])
                .unwrap()
                .solve(0)
                .unwrap()
                .value,
            q(0)
        );
    }
}

#[cfg(test)]
mod math_ownership_dot_regressions {
    use super::*;

    fn q(n: i64) -> Q {
        Q::from_integer(n.into())
    }

    #[test]
    fn literal_fractional_and_arbitrary_precision_values() {
        let lp = StandardLp::new(vec![q(1) / q(2)], vec![vec![q(2) / q(3)]], vec![q(1)]).unwrap();
        assert!(lp.verify(&StandardLpSolution {
            primal: vec![q(3) / q(2)],
            dual: vec![q(3) / q(4)],
            value: q(3) / q(4),
            pivots: 0,
        }));
        let huge = Q::from_integer(num_bigint::BigInt::from(1u8) << 200usize);
        let lp = StandardLp::new(vec![q(1)], vec![vec![q(1)]], vec![huge.clone()]).unwrap();
        assert!(lp.verify(&StandardLpSolution {
            primal: vec![huge.clone()],
            dual: vec![q(1)],
            value: huge,
            pivots: 0,
        }));
    }

    #[test]
    fn shape_and_scalar_guards_precede_pairings() {
        let lp = StandardLp::new(vec![q(1)], vec![vec![q(1)]], vec![q(1)]).unwrap();
        let valid = StandardLpSolution {
            primal: vec![q(1)],
            dual: vec![q(1)],
            value: q(1),
            pivots: 0,
        };
        let invalid = Q::new_raw(1.into(), 0.into());
        let mut wrong_shape = valid.clone();
        wrong_shape.primal.clear();
        wrong_shape.value = invalid.clone();
        assert!(!lp.verify(&wrong_shape));
        wrong_shape = valid.clone();
        wrong_shape.dual.push(q(0));
        assert!(!lp.verify(&wrong_shape));
        for scalar in [invalid.clone(), Q::new_raw(1.into(), (-1).into())] {
            let mut bad = valid.clone();
            bad.primal[0] = scalar.clone();
            assert!(!lp.verify(&bad));
            bad = valid.clone();
            bad.dual[0] = scalar.clone();
            assert!(!lp.verify(&bad));
            bad = valid.clone();
            bad.value = scalar;
            assert!(!lp.verify(&bad));
        }
        assert_eq!(
            StandardLp::new(vec![invalid], vec![vec![q(1)]], vec![q(1)]),
            Err(StandardLpError::InvalidInput)
        );
        let normalized = StandardLp::new(
            vec![Q::new_raw((-1).into(), (-1).into())],
            vec![vec![q(1)]],
            vec![q(1)],
        )
        .unwrap();
        assert!(normalized.verify(&valid));
    }

    #[test]
    fn constraints_objectives_and_negative_duals_keep_standard_form_terms() {
        let lp = StandardLp::new(
            vec![q(3), q(2)],
            vec![vec![q(1), q(0)], vec![q(0), q(1)]],
            vec![q(2), q(5)],
        )
        .unwrap();
        let valid = StandardLpSolution {
            primal: vec![q(2), q(5)],
            dual: vec![q(3), q(2)],
            value: q(16),
            pivots: 0,
        };
        assert!(lp.verify(&valid));
        let mut bad = valid.clone();
        bad.primal[0] = q(3);
        assert!(!lp.verify(&bad));
        bad = valid.clone();
        bad.primal[0] = q(-1);
        assert!(!lp.verify(&bad));
        bad = valid.clone();
        bad.dual[0] = q(4);
        assert!(!lp.verify(&bad));
        bad = valid.clone();
        bad.dual[0] = q(2);
        assert!(!lp.verify(&bad));
        bad = valid;
        bad.value = q(15);
        assert!(!lp.verify(&bad));
        let negative_cost = StandardLp::new(vec![q(-1)], vec![vec![q(1)]], vec![q(2)]).unwrap();
        assert!(negative_cost.verify(&StandardLpSolution {
            primal: vec![q(2)],
            dual: vec![q(-1)],
            value: q(-2),
            pivots: 0
        }));
        let negative_bound = StandardLp::new(vec![q(3)], vec![vec![q(-1)]], vec![q(-2)]).unwrap();
        assert!(negative_bound.verify(&StandardLpSolution {
            primal: vec![q(2)],
            dual: vec![q(-3)],
            value: q(6),
            pivots: 0
        }));
    }

    #[test]
    fn zero_dimensions_keep_vacuous_equalities_and_dual_bounds() {
        let empty = StandardLp::new(vec![], vec![], vec![]).unwrap();
        let candidate = StandardLpSolution {
            primal: vec![],
            dual: vec![],
            value: q(0),
            pivots: 0,
        };
        assert!(empty.verify(&candidate));
        let no_columns = StandardLp::new(vec![], vec![vec![]], vec![q(0)]).unwrap();
        assert!(no_columns.verify(&StandardLpSolution {
            primal: vec![],
            dual: vec![q(-2)],
            value: q(0),
            pivots: 0
        }));
        let no_rows = StandardLp::new(vec![q(1)], vec![], vec![]).unwrap();
        let candidate = StandardLpSolution {
            primal: vec![q(0)],
            dual: vec![],
            value: q(0),
            pivots: 0,
        };
        assert!(no_rows.verify(&candidate));
        let negative_cost = StandardLp::new(vec![q(-1)], vec![], vec![]).unwrap();
        assert!(!negative_cost.verify(&candidate));
    }
}
