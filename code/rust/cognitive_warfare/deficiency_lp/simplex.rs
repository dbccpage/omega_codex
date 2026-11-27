use super::{Certificate, CertificateError, CertifiedDeficiency, DeficiencyLp, Equality};
use crate::BigInt;
use num_integer::Integer;
use num_rational::BigRational as Rational;

#[derive(Clone, Copy)]
pub struct SolveLimits {
    pub tableau_cells: usize,
    pub pivots: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SolveError {
    TableauSizeLimit,
    PivotLimit,
    TableauInvariant,
    Certificate(CertificateError),
}

pub struct SolvedDeficiency {
    primal: Vec<BigInt>,
    primal_denominator: BigInt,
    dual: Vec<BigInt>,
    dual_denominator: BigInt,
    pub optimum: CertifiedDeficiency,
    pub pivots: usize,
}

impl SolvedDeficiency {
    pub fn certificate(&self) -> Certificate<'_> {
        Certificate {
            primal: &self.primal,
            primal_denominator: &self.primal_denominator,
            dual: &self.dual,
            dual_denominator: &self.dual_denominator,
        }
    }
}

struct Tableau {
    objective: Vec<Rational>,
    rows: Vec<Vec<Rational>>,
    basis: Vec<usize>,
    remaining: usize,
}

impl Tableau {
    fn eliminate(row: &mut [Rational], pivot_row: &[Rational], column: usize) {
        let factor = row[column].clone();
        if factor != Rational::ZERO {
            for (entry, pivot_entry) in row.iter_mut().zip(pivot_row) {
                *entry -= &factor * pivot_entry;
            }
        }
    }

    fn pivot(&mut self, row: usize, column: usize) -> Result<(), SolveError> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or(SolveError::PivotLimit)?;
        let (before, selected) = self.rows.split_at_mut(row);
        let (pivot_row, after) = selected
            .split_first_mut()
            .ok_or(SolveError::TableauInvariant)?;
        let divisor = pivot_row[column].clone();
        if divisor == Rational::ZERO {
            return Err(SolveError::TableauInvariant);
        }
        for entry in pivot_row.iter_mut() {
            *entry /= &divisor;
        }
        for other in before.iter_mut().chain(after) {
            Self::eliminate(other, pivot_row, column);
        }
        Self::eliminate(&mut self.objective, pivot_row, column);
        self.basis[row] = column;
        Ok(())
    }

    fn minimize(&mut self, variables: usize, rhs: usize) -> Result<(), SolveError> {
        while let Some(column) = self.objective[..variables]
            .iter()
            .position(|x| x < &Rational::ZERO)
        {
            // Bland's index order breaks ties between equal exact ratios.
            let row = self
                .rows
                .iter()
                .enumerate()
                .filter(|(_, row)| row[column] > Rational::ZERO)
                .map(|(index, row)| (&row[rhs] / &row[column], self.basis[index], index))
                .min()
                .ok_or(SolveError::TableauInvariant)?
                .2;
            self.pivot(row, column)?;
        }
        Ok(())
    }
}

pub(super) fn scaled(values: &[Rational]) -> (Vec<BigInt>, BigInt) {
    let denominator = values
        .iter()
        .fold(BigInt::from(1), |d, value| d.lcm(value.denom()));
    let numerators = values
        .iter()
        .map(|v| v.numer() * (&denominator / v.denom()))
        .collect();
    (numerators, denominator)
}

impl DeficiencyLp<'_> {
    /// Generate an exact certificate with one pivot budget across both phases.
    /// Success requires independent replay against the original experiment.
    pub fn solve(&self, limits: SolveLimits) -> Result<SolvedDeficiency, SolveError> {
        let solution = solve_standard(self.rows(), self.columns(), self.error_column(), limits)?;
        let (primal, primal_denominator) = scaled(&solution.primal);
        let (dual, dual_denominator) = scaled(&solution.dual);
        let optimum = self
            .verify(Certificate {
                primal: &primal,
                primal_denominator: &primal_denominator,
                dual: &dual,
                dual_denominator: &dual_denominator,
            })
            .map_err(SolveError::Certificate)?;
        Ok(SolvedDeficiency {
            primal,
            primal_denominator,
            dual,
            dual_denominator,
            optimum,
            pivots: solution.pivots,
        })
    }
}

pub(super) struct StandardSolution {
    pub primal: Vec<Rational>,
    pub dual: Vec<Rational>,
    pub pivots: usize,
}

pub(super) fn check_tableau_size(
    variables: usize,
    equations: usize,
    limits: SolveLimits,
) -> Result<usize, SolveError> {
    let rhs = variables
        .checked_add(equations)
        .ok_or(SolveError::TableauSizeLimit)?;
    let width = rhs.checked_add(1).ok_or(SolveError::TableauSizeLimit)?;
    let height = equations
        .checked_add(1)
        .ok_or(SolveError::TableauSizeLimit)?;
    if height
        .checked_mul(width)
        .is_none_or(|cells| cells > limits.tableau_cells)
    {
        return Err(SolveError::TableauSizeLimit);
    }
    Ok(rhs)
}

pub(super) fn solve_standard(
    equalities: &[Equality],
    variables: usize,
    cost_column: usize,
    limits: SolveLimits,
) -> Result<StandardSolution, SolveError> {
    let equations = equalities.len();
    let rhs = check_tableau_size(variables, equations, limits)?;
    let width = rhs + 1;
    let signs: Vec<i32> = equalities
        .iter()
        .map(|row| if row.rhs < BigInt::ZERO { -1 } else { 1 })
        .collect();
    let mut tableau = Tableau {
        objective: vec![Rational::ZERO; width],
        rows: Vec::with_capacity(equations),
        basis: (variables..rhs).collect(),
        remaining: limits.pivots,
    };
    for (index, (equality, sign)) in equalities.iter().zip(&signs).enumerate() {
        let mut row = vec![Rational::ZERO; width];
        for (column, coefficient) in &equality.entries {
            row[*column] = Rational::from_integer(coefficient * sign);
            tableau.objective[*column] -= &row[*column];
        }
        row[variables + index] = Rational::from_integer(1.into());
        row[rhs] = Rational::from_integer(&equality.rhs * sign);
        tableau.objective[rhs] -= &row[rhs];
        tableau.rows.push(row);
    }
    tableau.minimize(variables, rhs)?;
    if tableau.objective[rhs] != Rational::ZERO {
        return Err(SolveError::TableauInvariant);
    }
    // Swap zero-valued artificial basic variables out. A row that
    // has no coefficients on original variables can be discarded.
    for index in 0..equations {
        if tableau.basis[index] >= variables {
            if tableau.rows[index][rhs] != Rational::ZERO {
                return Err(SolveError::TableauInvariant);
            }
            if let Some(column) = tableau.rows[index][..variables]
                .iter()
                .position(|x| x != &Rational::ZERO)
            {
                tableau.pivot(index, column)?;
            }
        }
    }
    let (rows, basis) = tableau
        .rows
        .into_iter()
        .zip(tableau.basis)
        .filter(|(_, basic)| *basic < variables)
        .unzip();
    tableau.rows = rows;
    tableau.basis = basis;
    tableau.objective.fill(Rational::ZERO);
    tableau.objective[cost_column] = Rational::from_integer(1.into());
    for (row, column) in tableau.rows.iter().zip(&tableau.basis) {
        Tableau::eliminate(&mut tableau.objective, row, *column);
    }
    tableau.minimize(variables, rhs)?;
    let mut primal = vec![Rational::ZERO; variables];
    for (row, column) in tableau.rows.iter().zip(&tableau.basis) {
        primal[*column] = row[rhs].clone();
    }
    // Artificial columns retain the equality-row transformation.
    let dual = tableau.objective[variables..rhs]
        .iter()
        .zip(signs)
        .map(|(price, sign)| if sign < 0 { price.clone() } else { -price })
        .collect::<Vec<_>>();
    Ok(StandardSolution {
        primal,
        dual,
        pivots: limits.pivots - tableau.remaining,
    })
}
