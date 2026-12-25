//! Exact CHSH certificates on the region with total losing mass at most one.

use num_rational::BigRational;
use std::array;

pub type ChshTable = [[BigRational; 4]; 4];
pub type ChshWeights = [BigRational; 16];

#[derive(Debug, Eq, PartialEq)]
pub enum ChshError {
    InvalidLosingMass { context: usize },
    TotalLosingMassAboveOne,
}

#[derive(Debug, Eq, PartialEq)]
pub struct ChshCertificate {
    /// A normalized nonnegative distribution over the 16 local strategies.
    pub nearest_weights: ChshWeights,
    /// A subnormalized local part. The remaining mass multiplies the PR table.
    pub local_subweights: ChshWeights,
    pub contextual_fraction: BigRational,
    pub unweighted_l1_distance: BigRational,
}

fn integer(value: i32) -> BigRational {
    BigRational::from_integer(value.into())
}

fn wins(context: usize, outcome: usize) -> bool {
    ((outcome >> 1) ^ (outcome & 1)) == usize::from(context == 3)
}

fn outcome_at(strategy: usize, context: usize) -> usize {
    let alice = (strategy >> (3 - (context >> 1))) & 1;
    let bob = (strategy >> (1 - (context & 1))) & 1;
    (alice << 1) | bob
}

/// Marginalize weights indexed by the binary tuple (a0,a1,b0,b1).
/// Contexts and outcomes are indexed by binary pairs (x,y) and (a,b).
pub fn marginalize(weights: &ChshWeights) -> ChshTable {
    let mut table = array::from_fn(|_| array::from_fn(|_| integer(0)));
    for (strategy, weight) in weights.iter().enumerate() {
        for (context, row) in table.iter_mut().enumerate() {
            row[outcome_at(strategy, context)] += weight;
        }
    }
    table
}

fn losing_table(losing_mass: &[BigRational; 4]) -> ChshTable {
    array::from_fn(|context| {
        let lose = &losing_mass[context] / integer(2);
        let win = integer(1) / integer(2) - &lose;
        array::from_fn(|outcome| {
            if wins(context, outcome) {
                win.clone()
            } else {
                lose.clone()
            }
        })
    })
}

/// Construct the table and sharp certificates for outcome-symmetric rows.
/// Each input is the total mass of the two losing outcomes in that row.
pub fn certify_losing_masses(
    losing_mass: &[BigRational; 4],
) -> Result<(ChshTable, ChshCertificate), ChshError> {
    for (context, loss) in losing_mass.iter().enumerate() {
        if *loss < integer(0) || *loss > integer(1) {
            return Err(ChshError::InvalidLosingMass { context });
        }
    }
    let contextual_fraction = integer(1) - losing_mass.iter().sum::<BigRational>();
    if contextual_fraction < integer(0) {
        return Err(ChshError::TotalLosingMassAboveOne);
    }

    let mut local_subweights: ChshWeights = array::from_fn(|_| integer(0));
    // The assignments in each complementary pair lose at exactly this context.
    for (loss, strategies) in losing_mass.iter().zip([[6, 9], [1, 14], [4, 11], [0, 15]]) {
        for strategy in strategies {
            local_subweights[strategy] = loss / integer(2);
        }
    }
    let mut nearest_weights = local_subweights.clone();
    // Put all missing losing mass into the fourth row. Any allocation of this
    // mass across the four rows gives the same unweighted repair cost.
    let added_weight = &contextual_fraction / integer(2);
    nearest_weights[0] += &added_weight;
    nearest_weights[15] += &added_weight;

    let certificate = ChshCertificate {
        nearest_weights,
        local_subweights,
        unweighted_l1_distance: integer(2) * &contextual_fraction,
        contextual_fraction,
    };
    Ok((losing_table(losing_mass), certificate))
}
