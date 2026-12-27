//! Exact priced repair on a frustrated binary cycle with symmetric outcome rows.

use crate::deficiency_lp::GluingContext;
use num_rational::BigRational;

#[derive(Debug, Eq, PartialEq)]
pub enum CycleRepairError {
    TooFewEdges,
    LengthMismatch,
    EvenTarget,
    NegativeLosingMass { edge: usize },
    LosingMassAboveOne,
    NegativePrice { edge: usize },
}

#[derive(Debug, Eq, PartialEq)]
pub struct CycleAtom {
    pub outcomes: Vec<bool>,
    pub mass: BigRational,
}

#[derive(Debug, Eq, PartialEq)]
pub struct CycleRepair {
    pub target: Vec<GluingContext>,
    pub repaired: Vec<GluingContext>,
    /// A sparse normalized global law realizing the repaired marginals.
    pub joint: Vec<CycleAtom>,
    /// The cheapest edge, breaking ties in cycle order.
    pub repair_edge: usize,
    pub weighted_l1_distance: BigRational,
}

fn table(
    parity: &[bool],
    loss: &[BigRational],
    one: &BigRational,
    two: &BigRational,
) -> Vec<GluingContext> {
    parity
        .iter()
        .zip(loss)
        .enumerate()
        .map(|(i, (&wanted, loss))| {
            let losing = loss / two;
            let winning = (one - loss) / two;
            let probabilities = if wanted {
                vec![losing.clone(), winning.clone(), winning, losing]
            } else {
                vec![winning.clone(), losing.clone(), losing, winning]
            };
            GluingContext {
                measurements: vec![i, (i + 1) % parity.len()],
                probabilities,
            }
        })
        .collect()
}

/// Repair supplied binary tables on the cycle with edges (i, (i + 1) mod n).
///
/// Each losing mass is split evenly between the two outcomes of the wrong
/// parity. Its complement is split evenly between the two winning outcomes.
/// The target parity word must be odd and the total losing mass at most one.
/// Prices are nonnegative and multiply each row's entrywise L1 distance.
pub fn repair_odd_cycle(
    parity: &[bool],
    loss: &[BigRational],
    price: &[BigRational],
) -> Result<CycleRepair, CycleRepairError> {
    let n = parity.len();
    if n < 3 {
        return Err(CycleRepairError::TooFewEdges);
    }
    if loss.len() != n || price.len() != n {
        return Err(CycleRepairError::LengthMismatch);
    }
    if !parity.iter().copied().fold(false, |a, b| a ^ b) {
        return Err(CycleRepairError::EvenTarget);
    }
    if let Some(edge) = loss.iter().position(|w| *w < BigRational::ZERO) {
        return Err(CycleRepairError::NegativeLosingMass { edge });
    }
    let one = BigRational::from_integer(1.into());
    let two = BigRational::from_integer(2.into());
    let gap = &one - loss.iter().sum::<BigRational>();
    if gap < BigRational::ZERO {
        return Err(CycleRepairError::LosingMassAboveOne);
    }
    if let Some(edge) = price.iter().position(|w| *w < BigRational::ZERO) {
        return Err(CycleRepairError::NegativePrice { edge });
    }
    let repair_edge = (0..n)
        .min_by(|&a, &b| price[a].cmp(&price[b]))
        .expect("cycle length checked above");
    let mut repaired_loss = loss.to_vec();
    repaired_loss[repair_edge] += &gap;
    let mut joint = Vec::new();
    for (edge, weight) in repaired_loss.iter().enumerate() {
        if *weight == BigRational::ZERO {
            continue;
        }
        let mut bit = false;
        let mut outcomes = Vec::with_capacity(n);
        for (i, &wanted) in parity.iter().enumerate() {
            outcomes.push(bit);
            bit ^= wanted ^ (i == edge);
        }
        debug_assert!(!bit);
        let mass = weight / &two;
        joint.push(CycleAtom {
            outcomes: outcomes.iter().map(|&outcome| !outcome).collect(),
            mass: mass.clone(),
        });
        joint.push(CycleAtom { outcomes, mass });
    }
    Ok(CycleRepair {
        target: table(parity, loss, &one, &two),
        repaired: table(parity, &repaired_loss, &one, &two),
        joint,
        repair_edge,
        weighted_l1_distance: two * &price[repair_edge] * gap,
    })
}
