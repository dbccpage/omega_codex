//! Exact feasibility of binary cycle tables with arbitrary singleton marginals.

use super::{probabilistic_join_forest, GluingContext, JoinLaw, JoinLawError};
use num_rational::BigRational;

type Row = [BigRational; 4];

#[derive(Debug, Eq, PartialEq)]
pub enum BiasedCycleError {
    TooFewEdges,
    NegativeCell {
        edge: usize,
        cell: usize,
    },
    NonunitEdge {
        edge: usize,
    },
    SingletonMismatch {
        vertex: usize,
    },
    ClosingMass {
        required: BigRational,
        /// The lower and upper bounds, in that order.
        interval: Box<[BigRational; 2]>,
    },
    Join(JoinLawError),
}

/// A joint law on the vertices, implemented with a factored law on an opened cycle.
#[derive(Debug)]
pub struct BiasedCycleLaw {
    vertices: usize,
    joined: JoinLaw,
}

impl BiasedCycleLaw {
    /// Return the exact probability of a vertex word. A wrong length returns None.
    pub fn probability(&self, word: &[bool]) -> Option<BigRational> {
        if word.len() != self.vertices {
            return None;
        }
        let mut lifted: Vec<_> = word.iter().copied().map(usize::from).collect();
        // Both the anchor and the duplicated last vertex agree with vertex zero.
        lifted.push(usize::from(word[0]));
        lifted.push(usize::from(word[0]));
        self.joined.probability(&lifted)
    }
}

fn validate_cycle(tables: &[Row]) -> Result<(), BiasedCycleError> {
    let n = tables.len();
    if n < 3 {
        return Err(BiasedCycleError::TooFewEdges);
    }
    let zero = BigRational::ZERO;
    let one = BigRational::from_integer(1.into());
    for (edge, table) in tables.iter().enumerate() {
        if let Some(cell) = table.iter().position(|p| p < &zero) {
            return Err(BiasedCycleError::NegativeCell { edge, cell });
        }
        if table.iter().sum::<BigRational>() != one {
            return Err(BiasedCycleError::NonunitEdge { edge });
        }
    }
    for (edge, t) in tables.iter().enumerate() {
        let vertex = (edge + 1) % n;
        let next = &tables[vertex];
        if &t[1] + &t[3] != &next[2] + &next[3] {
            return Err(BiasedCycleError::SingletonMismatch { vertex });
        }
    }
    Ok(())
}

/// Return the minimum probability that the two copies of vertex zero disagree
/// in a joint law on the opened path with the given binary edge marginals.
///
/// A zero result is equivalent to cycle feasibility. After validating the
/// original rows and their singleton consistency, the computation uses only
/// the disagreement rate of each edge. It uses constant auxiliary space.
pub fn minimum_closing_disagreement(tables: &[Row]) -> Result<BigRational, BiasedCycleError> {
    validate_cycle(tables)?;
    let zero = BigRational::ZERO;
    let one = BigRational::from_integer(1.into());
    let two = BigRational::from_integer(2.into());
    let mut lo = zero.clone();
    let mut hi = zero.clone();
    for t in tables {
        let mismatch = &t[1] + &t[2];
        let next_lo = zero.clone().max(&lo - &mismatch).max(&mismatch - &hi);
        let next_hi = one.clone().min(&hi + &mismatch).min(&two - &lo - &mismatch);
        lo = next_lo;
        hi = next_hi;
    }
    Ok(lo)
}

/// Decide feasibility for lexicographic rows (00, 01, 10, 11) on edges
/// (i, (i + 1) mod n). At least three edges are required.
///
/// A closing-mass error reports the exact interval for the probability that
/// both the anchor and the final copy of vertex zero equal one on the opened
/// path. A cycle joint law requires that this mass equal the anchor's marginal.
pub fn biased_cycle_law(tables: &[Row]) -> Result<BiasedCycleLaw, BiasedCycleError> {
    validate_cycle(tables)?;
    let n = tables.len();
    let zero = BigRational::ZERO;

    let m = &tables[0][2] + &tables[0][3];
    let mut lower = m.clone();
    let mut upper = m.clone();
    let mut previous_lowers = Vec::with_capacity(n);
    for t in tables {
        let next_lower = zero
            .clone()
            .max(&m - &t[0] - &t[2])
            .max(&m - &upper - &t[0])
            .max(&lower - &t[2]);
        let next_upper = m
            .clone()
            .min(&t[1] + &t[3])
            .min(&upper + &t[1])
            .min(&m - &lower + &t[3]);
        previous_lowers.push(lower);
        lower = next_lower;
        upper = next_upper;
    }
    if m < lower || m > upper {
        return Err(BiasedCycleError::ClosingMass {
            required: m,
            interval: Box::new([lower, upper]),
        });
    }

    let mut target = m.clone();
    let mut contexts = Vec::with_capacity(n);
    for (i, (t, old_low)) in tables.iter().zip(previous_lowers).enumerate().rev() {
        let x = old_low.max(&m - &t[0] - &target).max(&target - &t[1]);
        let f01 = zero
            .clone()
            .max(&m - &x - &t[0])
            .max(&target - x.clone().min(t[3].clone()));
        let f11 = &target - &f01;
        let flow = [&m - &x - &f01, f01, &x - &f11, f11];
        let mut probabilities: Vec<_> = t
            .iter()
            .zip(&flow)
            .map(|(total, part)| total - part)
            .collect();
        probabilities.extend(flow);
        let next_vertex = if i + 1 == n { n + 1 } else { i + 1 };
        contexts.push(GluingContext {
            measurements: vec![n, i, next_vertex],
            probabilities,
        });
        target = x;
    }
    contexts.reverse();
    let parents: Vec<_> = (0..n).map(|i| i.checked_sub(1)).collect();
    let joined =
        probabilistic_join_forest(n + 2, 2, &contexts, &parents).map_err(BiasedCycleError::Join)?;
    Ok(BiasedCycleLaw {
        vertices: n,
        joined,
    })
}
