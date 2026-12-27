//! Exact feasibility and factored joint laws for symmetric binary cycle tables.

use num_rational::BigRational;

#[derive(Debug, Eq, PartialEq)]
pub enum CycleFeasibilityError {
    TooFewEdges,
    InvalidDisagreement { edge: usize },
    Infeasible { minimum_odd_mass: BigRational },
}

#[derive(Debug, Eq, PartialEq)]
pub enum CycleRepairError {
    InvalidCycle(CycleFeasibilityError),
    PriceCount { expected: usize, actual: usize },
    NegativePrice { edge: usize },
}

#[derive(Debug, Eq, PartialEq)]
pub struct OddTemplateRepair {
    /// A closest odd binary template for the original disagreement profile.
    pub template: Vec<bool>,
    pub minimum_odd_mass: BigRational,
    pub changed_edge: usize,
}

#[derive(Debug, Eq, PartialEq)]
pub struct SymmetricCycleRepair {
    pub repaired_disagreements: Vec<BigRational>,
    pub joint: SymmetricCycleLaw,
    pub weighted_l1_distance: BigRational,
    pub obstruction: Option<OddTemplateRepair>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct CycleContextualDecomposition {
    /// Weight of the residual table. The joint law has the complementary weight.
    pub contextual_fraction: BigRational,
    pub local_disagreements: Vec<BigRational>,
    pub local: SymmetricCycleLaw,
    /// The disagreement profile of the normalized residual with uniform singletons.
    pub residual_disagreements: Vec<BigRational>,
}

/// A joint law on the vertex words of the specified cycle.
#[derive(Debug, Eq, PartialEq)]
pub struct SymmetricCycleLaw {
    // Probability of a 1 on this edge given the exclusive-or of the preceding edges.
    one_probabilities: Vec<[BigRational; 2]>,
}

impl SymmetricCycleLaw {
    /// Return the exact probability of a vertex word, or None for a wrong length.
    pub fn probability(&self, word: &[bool]) -> Option<BigRational> {
        let n = self.one_probabilities.len();
        if word.len() != n {
            return None;
        }
        let one = BigRational::from_integer(1.into());
        let mut mass = BigRational::new(1.into(), 2.into());
        let mut parity = false;
        for (i, transition) in self.one_probabilities.iter().enumerate() {
            let edge = word[i] ^ word[(i + 1) % n];
            let one_probability = &transition[usize::from(parity)];
            if edge {
                mass *= one_probability;
            } else {
                mass *= &one - one_probability;
            }
            parity ^= edge;
        }
        Some(mass)
    }
}

/// Construct a joint law for flip-invariant binary rows on a simple cycle.
///
/// Row i belongs to vertices i and (i + 1) mod n. The supplied disagreement
/// mass is split equally between its two off-diagonal entries. The remaining
/// mass is split equally between its two diagonal entries. A positive minimum
/// odd mass certifies that no global joint law can realize the tables.
pub fn symmetric_cycle_law(
    disagreements: &[BigRational],
) -> Result<SymmetricCycleLaw, CycleFeasibilityError> {
    let n = disagreements.len();
    if n < 3 {
        return Err(CycleFeasibilityError::TooFewEdges);
    }
    let zero = BigRational::ZERO;
    let one = BigRational::from_integer(1.into());
    let two = BigRational::from_integer(2.into());
    let mut bounds = Vec::with_capacity(n);
    let mut lo = zero.clone();
    let mut hi = zero.clone();
    for (edge, p) in disagreements.iter().enumerate() {
        if p < &zero || p > &one {
            return Err(CycleFeasibilityError::InvalidDisagreement { edge });
        }
        let next_lo = zero.clone().max((&lo - p).max(p - &hi));
        let next_hi = one.clone().min((&hi + p).min(&two - &lo - p));
        bounds.push((lo, hi));
        lo = next_lo;
        hi = next_hi;
    }
    if lo > zero {
        return Err(CycleFeasibilityError::Infeasible {
            minimum_odd_mass: lo,
        });
    }

    let mut next = zero.clone();
    let mut one_probabilities = Vec::with_capacity(n);
    for (p, (lo, hi)) in disagreements.iter().zip(bounds).rev() {
        let left_gap = p - &next;
        let right_gap = &next - p;
        let previous = lo.max(left_gap.max(right_gap));
        debug_assert!(previous <= hi);
        let old_even = &one - &previous;
        let even_to_one = if old_even == zero {
            zero.clone()
        } else {
            (p + &next - &previous) / (&two * old_even)
        };
        let odd_to_one = if previous == zero {
            zero.clone()
        } else {
            (&previous + p - &next) / (&two * &previous)
        };
        one_probabilities.push([even_to_one, odd_to_one]);
        next = previous;
    }
    one_probabilities.reverse();
    Ok(SymmetricCycleLaw { one_probabilities })
}

fn nearest_odd(disagreements: &[BigRational]) -> Vec<bool> {
    let one = BigRational::from_integer(1.into());
    let mut costs = [BigRational::ZERO, BigRational::from_integer(2.into())];
    let mut backtrack = Vec::with_capacity(disagreements.len());
    for p in disagreements {
        let choices = [0, 1].map(|parity| {
            let stay = &costs[parity] + p;
            let flip = &costs[1 - parity] + (&one - p);
            if stay <= flip {
                (stay, false)
            } else {
                (flip, true)
            }
        });
        let [(even, even_bit), (odd, odd_bit)] = choices;
        costs = [even, odd];
        backtrack.push([even_bit, odd_bit]);
    }
    let mut parity = true;
    let mut word: Vec<_> = backtrack
        .into_iter()
        .rev()
        .map(|choice| {
            let bit = choice[usize::from(parity)];
            parity ^= bit;
            bit
        })
        .collect();
    debug_assert!(!parity);
    word.reverse();
    word
}

/// Minimize the priced entrywise L1 distance to the marginals of a joint law.
///
/// Prices are nonnegative. A feasible table has zero cost and is reproduced
/// exactly. Otherwise one cheapest edge is moved away from a closest odd
/// template, and the repaired tables admit the returned joint law.
pub fn repair_symmetric_cycle(
    disagreements: &[BigRational],
    prices: &[BigRational],
) -> Result<SymmetricCycleRepair, CycleRepairError> {
    if prices.len() != disagreements.len() {
        return Err(CycleRepairError::PriceCount {
            expected: disagreements.len(),
            actual: prices.len(),
        });
    }
    if let Some(edge) = prices.iter().position(|p| *p < BigRational::ZERO) {
        return Err(CycleRepairError::NegativePrice { edge });
    }
    let mut repaired_disagreements = disagreements.to_vec();
    let minimum_odd_mass = match symmetric_cycle_law(disagreements) {
        Ok(joint) => {
            return Ok(SymmetricCycleRepair {
                repaired_disagreements,
                joint,
                weighted_l1_distance: BigRational::ZERO,
                obstruction: None,
            });
        }
        Err(CycleFeasibilityError::Infeasible { minimum_odd_mass }) => minimum_odd_mass,
        Err(err) => return Err(CycleRepairError::InvalidCycle(err)),
    };
    let template = nearest_odd(disagreements);
    let changed_edge = (0..prices.len())
        .min_by(|&a, &b| prices[a].cmp(&prices[b]))
        .expect("infeasibility is returned only for a validated cycle");
    if template[changed_edge] {
        repaired_disagreements[changed_edge] -= &minimum_odd_mass;
    } else {
        repaired_disagreements[changed_edge] += &minimum_odd_mass;
    }
    let joint =
        symmetric_cycle_law(&repaired_disagreements).map_err(CycleRepairError::InvalidCycle)?;
    let weighted_l1_distance =
        BigRational::from_integer(2.into()) * &prices[changed_edge] * &minimum_odd_mass;
    Ok(SymmetricCycleRepair {
        repaired_disagreements,
        joint,
        weighted_l1_distance,
        obstruction: Some(OddTemplateRepair {
            template,
            minimum_odd_mass,
            changed_edge,
        }),
    })
}

/// Decompose a symmetric cycle table with the largest possible joint-law weight.
///
/// The residual is a normalized symmetric table. When its weight is positive,
/// its disagreement probabilities are the bits of a closest odd template.
pub fn decompose_symmetric_cycle(
    disagreements: &[BigRational],
) -> Result<CycleContextualDecomposition, CycleFeasibilityError> {
    let contextual_fraction = match symmetric_cycle_law(disagreements) {
        Ok(local) => {
            return Ok(CycleContextualDecomposition {
                contextual_fraction: BigRational::ZERO,
                local_disagreements: disagreements.to_vec(),
                local,
                residual_disagreements: disagreements.to_vec(),
            });
        }
        Err(CycleFeasibilityError::Infeasible { minimum_odd_mass }) => minimum_odd_mass,
        Err(error) => return Err(error),
    };
    let residual_disagreements: Vec<_> = nearest_odd(disagreements)
        .into_iter()
        .map(|bit| BigRational::from_integer(u8::from(bit).into()))
        .collect();
    let one = BigRational::from_integer(1.into());
    let local_mass = &one - &contextual_fraction;
    let local_disagreements = if local_mass == BigRational::ZERO {
        let mut even = residual_disagreements.clone();
        // The zero-weight local component can use the template with its first edge flipped.
        even[0] = &one - &even[0];
        even
    } else {
        disagreements
            .iter()
            .zip(&residual_disagreements)
            .map(|(p, r)| (p - &contextual_fraction * r) / &local_mass)
            .collect()
    };
    let local = symmetric_cycle_law(&local_disagreements)?;
    Ok(CycleContextualDecomposition {
        contextual_fraction,
        local_disagreements,
        local,
        residual_disagreements,
    })
}
