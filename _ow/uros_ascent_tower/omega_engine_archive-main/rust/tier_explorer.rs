// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l125__tier_explorer.rs bytes=2551 sha256=df6251a4c30fd9d852abe442bfcaba7d870216cca4fc5117e17b7526790eae3d
//! L125 — Tier Explorer (Mathematical Stratification)
//!
//! **Operator:** Computes rank functions and stratification given
//! a set of constraints (poset/lattice levels).
//!
//! ```text
//! stratify: (Poset) → RankMap
//! ```

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PartialOrder {
    pub elements: HashSet<u32>,
    /// element -> strictly larger elements
    pub covers: HashMap<u32, HashSet<u32>>,
}

/// Compute maximum chain length to elements (stratification tiers)
/// assumes DAG
pub fn compute_tiers(order: &PartialOrder) -> HashMap<u32, usize> {
    let mut in_degree: HashMap<u32, usize> = HashMap::new();
    for &elem in &order.elements {
        in_degree.insert(elem, 0);
    }
    for targets in order.covers.values() {
        for &t in targets {
            *in_degree.entry(t).or_insert(0) += 1;
        }
    }

    let mut tiers: HashMap<u32, usize> = HashMap::new();
    let mut queue = Vec::new();

    for (&node, &deg) in &in_degree {
        if deg == 0 {
            queue.push(node);
            tiers.insert(node, 0);
        }
    }

    while !queue.is_empty() {
        let mut next_queue = Vec::new();
        for node in queue {
            let current_tier = tiers[&node];
            if let Some(children) = order.covers.get(&node) {
                for &child in children {
                    let d = in_degree.get_mut(&child).unwrap();
                    *d -= 1;

                    let child_tier = tiers.entry(child).or_insert(0);
                    *child_tier = (*child_tier).max(current_tier + 1);

                    if *d == 0 {
                        next_queue.push(child);
                    }
                }
            }
        }
        queue = next_queue;
    }

    tiers
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stratification() {
        let mut covers = HashMap::new();
        covers.insert(1, vec![2, 3].into_iter().collect());
        covers.insert(2, vec![4].into_iter().collect());
        covers.insert(3, vec![4].into_iter().collect());

        let po = PartialOrder {
            elements: vec![1, 2, 3, 4].into_iter().collect(),
            covers,
        };

        let tiers = compute_tiers(&po);
        assert_eq!(tiers[&1], 0);
        assert_eq!(tiers[&2], 1);
        assert_eq!(tiers[&3], 1);
        assert_eq!(tiers[&4], 2);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l125__tier_explorer.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__tier_explorer.rs bytes=2177 sha256=e0bc867c67595d13c0a60999919484c66140f26b8862976293baeacb8d0e00a0

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PartialOrder {
    pub elements: HashSet<u32>,
    pub covers: HashMap<u32, HashSet<u32>>,
}

pub fn compute_tiers(order: &PartialOrder) -> HashMap<u32, usize> {
    let mut in_degree: HashMap<u32, usize> = HashMap::new();
    for &elem in &order.elements {
        in_degree.insert(elem, 0);
    }
    for targets in order.covers.values() {
        for &t in targets {
            *in_degree.entry(t).or_insert(0) += 1;
        }
    }

    let mut tiers: HashMap<u32, usize> = HashMap::new();
    let mut queue = Vec::new();

    for (&node, &deg) in &in_degree {
        if deg == 0 {
            queue.push(node);
            tiers.insert(node, 0);
        }
    }

    while !queue.is_empty() {
        let mut next_queue = Vec::new();
        for node in queue {
            let current_tier = tiers[&node];
            if let Some(children) = order.covers.get(&node) {
                for &child in children {
                    let d = in_degree.get_mut(&child).unwrap();
                    *d -= 1;

                    let child_tier = tiers.entry(child).or_insert(0);
                    *child_tier = (*child_tier).max(current_tier + 1);

                    if *d == 0 {
                        next_queue.push(child);
                    }
                }
            }
        }
        queue = next_queue;
    }

    tiers
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stratification() {
        let mut covers = HashMap::new();
        covers.insert(1, vec![2, 3].into_iter().collect());
        covers.insert(2, vec![4].into_iter().collect());
        covers.insert(3, vec![4].into_iter().collect());

        let po = PartialOrder {
            elements: vec![1, 2, 3, 4].into_iter().collect(),
            covers,
        };

        let tiers = compute_tiers(&po);
        assert_eq!(tiers[&1], 0);
        assert_eq!(tiers[&2], 1);
        assert_eq!(tiers[&3], 1);
        assert_eq!(tiers[&4], 2);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__tier_explorer.rs
