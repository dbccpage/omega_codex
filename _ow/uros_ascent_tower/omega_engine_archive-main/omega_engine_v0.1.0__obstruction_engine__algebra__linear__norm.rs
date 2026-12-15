use serde::{Deserialize, Serialize};

use crate::obstruction_engine::types::gf2::CochainVector;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct StableNormResult {
    pub stable_norm: usize,
    pub min_weight_rep: CochainVector,
    pub exact: bool,
    pub elements_checked: usize,
}

pub trait StableNormBasis {
    fn coboundary_dimension(&self) -> usize;
    fn coboundary_basis(&self) -> &[CochainVector];
    fn coset_elements(&self, representative: &CochainVector) -> Vec<CochainVector>;
}

pub fn stable_norm<B: StableNormBasis>(h1_basis: &B, cochain: &CochainVector) -> StableNormResult {
    let coboundary_dim = h1_basis.coboundary_dimension();

    if coboundary_dim <= 20 {
        stable_norm_exact(h1_basis, cochain)
    } else {
        stable_norm_greedy(h1_basis, cochain)
    }
}

fn stable_norm_exact<B: StableNormBasis>(
    h1_basis: &B,
    cochain: &CochainVector,
) -> StableNormResult {
    let coset = h1_basis.coset_elements(cochain);
    let elements_checked = coset.len();

    let (min_weight_rep, stable_norm) = coset
        .into_iter()
        .min_by_key(|c| c.weight())
        .map(|c| {
            let w = c.weight();
            (c, w)
        })
        .unwrap_or_else(|| (cochain.clone(), cochain.weight()));

    StableNormResult {
        stable_norm,
        min_weight_rep,
        exact: true,
        elements_checked,
    }
}

/// Greedy approximation for stable norm.
fn stable_norm_greedy<B: StableNormBasis>(
    h1_basis: &B,
    cochain: &CochainVector,
) -> StableNormResult {
    let basis = h1_basis.coboundary_basis();

    let mut current = cochain.clone();
    let mut elements_checked = 1usize;

    loop {
        let current_weight = current.weight();

        let improvement = basis.iter().enumerate().find_map(|(idx, basis_vec)| {
            let candidate = current.add(basis_vec);
            if candidate.weight() < current_weight {
                Some((candidate, elements_checked + idx + 1))
            } else {
                None
            }
        });

        match improvement {
            Some((new_cochain, new_count)) => {
                current = new_cochain;
                elements_checked = new_count;
            }
            None => break,
        }
    }

    let final_cochain = current;

    StableNormResult {
        stable_norm: final_cochain.weight(),
        min_weight_rep: final_cochain,
        exact: false,
        elements_checked,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone)]
    struct TinyCoboundaryBasis {
        basis: Vec<CochainVector>,
    }

    impl StableNormBasis for TinyCoboundaryBasis {
        fn coboundary_dimension(&self) -> usize {
            self.basis.len()
        }

        fn coboundary_basis(&self) -> &[CochainVector] {
            &self.basis
        }

        fn coset_elements(&self, representative: &CochainVector) -> Vec<CochainVector> {
            let mut coset = vec![representative.clone()];
            for basis_vec in &self.basis {
                coset.push(representative.add(basis_vec));
            }
            coset
        }
    }

    #[test]
    fn exact_stable_norm_finds_min_weight_representative() {
        let basis = TinyCoboundaryBasis {
            basis: vec![CochainVector::new(vec![0, 1], 4)],
        };
        let representative = CochainVector::new(vec![0, 1, 2], 4);

        let result = stable_norm(&basis, &representative);

        assert!(result.exact);
        assert_eq!(result.stable_norm, 1);
        assert_eq!(result.min_weight_rep.support.cols, vec![2]);
        assert_eq!(result.elements_checked, 2);
    }

    #[test]
    fn gf2_weight_satisfies_triangle_inequality() {
        let left = CochainVector::new(vec![0, 2, 4], 5);
        let right = CochainVector::new(vec![1, 2], 5);
        let sum = left.add(&right);

        assert!(sum.weight() <= left.weight() + right.weight());
        assert_eq!(sum.support.cols, vec![0, 1, 4]);
    }

    #[test]
    fn gf2_weight_homogeneity_for_scalar_zero_and_one() {
        let vector = CochainVector::new(vec![0, 3], 4);
        let zero_scaled = CochainVector::new(Vec::new(), 4);
        let one_scaled = vector.clone();

        assert_eq!(zero_scaled.weight(), 0);
        assert_eq!(one_scaled.weight(), vector.weight());
    }
}
