
use crate::ascent::lambdas::l097::sbe::complex::C64;
use crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AblationResult {
    pub removed_fragment: usize,
    pub entropy_before: f64,
    pub entropy_after: f64,
    pub entropy_delta: f64,
    pub importance: FragmentImportance,
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
pub enum FragmentImportance {
    Structural,
    Decorative,
    Conflicting,
}

pub fn classify_importance(entropy_delta: f64, _full_entropy: f64) -> FragmentImportance {
    if entropy_delta < -0.1 {
        FragmentImportance::Conflicting
    } else if entropy_delta.abs() < 0.05 {
        FragmentImportance::Decorative
    } else {
        FragmentImportance::Structural
    }
}

pub fn remove_fragment(rho: &DensityMatrix, idx: usize) -> DensityMatrix {
    let n = rho.dim;
    assert!(idx < n, "fragment index out of bounds");
    assert!(n > 1, "cannot reduce a 1×1 density matrix");

    let new_dim = n - 1;
    let mut data = vec![C64::ZERO; new_dim * new_dim];

    let mut ri = 0;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    if i == idx {
                        continue;
                    }
                    let mut rj = 0;
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    if j == idx {
                                        continue;
                                    }
                                    data[ri * new_dim + rj] = rho.data[i * n + j];
                                    rj += 1;
                                }
                                None => break,
                            }
                        }
                    }
                    ri += 1;
                }
                None => break,
            }
        }
    }

    let tr: f64 = (0..new_dim).map(|i| data[i * new_dim + i].re).sum();
    if tr > 1e-30 {
        let inv = 1.0 / tr;
        {
            let mut __iter = (&mut data).into_iter();
            loop {
                match __iter.next() {
                    Some(x) => {
                        *x = C64::new(x.re * inv, x.im * inv);
                    }
                    None => break,
                }
            }
        }
    }

    DensityMatrix { dim: new_dim, data }
}

pub fn run_ablation_study(rho: &DensityMatrix) -> Vec<AblationResult> {
    let n = rho.dim;
    if n <= 1 {
        return vec![];
    }

    let entropy_full = rho.von_neumann_entropy();
    let mut results = Vec::with_capacity(n);

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(idx) => {
                    let reduced = remove_fragment(rho, idx);
                    let entropy_reduced = reduced.von_neumann_entropy();
                    let delta = entropy_reduced - entropy_full;

                    results.push(AblationResult {
                        removed_fragment: idx,
                        entropy_before: entropy_full,
                        entropy_after: entropy_reduced,
                        entropy_delta: delta,
                        importance: classify_importance(delta, entropy_full),
                    });
                }
                None => break,
            }
        }
    }

    results.sort_by(|a, b| {
        b.entropy_delta
            .abs()
            .partial_cmp(&a.entropy_delta.abs())
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    results
}

pub fn conflicting_fragments(results: &[AblationResult]) -> Vec<usize> {
    results
        .iter()
        .filter(|r| r.importance == FragmentImportance::Conflicting)
        .map(|r| r.removed_fragment)
        .collect()
}

pub fn structural_fragments(results: &[AblationResult]) -> Vec<usize> {
    results
        .iter()
        .filter(|r| r.importance == FragmentImportance::Structural)
        .map(|r| r.removed_fragment)
        .collect()
}

pub fn decorative_fragments(results: &[AblationResult]) -> Vec<usize> {
    results
        .iter()
        .filter(|r| r.importance == FragmentImportance::Decorative)
        .map(|r| r.removed_fragment)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l097::sbe::complex::C64;
    use crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix;

    #[test]
    fn test_remove_fragment_reduces_dimension() {
        let rho = DensityMatrix::maximally_mixed(4);
        let reduced = remove_fragment(&rho, 1);
        assert_eq!(reduced.dim, 3);
    }

    #[test]
    fn test_remove_fragment_preserves_trace() {
        let rho = DensityMatrix::maximally_mixed(4);
        let reduced = remove_fragment(&rho, 0);
        assert!(
            (reduced.trace() - 1.0).abs() < 1e-10,
            "trace should be renormalized to 1"
        );
    }

    #[test]
    fn test_ablation_study_returns_all_fragments() {
        let rho = DensityMatrix::maximally_mixed(5);
        let results = run_ablation_study(&rho);
        assert_eq!(results.len(), 5, "should have one result per fragment");
    }

    #[test]
    fn test_maximally_mixed_all_equal() {
        let rho = DensityMatrix::maximally_mixed(4);
        let results = run_ablation_study(&rho);
        let first_delta = results[0].entropy_delta;
        {
            let mut __iter = (&results).into_iter();
            loop {
                match __iter.next() {
                    Some(r) => {
                        assert!(
                            (r.entropy_delta - first_delta).abs() < 1e-10,
                            "all fragments in maximally mixed state should have equal delta"
                        );
                    }
                    None => break,
                }
            }
        }
        assert!(
            first_delta < 0.0,
            "removing a fragment should decrease entropy"
        );
    }

    #[test]
    fn test_pure_state_entropy_deltas() {
        let rho = DensityMatrix::pure(&[C64::real(1.0), C64::ZERO, C64::ZERO, C64::ZERO]);
        let results = run_ablation_study(&rho);
        assert_eq!(results.len(), 4);
        {
            let mut __iter = (&results).into_iter();
            loop {
                match __iter.next() {
                    Some(r) => {
                        assert!(
                            r.entropy_before.abs() < 1e-10,
                            "pure state should have zero entropy, got {}",
                            r.entropy_before
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_conflicting_fragments_extraction() {
        let results = vec![
            AblationResult {
                removed_fragment: 0,
                entropy_before: 1.0,
                entropy_after: 0.5,
                entropy_delta: -0.5,
                importance: FragmentImportance::Conflicting,
            },
            AblationResult {
                removed_fragment: 1,
                entropy_before: 1.0,
                entropy_after: 1.3,
                entropy_delta: 0.3,
                importance: FragmentImportance::Structural,
            },
            AblationResult {
                removed_fragment: 2,
                entropy_before: 1.0,
                entropy_after: 1.01,
                entropy_delta: 0.01,
                importance: FragmentImportance::Decorative,
            },
        ];
        assert_eq!(conflicting_fragments(&results), vec![0]);
        assert_eq!(structural_fragments(&results), vec![1]);
        assert_eq!(decorative_fragments(&results), vec![2]);
    }

    #[test]
    fn test_classify_importance_thresholds() {
        assert_eq!(
            classify_importance(-0.2, 1.0),
            FragmentImportance::Conflicting
        );
        assert_eq!(
            classify_importance(0.01, 1.0),
            FragmentImportance::Decorative
        );
        assert_eq!(
            classify_importance(-0.01, 1.0),
            FragmentImportance::Decorative
        );
        assert_eq!(
            classify_importance(0.5, 1.0),
            FragmentImportance::Structural
        );
    }

    #[test]
    fn test_ablation_sorted_by_importance() {
        let rho = DensityMatrix::from_probabilities(&[0.7, 0.1, 0.1, 0.1]);
        let results = run_ablation_study(&rho);
        {
            let mut __iter = (1..results.len()).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            results[i - 1].entropy_delta.abs()
                                >= results[i].entropy_delta.abs() - 1e-12,
                            "results should be sorted by |delta| descending"
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_remove_fragment_each_index() {
        let rho = DensityMatrix::maximally_mixed(3);
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let reduced = remove_fragment(&rho, i);
                        assert_eq!(reduced.dim, 2);
                        assert!((reduced.trace() - 1.0).abs() < 1e-10);
                    }
                    None => break,
                }
            }
        }
    }
}
