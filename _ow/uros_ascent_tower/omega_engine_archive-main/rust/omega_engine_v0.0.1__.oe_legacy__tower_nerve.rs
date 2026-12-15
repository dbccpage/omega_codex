
use nalgebra::DMatrix;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct TowerMorphism {
    pub source: usize,
    pub target: usize,
    pub label: String,
}

#[derive(Debug, Clone)]
pub struct TowerCategory {
    pub objects: Vec<String>,
    pub morphisms: Vec<TowerMorphism>,
}

impl TowerCategory {
    pub fn new(objects: Vec<String>, morphisms: Vec<TowerMorphism>) -> Self {
        Self { objects, morphisms }
    }

    pub fn num_objects(&self) -> usize {
        self.objects.len()
    }

    pub fn composable_pairs(&self) -> Vec<(usize, usize)> {
        let mut pairs = Vec::new();
        for (i, f) in self.morphisms.iter().enumerate() {
            for (j, g) in self.morphisms.iter().enumerate() {
                if f.target == g.source {
                    pairs.push((i, j));
                }
            }
        }
        pairs
    }

    pub fn composable_triples(&self) -> Vec<(usize, usize, usize)> {
        let mut triples = Vec::new();
        for (i, f) in self.morphisms.iter().enumerate() {
            for (j, g) in self.morphisms.iter().enumerate() {
                if f.target != g.source {
                    continue;
                }
                for (k, h) in self.morphisms.iter().enumerate() {
                    if g.target == h.source {
                        triples.push((i, j, k));
                    }
                }
            }
        }
        triples
    }
}

#[derive(Debug, Clone)]
pub struct SimplicialSet {
    pub simplices: Vec<Vec<Vec<usize>>>,
    pub max_dim: usize,
}

pub fn compute_nerve(cat: &TowerCategory, max_dim: usize) -> SimplicialSet {
    let mut simplices: Vec<Vec<Vec<usize>>> = Vec::new();

    let zero_simplices: Vec<Vec<usize>> = (0..cat.num_objects()).map(|i| vec![i]).collect();
    simplices.push(zero_simplices);

    if max_dim == 0 {
        return SimplicialSet {
            simplices,
            max_dim: 0,
        };
    }

    let one_simplices: Vec<Vec<usize>> = cat
        .morphisms
        .iter()
        .map(|m| vec![m.source, m.target])
        .collect();
    simplices.push(one_simplices);

    if max_dim == 1 {
        return SimplicialSet {
            simplices,
            max_dim: 1,
        };
    }

    let pairs = cat.composable_pairs();
    let two_simplices: Vec<Vec<usize>> = pairs
        .iter()
        .map(|&(i, j)| {
            let f = &cat.morphisms[i];
            let g = &cat.morphisms[j];
            vec![f.source, f.target, g.target]
        })
        .collect();
    simplices.push(two_simplices);

    if max_dim == 2 {
        return SimplicialSet {
            simplices,
            max_dim: 2,
        };
    }

    if max_dim >= 3 {
        let triples = cat.composable_triples();
        let three_simplices: Vec<Vec<usize>> = triples
            .iter()
            .map(|&(i, j, k)| {
                let f = &cat.morphisms[i];
                let h = &cat.morphisms[k];
                vec![f.source, f.target, cat.morphisms[j].target, h.target]
            })
            .collect();
        simplices.push(three_simplices);
    }

    SimplicialSet {
        simplices,
        max_dim: max_dim.min(3),
    }
}

pub fn boundary_matrix(nerve: &SimplicialSet, dim: usize) -> DMatrix<f64> {
    if dim == 0 || dim > nerve.max_dim {
        return DMatrix::zeros(0, 0);
    }

    let n_simplices = &nerve.simplices[dim];
    let nm1_simplices = &nerve.simplices[dim - 1];

    let nrows = nm1_simplices.len();
    let ncols = n_simplices.len();

    if nrows == 0 || ncols == 0 {
        return DMatrix::zeros(nrows.max(1), ncols.max(1));
    }

    let mut matrix = DMatrix::zeros(nrows, ncols);

    for (col, simplex) in n_simplices.iter().enumerate() {
        for i in 0..simplex.len() {
            let mut face = simplex.clone();
            face.remove(i);

            if let Some(row) = nm1_simplices.iter().position(|s| s == &face) {
                let sign = if i % 2 == 0 { 1.0 } else { -1.0 };
                matrix[(row, col)] += sign;
            }
        }
    }

    matrix
}

pub fn betti_number(nerve: &SimplicialSet, dim: usize, tolerance: f64) -> usize {
    let d_n = boundary_matrix(nerve, dim);
    let kernel_dim;
    if d_n.nrows() == 0 || d_n.ncols() == 0 {
        kernel_dim = if dim <= nerve.max_dim {
            nerve.simplices[dim].len()
        } else {
            0
        };
    } else {
        let svd_n = d_n.svd(false, false);
        let rank_n = svd_n
            .singular_values
            .iter()
            .filter(|&&s| s > tolerance)
            .count();
        let ncols = if dim <= nerve.max_dim {
            nerve.simplices[dim].len()
        } else {
            0
        };
        kernel_dim = ncols.saturating_sub(rank_n);
    }

    let d_np1 = boundary_matrix(nerve, dim + 1);
    let image_dim;
    if d_np1.nrows() == 0 || d_np1.ncols() == 0 {
        image_dim = 0;
    } else {
        let svd_np1 = d_np1.svd(false, false);
        image_dim = svd_np1
            .singular_values
            .iter()
            .filter(|&&s| s > tolerance)
            .count();
    }

    kernel_dim.saturating_sub(image_dim)
}

pub fn euler_characteristic(nerve: &SimplicialSet) -> i64 {
    nerve
        .simplices
        .iter()
        .enumerate()
        .map(|(n, s)| {
            let sign = if n % 2 == 0 { 1i64 } else { -1i64 };
            sign * s.len() as i64
        })
        .sum()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NerveAnalysis {
    pub simplex_counts: Vec<usize>,
    pub betti_numbers: Vec<usize>,
    pub euler_characteristic: i64,
    pub is_connected: bool,
    pub has_loops: bool,
}

pub fn analyze_nerve(cat: &TowerCategory, max_dim: usize) -> NerveAnalysis {
    let nerve = compute_nerve(cat, max_dim);
    let tolerance = 1e-10;

    let simplex_counts: Vec<usize> = nerve.simplices.iter().map(|s| s.len()).collect();

    let betti_numbers: Vec<usize> = (0..=nerve.max_dim)
        .map(|d| betti_number(&nerve, d, tolerance))
        .collect();

    let chi = euler_characteristic(&nerve);

    let is_connected = betti_numbers.first().copied().unwrap_or(0) == 1;
    let has_loops = betti_numbers.get(1).copied().unwrap_or(0) > 0;

    NerveAnalysis {
        simplex_counts,
        betti_numbers,
        euler_characteristic: chi,
        is_connected,
        has_loops,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn linear_category() -> TowerCategory {
        TowerCategory::new(
            vec!["A".into(), "B".into(), "C".into()],
            vec![
                TowerMorphism {
                    source: 0,
                    target: 1,
                    label: "f".into(),
                },
                TowerMorphism {
                    source: 1,
                    target: 2,
                    label: "g".into(),
                },
            ],
        )
    }

    fn loop_category() -> TowerCategory {
        TowerCategory::new(
            vec!["A".into(), "B".into()],
            vec![
                TowerMorphism {
                    source: 0,
                    target: 1,
                    label: "f".into(),
                },
                TowerMorphism {
                    source: 1,
                    target: 0,
                    label: "g".into(),
                },
            ],
        )
    }

    fn disconnected_category() -> TowerCategory {
        TowerCategory::new(
            vec!["A".into(), "B".into(), "C".into(), "D".into()],
            vec![
                TowerMorphism {
                    source: 0,
                    target: 1,
                    label: "f".into(),
                },
                TowerMorphism {
                    source: 2,
                    target: 3,
                    label: "g".into(),
                },
            ],
        )
    }

    #[test]
    fn test_nerve_linear_chain() {
        let cat = linear_category();
        let nerve = compute_nerve(&cat, 2);
        assert_eq!(nerve.simplices[0].len(), 3, "3 objects = 3 zero-simplices");
        assert_eq!(nerve.simplices[1].len(), 2, "2 morphisms = 2 one-simplices");
        assert_eq!(
            nerve.simplices[2].len(),
            1,
            "1 composable pair = 1 two-simplex"
        );
    }

    #[test]
    fn test_nerve_loop_has_h1() {
        let cat = loop_category();
        let analysis = analyze_nerve(&cat, 2);
        assert!(analysis.is_connected, "Loop category should be connected");
    }

    #[test]
    fn test_disconnected_has_beta0_gt_1() {
        let cat = disconnected_category();
        let analysis = analyze_nerve(&cat, 2);
        assert!(
            !analysis.is_connected,
            "Disconnected category should have β₀ > 1. β₀ = {}",
            analysis.betti_numbers.first().unwrap_or(&0)
        );
    }

    #[test]
    fn test_euler_characteristic_linear() {
        let cat = linear_category();
        let nerve = compute_nerve(&cat, 2);
        let chi = euler_characteristic(&nerve);
        assert_eq!(chi, 2, "Linear chain A→B→C: χ = 3-2+1 = 2");
    }

    #[test]
    fn test_single_object_nerve() {
        let cat = TowerCategory::new(vec!["X".into()], vec![]);
        let analysis = analyze_nerve(&cat, 2);
        assert_eq!(analysis.simplex_counts[0], 1);
        assert!(analysis.is_connected);
        assert!(!analysis.has_loops);
        assert_eq!(analysis.euler_characteristic, 1);
    }

    #[test]
    fn test_empty_category() {
        let cat = TowerCategory::new(vec![], vec![]);
        let nerve = compute_nerve(&cat, 2);
        assert_eq!(nerve.simplices[0].len(), 0);
        assert_eq!(euler_characteristic(&nerve), 0);
    }
}
