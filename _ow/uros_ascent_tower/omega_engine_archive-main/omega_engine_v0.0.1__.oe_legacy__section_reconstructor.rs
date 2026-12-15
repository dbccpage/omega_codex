
use nalgebra::DMatrix;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct LocalSection {
    pub label: String,
    pub values: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct CechCover {
    pub sets: Vec<Vec<usize>>,
    pub labels: Vec<String>,
    pub sections: Vec<LocalSection>,
}

impl CechCover {
    pub fn overlap(&self, i: usize, j: usize) -> Vec<usize> {
        let si: std::collections::HashSet<usize> = self.sets[i].iter().copied().collect();
        self.sets[j]
            .iter()
            .filter(|x| si.contains(x))
            .copied()
            .collect()
    }

    pub fn num_sets(&self) -> usize {
        self.sets.len()
    }

    pub fn overlapping_pairs(&self) -> Vec<(usize, usize)> {
        let n = self.num_sets();
        let mut pairs = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                if !self.overlap(i, j).is_empty() {
                    pairs.push((i, j));
                }
            }
        }
        pairs
    }

    pub fn overlapping_triples(&self) -> Vec<(usize, usize, usize)> {
        let n = self.num_sets();
        let mut triples = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                let ij = self.overlap(i, j);
                if ij.is_empty() {
                    continue;
                }
                let ij_set: std::collections::HashSet<usize> = ij.into_iter().collect();
                for k in (j + 1)..n {
                    let has_triple = self.sets[k].iter().any(|x| ij_set.contains(x));
                    if has_triple {
                        triples.push((i, j, k));
                    }
                }
            }
        }
        triples
    }
}

pub fn cech_d0(cover: &CechCover) -> DMatrix<f64> {
    let pairs = cover.overlapping_pairs();
    let n = cover.num_sets();

    if pairs.is_empty() || n == 0 {
        return DMatrix::zeros(1, n.max(1));
    }

    let mut d0 = DMatrix::zeros(pairs.len(), n);
    for (row, &(i, j)) in pairs.iter().enumerate() {
        d0[(row, i)] = -1.0; // -s_i
        d0[(row, j)] = 1.0; // +s_j
    }
    d0
}

pub fn cech_d1(cover: &CechCover) -> DMatrix<f64> {
    let pairs = cover.overlapping_pairs();
    let triples = cover.overlapping_triples();

    if triples.is_empty() || pairs.is_empty() {
        return DMatrix::zeros(1, pairs.len().max(1));
    }

    let mut d1 = DMatrix::zeros(triples.len(), pairs.len());
    for (row, &(i, j, k)) in triples.iter().enumerate() {
        if let Some(ij_idx) = pairs.iter().position(|&(a, b)| a == i && b == j) {
            d1[(row, ij_idx)] = 1.0; // +t_{ij}
        }
        if let Some(ik_idx) = pairs.iter().position(|&(a, b)| a == i && b == k) {
            d1[(row, ik_idx)] = -1.0; // -t_{ik}
        }
        if let Some(jk_idx) = pairs.iter().position(|&(a, b)| a == j && b == k) {
            d1[(row, jk_idx)] = 1.0; // +t_{jk}
        }
    }
    d1
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CechCohomology {
    pub h0: usize,
    pub h1: usize,
    pub d_squared_zero: bool,
    pub d_squared_defect: f64,
}

pub fn compute_cech_cohomology(cover: &CechCover, tolerance: f64) -> CechCohomology {
    let d0 = cech_d0(cover);
    let d1 = cech_d1(cover);

    let d0_nrows = d0.nrows();
    let d0_ncols = d0.ncols();
    let d1_nrows = d1.nrows();
    let d1_ncols = d1.ncols();

    let d_squared_defect;
    let d_squared_zero;
    if d1_ncols == d0_nrows {
        let d_sq = &d1 * &d0;
        d_squared_defect = d_sq.iter().map(|x| x * x).sum::<f64>().sqrt();
        d_squared_zero = d_squared_defect < tolerance;
    } else {
        d_squared_defect = 0.0;
        d_squared_zero = true; // Trivially, no composition possible
    }

    let h0;
    if d0_nrows > 0 && d0_ncols > 0 {
        let svd0 = d0.clone().svd(false, false);
        let rank0 = svd0
            .singular_values
            .iter()
            .filter(|&&s| s > tolerance)
            .count();
        h0 = d0_ncols.saturating_sub(rank0);
    } else {
        h0 = cover.num_sets();
    }

    let h1;
    let pairs = cover.overlapping_pairs();
    if pairs.is_empty() {
        h1 = 0;
    } else {
        let ker_d1;
        if d1_nrows > 0 && d1_ncols > 0 {
            let svd1 = d1.svd(false, false);
            let rank1 = svd1
                .singular_values
                .iter()
                .filter(|&&s| s > tolerance)
                .count();
            ker_d1 = d1_ncols.saturating_sub(rank1);
        } else {
            ker_d1 = pairs.len();
        }

        let im_d0;
        if d0_nrows > 0 && d0_ncols > 0 {
            let svd0 = d0.svd(false, false);
            im_d0 = svd0
                .singular_values
                .iter()
                .filter(|&&s| s > tolerance)
                .count();
        } else {
            im_d0 = 0;
        }

        h1 = ker_d1.saturating_sub(im_d0);
    }

    CechCohomology {
        h0,
        h1,
        d_squared_zero,
        d_squared_defect,
    }
}

pub fn reconstruct_global_section(cover: &CechCover, tolerance: f64) -> Option<Vec<f64>> {
    let cohom = compute_cech_cohomology(cover, tolerance);
    if cohom.h1 > 0 {
        return None; // Obstruction — cannot glue
    }

    let total_points = cover
        .sets
        .iter()
        .flat_map(|s| s.iter())
        .copied()
        .max()
        .map(|m| m + 1)
        .unwrap_or(0);

    let mut global = vec![0.0f64; total_points];
    let mut counts = vec![0usize; total_points];

    for (set_idx, set) in cover.sets.iter().enumerate() {
        for &pt in set {
            if pt < total_points && set_idx < cover.sections.len() {
                let sec = &cover.sections[set_idx];
                let local_idx = set.iter().position(|&p| p == pt);
                if let Some(li) = local_idx {
                    if li < sec.values.len() {
                        global[pt] += sec.values[li];
                        counts[pt] += 1;
                    }
                }
            }
        }
    }

    for (val, &count) in global.iter_mut().zip(counts.iter()) {
        if count > 0 {
            *val /= count as f64;
        }
    }

    Some(global)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_two_overlapping_intervals() {
        let cover = CechCover {
            sets: vec![vec![0, 1, 2], vec![2, 3, 4]],
            labels: vec!["U0".into(), "U1".into()],
            sections: vec![
                LocalSection {
                    label: "s0".into(),
                    values: vec![1.0, 2.0, 3.0],
                },
                LocalSection {
                    label: "s1".into(),
                    values: vec![3.0, 4.0, 5.0],
                },
            ],
        };
        let cohom = compute_cech_cohomology(&cover, 1e-10);
        assert!(cohom.d_squared_zero, "d² = 0 must hold");
        assert_eq!(cohom.h1, 0, "Line cover has H¹ = 0");
    }

    #[test]
    fn test_three_sets_triangular() {
        let cover = CechCover {
            sets: vec![vec![0, 1], vec![1, 2], vec![0, 2]],
            labels: vec!["U0".into(), "U1".into(), "U2".into()],
            sections: vec![
                LocalSection {
                    label: "s0".into(),
                    values: vec![1.0, 2.0],
                },
                LocalSection {
                    label: "s1".into(),
                    values: vec![2.0, 3.0],
                },
                LocalSection {
                    label: "s2".into(),
                    values: vec![1.0, 3.0],
                },
            ],
        };
        let cohom = compute_cech_cohomology(&cover, 1e-10);
        assert!(cohom.d_squared_zero, "d² = 0 must hold");
    }

    #[test]
    fn test_global_section_reconstruction() {
        let cover = CechCover {
            sets: vec![vec![0, 1, 2], vec![2, 3, 4]],
            labels: vec!["U0".into(), "U1".into()],
            sections: vec![
                LocalSection {
                    label: "s0".into(),
                    values: vec![1.0, 2.0, 3.0],
                },
                LocalSection {
                    label: "s1".into(),
                    values: vec![3.0, 4.0, 5.0],
                },
            ],
        };
        let global = reconstruct_global_section(&cover, 1e-10);
        assert!(global.is_some(), "Should reconstruct when H¹ = 0");
        let g = global.unwrap();
        assert_eq!(g.len(), 5);
        assert!((g[0] - 1.0).abs() < 1e-10, "Point 0 = 1.0");
        assert!(
            (g[2] - 3.0).abs() < 1e-10,
            "Overlap point 2 = 3.0 (average)"
        );
        assert!((g[4] - 5.0).abs() < 1e-10, "Point 4 = 5.0");
    }

    #[test]
    fn test_disconnected_cover_h1_zero() {
        let cover = CechCover {
            sets: vec![vec![0, 1], vec![2, 3]],
            labels: vec!["U0".into(), "U1".into()],
            sections: vec![
                LocalSection {
                    label: "s0".into(),
                    values: vec![1.0, 2.0],
                },
                LocalSection {
                    label: "s1".into(),
                    values: vec![3.0, 4.0],
                },
            ],
        };
        let cohom = compute_cech_cohomology(&cover, 1e-10);
        assert_eq!(cohom.h1, 0, "Disjoint cover has H¹ = 0 (no overlaps)");
        assert_eq!(cohom.h0, 2, "Two components → H⁰ = 2");
    }

    #[test]
    fn test_d_squared_is_zero() {
        let cover = CechCover {
            sets: vec![vec![0, 1, 2], vec![1, 2, 3], vec![0, 2, 3]],
            labels: vec!["A".into(), "B".into(), "C".into()],
            sections: vec![
                LocalSection {
                    label: "sA".into(),
                    values: vec![1.0, 2.0, 3.0],
                },
                LocalSection {
                    label: "sB".into(),
                    values: vec![2.0, 3.0, 4.0],
                },
                LocalSection {
                    label: "sC".into(),
                    values: vec![1.0, 3.0, 4.0],
                },
            ],
        };
        let cohom = compute_cech_cohomology(&cover, 1e-10);
        assert!(
            cohom.d_squared_zero,
            "d² = 0 must hold. Defect: {}",
            cohom.d_squared_defect
        );
    }
}
