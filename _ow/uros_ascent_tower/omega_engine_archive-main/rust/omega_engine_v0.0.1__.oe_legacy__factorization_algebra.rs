
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::ascent::lambdas::l097_1::dgla::{DGLAElement, DGLA};

pub type Region = BTreeSet<usize>;

pub fn regions_disjoint(a: &Region, b: &Region) -> bool {
    a.is_disjoint(b)
}

pub fn pairwise_disjoint(regions: &[Region]) -> bool {
    let n = regions.len();
    (0..n)
        .flat_map(|i| ((i + 1)..n).map(move |j| (i, j)))
        .all(|(i, j)| regions[i].is_disjoint(&regions[j]))
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Observable {
    pub region: Region,
    pub degree: i32,
    pub components: Vec<f64>,
    pub parity: u8,
}

impl Observable {
    pub fn new(region: Region, degree: i32, components: Vec<f64>, parity: u8) -> Self {
        Self {
            region,
            degree,
            components,
            parity: parity & 1,
        }
    }

    pub fn zero(region: Region, degree: i32, dim: usize) -> Self {
        Self {
            region,
            degree,
            components: vec![0.0; dim],
            parity: 0,
        }
    }

    pub fn is_zero(&self, tol: f64) -> bool {
        self.components.iter().all(|c| c.abs() < tol)
    }

    pub fn norm(&self) -> f64 {
        self.components.iter().map(|c| c * c).sum::<f64>().sqrt()
    }

    pub fn dim(&self) -> usize {
        self.components.len()
    }

    pub fn koszul_sign(&self, other: &Self) -> f64 {
        let exp = (self.degree.rem_euclid(2)) * (other.degree.rem_euclid(2));
        if exp == 0 {
            1.0
        } else {
            -1.0
        }
    }

    pub fn to_dgla_element(&self) -> DGLAElement {
        DGLAElement::new(self.degree, self.components.clone())
    }

    pub fn scale(&self, s: f64) -> Self {
        Self {
            region: self.region.clone(),
            degree: self.degree,
            components: self.components.iter().map(|c| c * s).collect(),
            parity: self.parity,
        }
    }

    pub fn add(&self, other: &Self) -> Option<Self> {
        if self.region != other.region || self.degree != other.degree {
            return None;
        }
        if self.components.len() != other.components.len() {
            return None;
        }
        Some(Self {
            region: self.region.clone(),
            degree: self.degree,
            components: self
                .components
                .iter()
                .zip(other.components.iter())
                .map(|(a, b)| a + b)
                .collect(),
            parity: self.parity ^ other.parity, // XOR for Z₂
        })
    }
}

impl fmt::Display for Observable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Obs(region={:?}, deg={}, ||={:.4}, p={})",
            self.region,
            self.degree,
            self.norm(),
            if self.parity == 0 { "even" } else { "odd" }
        )
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StructureMap {
    pub source_regions: Vec<Region>,
    pub target_region: Region,
    pub coefficients: Vec<Vec<f64>>,
    pub degree_shift: i32,
}

impl StructureMap {
    pub fn is_valid(&self) -> bool {
        if !pairwise_disjoint(&self.source_regions) {
            return false;
        }
        self.source_regions
            .iter()
            .all(|src| src.is_subset(&self.target_region))
    }

    pub fn apply(&self, inputs: &[Observable]) -> Option<Observable> {
        if !self.is_valid() {
            return None;
        }
        if inputs.len() != self.source_regions.len() {
            return None;
        }
        let regions_match = inputs
            .iter()
            .zip(self.source_regions.iter())
            .all(|(obs, expected_region)| &obs.region == expected_region);
        if !regions_match {
            return None;
        }

        let tensor = tensor_product_components(inputs);

        if self.coefficients.is_empty() {
            return None;
        }
        let target_dim = self.coefficients.len();
        let source_dim = tensor.len();

        let result: Option<Vec<f64>> = self
            .coefficients
            .iter()
            .map(|row| {
                if row.len() != source_dim {
                    None
                } else {
                    Some(
                        row.iter()
                            .zip(tensor.iter())
                            .map(|(coeff, t)| coeff * t)
                            .sum(),
                    )
                }
            })
            .collect();

        let result = result?;

        let total_degree: i32 = inputs.iter().map(|o| o.degree).sum::<i32>() + self.degree_shift;
        let total_parity: u8 = inputs.iter().map(|o| o.parity).fold(0u8, |acc, p| acc ^ p);

        Some(Observable {
            region: self.target_region.clone(),
            degree: total_degree,
            components: result,
            parity: total_parity,
        })
    }
}

fn tensor_product_components(observables: &[Observable]) -> Vec<f64> {
    if observables.is_empty() {
        return vec![1.0]; // unit
    }
    if observables.len() == 1 {
        return observables[0].components.clone();
    }

    observables[1..]
        .iter()
        .fold(observables[0].components.clone(), |acc, obs| {
            acc.iter()
                .flat_map(|&r| obs.components.iter().map(move |&c| r * c))
                .collect()
        })
}

#[derive(Debug, Clone, PartialEq)]
pub enum FactorizationError {
    RegionsNotDisjoint,
    RegionNotContained,
    NoStructureMap,
    DimensionMismatch { expected: usize, got: usize },
    DifferentialNotNilpotent,
    AssociativityViolation(String),
    LocalityViolation,
}

impl fmt::Display for FactorizationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FactorizationError::RegionsNotDisjoint => write!(f, "Regions are not disjoint"),
            FactorizationError::RegionNotContained => {
                write!(f, "Source region not contained in target")
            }
            FactorizationError::NoStructureMap => write!(f, "No structure map for configuration"),
            FactorizationError::DimensionMismatch { expected, got } => {
                write!(f, "Dimension mismatch: expected {expected}, got {got}")
            }
            FactorizationError::DifferentialNotNilpotent => write!(f, "d² ≠ 0"),
            FactorizationError::AssociativityViolation(msg) => {
                write!(f, "Associativity violation: {msg}")
            }
            FactorizationError::LocalityViolation => write!(f, "Locality axiom violated"),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FactorizationAlgebra {
    pub name: String,

    pub manifold: Region,

    pub region_dims: BTreeMap<Vec<usize>, usize>,

    pub differentials: BTreeMap<Vec<usize>, BTreeMap<i32, Vec<Vec<f64>>>>,

    pub structure_maps: Vec<StructureMap>,
}

fn region_key(r: &Region) -> Vec<usize> {
    r.iter().copied().collect()
}

impl FactorizationAlgebra {
    pub fn new(name: &str, manifold: Region) -> Self {
        Self {
            name: name.to_string(),
            manifold,
            region_dims: BTreeMap::new(),
            differentials: BTreeMap::new(),
            structure_maps: Vec::new(),
        }
    }

    pub fn register_region(&mut self, region: &Region, dim: usize) {
        self.region_dims.insert(region_key(region), dim);
    }

    pub fn set_differential(&mut self, region: &Region, degree: i32, d_matrix: Vec<Vec<f64>>) {
        self.differentials
            .entry(region_key(region))
            .or_default()
            .insert(degree, d_matrix);
    }

    pub fn add_structure_map(&mut self, map: StructureMap) -> Result<(), FactorizationError> {
        if !map.is_valid() {
            if !pairwise_disjoint(&map.source_regions) {
                return Err(FactorizationError::RegionsNotDisjoint);
            }
            return Err(FactorizationError::RegionNotContained);
        }
        self.structure_maps.push(map);
        Ok(())
    }

    pub fn differential(&self, obs: &Observable) -> Option<Observable> {
        let key = region_key(&obs.region);
        let d_maps = self.differentials.get(&key)?;
        let d_matrix = d_maps.get(&obs.degree)?;

        if d_matrix.is_empty() {
            return Some(Observable::zero(obs.region.clone(), obs.degree + 1, 0));
        }

        let target_dim = d_matrix.len();
        let source_dim = d_matrix[0].len();

        if obs.components.len() != source_dim {
            return None;
        }

        let result: Vec<f64> = d_matrix
            .iter()
            .map(|row| {
                row.iter()
                    .zip(obs.components.iter())
                    .map(|(m, c)| m * c)
                    .sum()
            })
            .collect();

        Some(Observable {
            region: obs.region.clone(),
            degree: obs.degree + 1,
            components: result,
            parity: obs.parity,
        })
    }

    pub fn verify_d_squared(&self, obs: &Observable, tol: f64) -> bool {
        if let Some(d_obs) = self.differential(obs) {
            if let Some(dd_obs) = self.differential(&d_obs) {
                return dd_obs.is_zero(tol);
            }
            return true;
        }
        true
    }

    pub fn factorization_product(
        &self,
        inputs: &[Observable],
        target: &Region,
    ) -> Result<Observable, FactorizationError> {
        let input_regions: Vec<Region> = inputs.iter().map(|o| o.region.clone()).collect();

        if !pairwise_disjoint(&input_regions) {
            return Err(FactorizationError::RegionsNotDisjoint);
        }

        if !input_regions.iter().all(|r| r.is_subset(target)) {
            return Err(FactorizationError::RegionNotContained);
        }

        self.structure_maps
            .iter()
            .find(|smap| &smap.target_region == target && smap.source_regions == input_regions)
            .and_then(|smap| smap.apply(inputs))
            .ok_or(FactorizationError::NoStructureMap)
    }

    pub fn inclusion(
        &self,
        obs: &Observable,
        target: &Region,
    ) -> Result<Observable, FactorizationError> {
        self.factorization_product(&[obs.clone()], target)
    }

    pub fn verify_locality(
        &self,
        obs: &Observable,
        middle: &Region,
        outer: &Region,
        tol: f64,
    ) -> Result<bool, FactorizationError> {
        let direct = self.inclusion(obs, outer)?;
        let via_middle = self.inclusion(obs, middle)?;
        let indirect = self.inclusion(&via_middle, outer)?;

        if direct.components.len() != indirect.components.len() {
            return Err(FactorizationError::DimensionMismatch {
                expected: direct.components.len(),
                got: indirect.components.len(),
            });
        }

        let agrees = direct
            .components
            .iter()
            .zip(indirect.components.iter())
            .all(|(a, b)| (a - b).abs() < tol);

        Ok(agrees)
    }

    pub fn verify_associativity(
        &self,
        obs1: &Observable,
        obs2: &Observable,
        obs3: &Observable,
        intermediate_12: &Region,
        intermediate_23: &Region,
        target: &Region,
        tol: f64,
    ) -> Result<bool, FactorizationError> {
        let prod_12 = self.factorization_product(&[obs1.clone(), obs2.clone()], intermediate_12)?;
        let result_1 = self.factorization_product(&[prod_12, obs3.clone()], target)?;

        let prod_23 = self.factorization_product(&[obs2.clone(), obs3.clone()], intermediate_23)?;
        let result_2 = self.factorization_product(&[obs1.clone(), prod_23], target)?;

        if result_1.components.len() != result_2.components.len() {
            return Err(FactorizationError::DimensionMismatch {
                expected: result_1.components.len(),
                got: result_2.components.len(),
            });
        }

        let agrees = result_1
            .components
            .iter()
            .zip(result_2.components.iter())
            .all(|(a, b)| (a - b).abs() < tol);

        Ok(agrees)
    }

    pub fn global_dim(&self) -> Option<usize> {
        self.region_dims.get(&region_key(&self.manifold)).copied()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FactorizationDGLA {
    pub algebra: FactorizationAlgebra,

    pub bv_operator: BTreeMap<i32, Vec<Vec<f64>>>,

    pub product: Vec<Vec<Vec<f64>>>,
}

impl FactorizationDGLA {
    pub fn new(
        algebra: FactorizationAlgebra,
        bv_operator: BTreeMap<i32, Vec<Vec<f64>>>,
        product: Vec<Vec<Vec<f64>>>,
    ) -> Self {
        Self {
            algebra,
            bv_operator,
            product,
        }
    }

    fn apply_bv(&self, x: &DGLAElement) -> DGLAElement {
        if let Some(bv_matrix) = self.bv_operator.get(&x.degree) {
            if bv_matrix.is_empty() {
                return DGLAElement::zero(x.degree - 1, 0);
            }
            let target_dim = bv_matrix.len();
            let source_dim = bv_matrix[0].len();
            if x.components.len() != source_dim {
                return DGLAElement::zero(x.degree - 1, target_dim);
            }
            let result: Vec<f64> = bv_matrix
                .iter()
                .map(|row| {
                    row.iter()
                        .zip(x.components.iter())
                        .map(|(m, c)| m * c)
                        .sum()
                })
                .collect();
            DGLAElement::new(x.degree - 1, result)
        } else {
            DGLAElement::zero(x.degree - 1, 0)
        }
    }

    fn multiply(&self, x: &DGLAElement, y: &DGLAElement) -> DGLAElement {
        let dim = self.product.len();
        if x.components.len() != dim || y.components.len() != dim {
            return DGLAElement::zero(x.degree + y.degree, dim);
        }
        let result: Vec<f64> = (0..dim)
            .map(|k| {
                (0..dim)
                    .flat_map(|i| (0..dim).map(move |j| (i, j)))
                    .map(|(i, j)| self.product[k][i][j] * x.components[i] * y.components[j])
                    .sum()
            })
            .collect();
        DGLAElement::new(x.degree + y.degree, result)
    }

    pub fn verify_bv_squared(&self, x: &DGLAElement, tol: f64) -> bool {
        let bv_x = self.apply_bv(x);
        let bv_bv_x = self.apply_bv(&bv_x);
        bv_bv_x.is_zero(tol)
    }

    pub fn dim(&self) -> usize {
        self.product.len()
    }

    pub fn mc_curvature(&self, alpha: &DGLAElement) -> DGLAElement {
        let d_alpha = self.differential(alpha);
        let bracket = self.bracket(alpha, alpha);
        let half_bracket = bracket.scale(0.5);

        let deg = d_alpha.degree;
        let dim = d_alpha.components.len().max(half_bracket.components.len());

        let result: Vec<f64> = (0..dim)
            .map(|i| {
                let d_val = d_alpha.components.get(i).copied().unwrap_or(0.0);
                let b_val = half_bracket.components.get(i).copied().unwrap_or(0.0);
                d_val + b_val
            })
            .collect();

        DGLAElement::new(deg, result)
    }

    pub fn classify_mc(&self, alpha: &DGLAElement, tol: f64) -> (bool, f64) {
        let curv = self.mc_curvature(alpha);
        let norm = curv.norm();
        (norm < tol, norm)
    }
}

impl DGLA for FactorizationDGLA {
    fn differential(&self, x: &DGLAElement) -> DGLAElement {
        let obs = Observable::new(
            self.algebra.manifold.clone(),
            x.degree,
            x.components.clone(),
            0,
        );
        if let Some(d_obs) = self.algebra.differential(&obs) {
            DGLAElement::new(d_obs.degree, d_obs.components)
        } else {
            DGLAElement::zero(x.degree + 1, x.components.len())
        }
    }

    fn bracket(&self, x: &DGLAElement, y: &DGLAElement) -> DGLAElement {
        let xy = self.multiply(x, y);
        let bv_xy = self.apply_bv(&xy);

        let bv_x = self.apply_bv(x);
        let bv_x_y = self.multiply(&bv_x, y);

        let sign = DGLAElement::degree_sign(x.degree);
        let bv_y = self.apply_bv(y);
        let x_bv_y = self.multiply(x, &bv_y).scale(sign);

        let result_degree = x.degree + y.degree - 1; // bracket has degree -1 shift
        let dim = bv_xy
            .components
            .len()
            .max(bv_x_y.components.len())
            .max(x_bv_y.components.len());

        let result: Vec<f64> = (0..dim)
            .map(|i| {
                let bv_xy_val = bv_xy.components.get(i).copied().unwrap_or(0.0);
                let bv_x_y_val = bv_x_y.components.get(i).copied().unwrap_or(0.0);
                let x_bv_y_val = x_bv_y.components.get(i).copied().unwrap_or(0.0);
                bv_xy_val - bv_x_y_val - x_bv_y_val
            })
            .collect();

        DGLAElement::new(result_degree, result)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FactorizationHomology {
    pub betti_numbers: Vec<usize>,
    pub euler_characteristic: i64,
    pub sign_free: bool,
    pub sign_sectors: u64,
}

impl FactorizationHomology {
    pub fn compute(fa: &FactorizationAlgebra, max_degree: i32) -> Self {
        let manifold_key = region_key(&fa.manifold);
        let d_maps = fa.differentials.get(&manifold_key);

        let betti_numbers: Vec<usize> = if let Some(d_maps) = d_maps {
            (0..=max_degree)
                .map(|deg| {
                    let kernel_dim = d_maps
                        .get(&deg)
                        .map(|d_current| {
                            let dim_n = fa.region_dims.get(&manifold_key).copied().unwrap_or(0);
                            let rank = matrix_rank(d_current, 1e-10);
                            dim_n.saturating_sub(rank)
                        })
                        .unwrap_or_else(|| fa.region_dims.get(&manifold_key).copied().unwrap_or(0));

                    let image_dim = if deg > 0 {
                        d_maps
                            .get(&(deg - 1))
                            .map(|d_prev| matrix_rank(d_prev, 1e-10))
                            .unwrap_or(0)
                    } else {
                        0
                    };

                    kernel_dim.saturating_sub(image_dim)
                })
                .collect()
        } else {
            let dim = fa.region_dims.get(&manifold_key).copied().unwrap_or(0);
            vec![dim]
        };

        let euler_characteristic: i64 = betti_numbers
            .iter()
            .enumerate()
            .map(|(k, &b)| if k % 2 == 0 { b as i64 } else { -(b as i64) })
            .sum();

        let beta_1 = betti_numbers.get(1).copied().unwrap_or(0);

        let sign_free = beta_1 == 0;
        let sign_sectors = if beta_1 <= 63 {
            1u64 << beta_1
        } else {
            u64::MAX
        };

        Self {
            betti_numbers,
            euler_characteristic,
            sign_free,
            sign_sectors,
        }
    }

    pub fn verdict(&self) -> &'static str {
        if self.sign_free {
            "Stoquastic"
        } else if self.betti_numbers.len() > 1 && self.betti_numbers[1] <= 4 {
            "SectorStoquastic"
        } else {
            "Irreducible"
        }
    }
}

fn matrix_rank(matrix: &[Vec<f64>], tol: f64) -> usize {
    if matrix.is_empty() {
        return 0;
    }
    let rows = matrix.len();
    let cols = matrix[0].len();
    let mut m: Vec<Vec<f64>> = matrix.to_vec();

    (0..cols)
        .scan(0usize, |rank, col| {
            let pivot_row =
                (*rank..rows).find(|&row| m[row].len() > col && m[row][col].abs() > tol);

            if let Some(pivot_row) = pivot_row {
                m.swap(*rank, pivot_row);
                let pivot_val = m[*rank][col];

                let rank_row = m[*rank].clone();
                m.iter_mut()
                    .enumerate()
                    .filter(|(row, _)| *row != *rank)
                    .filter(|(_, r)| r.len() > col && r[col].abs() > tol)
                    .for_each(|(_, r)| {
                        let factor = r[col] / pivot_val;
                        (col..cols.min(r.len())).for_each(|c| {
                            let rank_val = rank_row.get(c).copied().unwrap_or(0.0);
                            r[c] -= factor * rank_val;
                        });
                    });

                *rank += 1;
                Some(1usize)
            } else {
                Some(0usize)
            }
        })
        .sum()
}

pub fn from_lattice(
    n_sites: usize,
    edges: &[(usize, usize)],
    edge_signs: Option<&[u8]>,
) -> FactorizationAlgebra {
    let manifold: Region = (0..n_sites).collect();
    let mut fa = FactorizationAlgebra::new("lattice_fsp", manifold.clone());

    let vertex_dim = 2;
    (0..n_sites).for_each(|v| {
        let region: Region = [v].into_iter().collect();
        fa.register_region(&region, vertex_dim);
    });

    let edge_dim = 4;
    edges.iter().enumerate().for_each(|(idx, &(u, v))| {
        let region: Region = [u, v].into_iter().collect();
        fa.register_region(&region, edge_dim);

        let sign = edge_signs
            .and_then(|signs| signs.get(idx))
            .map(|&s| if s == 1 { -1.0 } else { 1.0 })
            .unwrap_or(1.0);

        let d = vec![
            vec![sign, 0.0, 0.0, 0.0],
            vec![0.0, -sign, 0.0, 0.0],
            vec![0.0, 0.0, -sign, 0.0],
            vec![0.0, 0.0, 0.0, sign],
        ];
        fa.set_differential(&region, 0, d);

        let smap = StructureMap {
            source_regions: vec![[u].into_iter().collect(), [v].into_iter().collect()],
            target_region: region,
            coefficients: {
                vec![
                    vec![1.0, 0.0, 0.0, 0.0],  // e_0 <- |up>x|up>
                    vec![0.0, 1.0, 0.0, 0.0],  // e_1 <- |up>x|down>
                    vec![0.0, 0.0, sign, 0.0], // e_2 <- |down>x|up> (sign from anticommutation)
                    vec![0.0, 0.0, 0.0, 1.0],  // e_3 <- |down>x|down>
                ]
            },
            degree_shift: 0,
        };
        let _ = fa.add_structure_map(smap);
    });

    let global_dim = 1 << n_sites.min(20); // 2^n for spin basis, capped
    fa.register_region(&manifold, global_dim);

    fa
}

pub fn free_fermion_algebra(n_sites: usize, edges: &[(usize, usize)]) -> FactorizationAlgebra {
    from_lattice(n_sites, edges, None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_region_disjointness() {
        let a: Region = [0, 1, 2].into_iter().collect();
        let b: Region = [3, 4, 5].into_iter().collect();
        let c: Region = [2, 3].into_iter().collect();

        assert!(regions_disjoint(&a, &b));
        assert!(!regions_disjoint(&a, &c));
    }

    #[test]
    fn test_pairwise_disjoint() {
        let regions = vec![
            [0, 1].into_iter().collect(),
            [2, 3].into_iter().collect(),
            [4, 5].into_iter().collect(),
        ];
        assert!(pairwise_disjoint(&regions));

        let overlapping = vec![[0, 1].into_iter().collect(), [1, 2].into_iter().collect()];
        assert!(!pairwise_disjoint(&overlapping));
    }

    #[test]
    fn test_observable_creation() {
        let region: Region = [0, 1].into_iter().collect();
        let obs = Observable::new(region.clone(), 0, vec![1.0, 0.0], 0);

        assert_eq!(obs.degree, 0);
        assert_eq!(obs.parity, 0);
        assert!((obs.norm() - 1.0).abs() < 1e-10);
        assert!(!obs.is_zero(1e-10));

        let zero = Observable::zero(region, 0, 2);
        assert!(zero.is_zero(1e-10));
    }

    #[test]
    fn test_koszul_sign() {
        let even = Observable::new([0].into_iter().collect(), 0, vec![1.0], 0);
        let odd = Observable::new([1].into_iter().collect(), 1, vec![1.0], 1);

        assert!((even.koszul_sign(&even) - 1.0).abs() < 1e-10);
        assert!((even.koszul_sign(&odd) - 1.0).abs() < 1e-10);
        assert!((odd.koszul_sign(&odd) - (-1.0)).abs() < 1e-10);
    }

    #[test]
    fn test_tensor_product() {
        let obs1 = Observable::new([0].into_iter().collect(), 0, vec![1.0, 2.0], 0);
        let obs2 = Observable::new([1].into_iter().collect(), 0, vec![3.0, 4.0], 0);

        let tensor = tensor_product_components(&[obs1, obs2]);
        assert_eq!(tensor, vec![3.0, 4.0, 6.0, 8.0]);
    }

    #[test]
    fn test_structure_map_validity() {
        let smap = StructureMap {
            source_regions: vec![[0, 1].into_iter().collect(), [2, 3].into_iter().collect()],
            target_region: (0..4).collect(),
            coefficients: vec![vec![1.0; 4]; 2],
            degree_shift: 0,
        };
        assert!(smap.is_valid());

        let invalid = StructureMap {
            source_regions: vec![
                [0, 1].into_iter().collect(),
                [1, 2].into_iter().collect(), // overlaps!
            ],
            target_region: (0..3).collect(),
            coefficients: vec![],
            degree_shift: 0,
        };
        assert!(!invalid.is_valid());
    }

    #[test]
    fn test_factorization_algebra_differential() {
        let region: Region = [0, 1].into_iter().collect();
        let mut fa = FactorizationAlgebra::new("test", region.clone());
        fa.register_region(&region, 2);

        fa.set_differential(&region, 0, vec![vec![1.0, 0.0], vec![0.0, -1.0]]);

        let obs = Observable::new(region.clone(), 0, vec![1.0, 1.0], 0);
        let d_obs = fa.differential(&obs).unwrap();
        assert_eq!(d_obs.degree, 1);
        assert!((d_obs.components[0] - 1.0).abs() < 1e-10);
        assert!((d_obs.components[1] - (-1.0)).abs() < 1e-10);
    }

    #[test]
    fn test_d_squared_zero() {
        let region: Region = [0, 1].into_iter().collect();
        let mut fa = FactorizationAlgebra::new("test_d2", region.clone());
        fa.register_region(&region, 2);

        fa.set_differential(&region, 0, vec![vec![1.0, 0.0], vec![0.0, 1.0]]);
        fa.set_differential(&region, 1, vec![vec![0.0, 0.0], vec![0.0, 0.0]]);

        let obs = Observable::new(region.clone(), 0, vec![1.0, 1.0], 0);
        assert!(fa.verify_d_squared(&obs, 1e-10));
    }

    #[test]
    fn test_lattice_construction() {
        let fa = from_lattice(3, &[(0, 1), (1, 2), (0, 2)], None);

        assert_eq!(fa.manifold.len(), 3);
        assert!(fa.region_dims.contains_key(&vec![0]));
        assert!(fa.region_dims.contains_key(&vec![1]));
        assert!(fa.region_dims.contains_key(&vec![2]));
        assert!(fa.region_dims.contains_key(&vec![0, 1]));
        assert!(fa.region_dims.contains_key(&vec![1, 2]));
        assert!(fa.region_dims.contains_key(&vec![0, 2]));
    }

    #[test]
    fn test_free_fermion_algebra() {
        let fa = free_fermion_algebra(4, &[(0, 1), (1, 2), (2, 3), (3, 0)]);
        assert_eq!(fa.manifold.len(), 4);
        assert_eq!(fa.name, "lattice_fsp");
    }

    #[test]
    fn test_factorization_product() {
        let target: Region = [0, 1].into_iter().collect();
        let mut fa = FactorizationAlgebra::new("test_product", target.clone());

        let r0: Region = [0].into_iter().collect();
        let r1: Region = [1].into_iter().collect();
        fa.register_region(&r0, 2);
        fa.register_region(&r1, 2);
        fa.register_region(&target, 4);

        let smap = StructureMap {
            source_regions: vec![r0.clone(), r1.clone()],
            target_region: target.clone(),
            coefficients: vec![
                vec![1.0, 0.0, 0.0, 0.0],
                vec![0.0, 1.0, 0.0, 0.0],
                vec![0.0, 0.0, 1.0, 0.0],
                vec![0.0, 0.0, 0.0, 1.0],
            ],
            degree_shift: 0,
        };
        fa.add_structure_map(smap).unwrap();

        let obs0 = Observable::new(r0, 0, vec![1.0, 0.0], 0);
        let obs1 = Observable::new(r1, 0, vec![0.0, 1.0], 0);

        let result = fa.factorization_product(&[obs0, obs1], &target).unwrap();
        assert_eq!(result.region, target);
        assert_eq!(result.components.len(), 4);
        assert!((result.components[0] - 0.0).abs() < 1e-10);
        assert!((result.components[1] - 1.0).abs() < 1e-10);
        assert!((result.components[2] - 0.0).abs() < 1e-10);
        assert!((result.components[3] - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_factorization_product_rejects_overlap() {
        let target: Region = [0, 1, 2].into_iter().collect();
        let fa = FactorizationAlgebra::new("test_overlap", target.clone());

        let obs1 = Observable::new([0, 1].into_iter().collect(), 0, vec![1.0], 0);
        let obs2 = Observable::new([1, 2].into_iter().collect(), 0, vec![1.0], 0);

        let result = fa.factorization_product(&[obs1, obs2], &target);
        assert!(matches!(
            result,
            Err(FactorizationError::RegionsNotDisjoint)
        ));
    }

    #[test]
    fn test_factorization_homology_sign_free() {
        let manifold: Region = [0, 1].into_iter().collect();
        let mut fa = FactorizationAlgebra::new("sign_free", manifold.clone());
        fa.register_region(&manifold, 4);

        let homology = FactorizationHomology::compute(&fa, 1);
        assert!(homology.sign_free);
        assert_eq!(homology.verdict(), "Stoquastic");
    }

    #[test]
    fn test_factorization_dgla_bracket() {
        let manifold: Region = [0, 1].into_iter().collect();
        let mut fa = FactorizationAlgebra::new("dgla_test", manifold.clone());
        fa.register_region(&manifold, 2);

        fa.set_differential(&manifold, 0, vec![vec![0.0, 0.0], vec![0.0, 0.0]]);

        let mut bv = BTreeMap::new();
        bv.insert(1, vec![vec![0.0, 1.0], vec![-1.0, 0.0]]);

        let product = vec![
            vec![vec![1.0, 0.0], vec![0.0, 0.0]], // e_0*e_0 = e_0, e_0*e_1 = 0
            vec![vec![0.0, 0.0], vec![0.0, 1.0]], // e_1*e_0 = 0, e_1*e_1 = e_1
        ];

        let dgla = FactorizationDGLA::new(fa, bv, product);

        let x = DGLAElement::new(1, vec![1.0, 0.0]);
        let y = DGLAElement::new(1, vec![0.0, 1.0]);

        let bracket = dgla.bracket(&x, &y);
        assert_eq!(bracket.degree, 1); // deg(x) + deg(y) - 1 = 1

        let bracket_yx = dgla.bracket(&y, &x);
        let sign = DGLAElement::koszul_sign(x.degree - 1, y.degree - 1);
        bracket
            .components
            .iter()
            .zip(bracket_yx.components.iter())
            .for_each(|(a, b)| {
                assert!(
                    (a + sign * b).abs() < 1e-10,
                    "Antisymmetry violated: shifted sign mismatch"
                );
            });
    }

    #[test]
    fn test_matrix_rank() {
        let m = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        assert_eq!(matrix_rank(&m, 1e-10), 2);

        let m = vec![vec![1.0, 2.0], vec![2.0, 4.0]];
        assert_eq!(matrix_rank(&m, 1e-10), 1);

        let m = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        assert_eq!(matrix_rank(&m, 1e-10), 0);
    }

    #[test]
    fn test_observable_to_dgla_element() {
        let region: Region = [0, 1].into_iter().collect();
        let obs = Observable::new(region, 2, vec![1.0, -1.0, 0.5], 1);
        let elem = obs.to_dgla_element();

        assert_eq!(elem.degree, 2);
        assert_eq!(elem.components, vec![1.0, -1.0, 0.5]);
    }

    #[test]
    fn test_mc_classification() {
        let manifold: Region = [0].into_iter().collect();
        let mut fa = FactorizationAlgebra::new("mc_test", manifold.clone());
        fa.register_region(&manifold, 2);
        fa.set_differential(&manifold, 0, vec![vec![0.0, 0.0], vec![0.0, 0.0]]);
        fa.set_differential(&manifold, 1, vec![vec![0.0, 0.0], vec![0.0, 0.0]]);

        let bv = BTreeMap::new();
        let product = vec![
            vec![vec![0.0, 0.0], vec![0.0, 0.0]],
            vec![vec![0.0, 0.0], vec![0.0, 0.0]],
        ];

        let dgla = FactorizationDGLA::new(fa, bv, product);

        let zero = DGLAElement::zero(1, 2);
        let (is_flat, curv_norm) = dgla.classify_mc(&zero, 1e-10);
        assert!(is_flat);
        assert!(curv_norm < 1e-10);
    }
}
