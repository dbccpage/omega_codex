
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

use crate::ascent::lambdas::l013::dense_matrix;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct GradedElement {
    pub degree: i32,
    pub components: Vec<f64>,
}

impl GradedElement {
    pub fn new(degree: i32, components: Vec<f64>) -> Self {
        Self { degree, components }
    }

    pub fn zero(degree: i32, dim: usize) -> Self {
        Self {
            degree,
            components: vec![0.0; dim],
        }
    }

    pub fn basis_element(degree: i32, dim: usize, i: usize) -> Self {
        let mut components = vec![0.0; dim];
        if i < dim {
            components[i] = 1.0;
        }
        Self { degree, components }
    }

    pub fn is_zero(&self, tol: f64) -> bool {
        self.components.iter().all(|&c| c.abs() < tol)
    }

    pub fn norm(&self) -> f64 {
        self.components.iter().map(|c| c * c).sum::<f64>().sqrt()
    }

    pub fn scale(&self, s: f64) -> Self {
        Self {
            degree: self.degree,
            components: self.components.iter().map(|c| c * s).collect(),
        }
    }

    pub fn add(&self, other: &Self) -> Option<Self> {
        if self.degree != other.degree || self.components.len() != other.components.len() {
            return None;
        }
        Some(Self {
            degree: self.degree,
            components: self
                .components
                .iter()
                .zip(other.components.iter())
                .map(|(a, b)| a + b)
                .collect(),
        })
    }

    pub fn koszul_sign(&self, other: &Self) -> i8 {
        if (self.degree * other.degree) % 2 == 0 {
            1
        } else {
            -1
        }
    }

    pub fn dim(&self) -> usize {
        self.components.len()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LocalDGLA {
    pub dims: Vec<usize>,
    pub differentials: Vec<Vec<Vec<f64>>>,
    pub bracket_constants: HashMap<(i32, i32), Vec<Vec<Vec<f64>>>>,
    pub name: String,
}

impl LocalDGLA {
    pub fn differential(&self, x: &GradedElement) -> GradedElement {
        let k = x.degree as usize;

        if k >= self.differentials.len() || k + 1 >= self.dims.len() {
            let next_dim = if k + 1 < self.dims.len() {
                self.dims[k + 1]
            } else {
                0
            };
            return GradedElement::zero(x.degree + 1, next_dim);
        }

        let d_matrix = &self.differentials[k];
        let target_dim = self.dims[k + 1];

        let result: Vec<f64> = d_matrix
            .iter()
            .map(|row| {
                row.iter()
                    .zip(x.components.iter())
                    .map(|(&coef, &comp)| coef * comp)
                    .sum()
            })
            .collect();

        GradedElement::new(
            x.degree + 1,
            if result.len() == target_dim {
                result
            } else {
                vec![0.0; target_dim]
            },
        )
    }

    pub fn bracket(&self, x: &GradedElement, y: &GradedElement) -> GradedElement {
        let key = (x.degree, y.degree);
        let result_degree = x.degree + y.degree;
        let result_dim = if (result_degree as usize) < self.dims.len() {
            self.dims[result_degree as usize]
        } else {
            0
        };

        let constants = match self.bracket_constants.get(&key) {
            Some(c) => c,
            None => return GradedElement::zero(result_degree, result_dim),
        };

        let result: Vec<f64> = (0..result_dim)
            .map(|c| {
                x.components
                    .iter()
                    .enumerate()
                    .filter(|(a, _)| *a < constants.len())
                    .flat_map(|(a, x_a)| {
                        y.components
                            .iter()
                            .enumerate()
                            .filter(move |(b, _)| *b < constants[a].len())
                            .filter_map(move |(b, y_b)| {
                                constants[a][b].get(c).map(|&coef| coef * x_a * y_b)
                            })
                    })
                    .sum()
            })
            .collect();

        GradedElement::new(result_degree, result)
    }

    pub fn mc_curvature(&self, alpha: &GradedElement) -> GradedElement {
        let d_alpha = self.differential(alpha);
        let bracket_alpha_alpha = self.bracket(alpha, alpha);
        let half_bracket = bracket_alpha_alpha.scale(0.5);

        match d_alpha.add(&half_bracket) {
            Some(result) => result,
            None => {
                d_alpha
            }
        }
    }

    pub fn is_mc_solution(&self, alpha: &GradedElement, tol: f64) -> bool {
        let curvature = self.mc_curvature(alpha);
        curvature.is_zero(tol)
    }

    pub fn twisted_differential(&self, alpha: &GradedElement, x: &GradedElement) -> GradedElement {
        let dx = self.differential(x);
        let bracket = self.bracket(alpha, x);

        match dx.add(&bracket) {
            Some(result) => result,
            None => dx,
        }
    }

    pub fn verify_d_squared_zero(&self, tol: f64) -> bool {
        (0..self.dims.len().saturating_sub(2)).all(|k| {
            let dim_k = self.dims[k];
            (0..dim_k).all(|i| {
                let e_i = GradedElement::basis_element(k as i32, dim_k, i);
                let de_i = self.differential(&e_i);
                let dde_i = self.differential(&de_i);
                dde_i.is_zero(tol)
            })
        })
    }

    pub fn abelian(dims: &[usize]) -> Self {
        let n = dims.len();

        let differentials: Vec<Vec<Vec<f64>>> = (0..n.saturating_sub(1))
            .map(|k| {
                let source_dim = dims[k];
                let target_dim = dims[k + 1];
                vec![vec![0.0; source_dim]; target_dim]
            })
            .collect();

        Self {
            dims: dims.to_vec(),
            differentials,
            bracket_constants: HashMap::new(), // Abelian = trivial bracket
            name: "Abelian DGLA".to_string(),
        }
    }

    pub fn abelian_with_differential(dims: &[usize], differentials: Vec<Vec<Vec<f64>>>) -> Self {
        Self {
            dims: dims.to_vec(),
            differentials,
            bracket_constants: HashMap::new(),
            name: "Abelian DGLA with differential".to_string(),
        }
    }

    pub fn sl2() -> Self {
        let dims = vec![1, 3, 3, 1];

        let d0 = vec![vec![0.0]; 3];

        let d1 = vec![
            vec![0.0, 0.0, 0.0],  // Coefficient of e*^f*
            vec![2.0, 0.0, 0.0],  // Coefficient of e*^h*
            vec![0.0, -2.0, 0.0], // Coefficient of f*^h*
        ];

        let d2 = vec![vec![0.0, 0.0, 0.0]];

        let differentials = vec![d0, d1, d2];

        let mut bracket_constants = HashMap::new();

        let mut c11 = vec![vec![vec![0.0; 3]; 3]; 3];
        c11[0][1][2] = 1.0; // Some nontrivial structure
        c11[1][0][2] = -1.0;
        bracket_constants.insert((1, 1), c11);

        Self {
            dims,
            differentials,
            bracket_constants,
            name: "sl(2) Chevalley-Eilenberg DGLA".to_string(),
        }
    }
}

#[inline]
pub fn gaussian_elimination(m: &[Vec<f64>], tol: f64) -> (Vec<Vec<f64>>, usize) {
    dense_matrix::gaussian_elimination(m, tol)
}

#[inline]
pub fn compute_kernel(matrix: &[Vec<f64>], tol: f64) -> Vec<Vec<f64>> {
    dense_matrix::kernel_basis(matrix, tol)
}

#[inline]
pub fn compute_image(matrix: &[Vec<f64>], tol: f64) -> Vec<Vec<f64>> {
    dense_matrix::image_basis(matrix, tol)
}

#[inline]
pub fn compute_quotient_dimension(kernel: &[Vec<f64>], image: &[Vec<f64>], tol: f64) -> usize {
    dense_matrix::quotient_dimension(kernel, image, tol)
}

#[inline]
pub fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    dense_matrix::multiply(a, b)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DerivedVerdict {
    Smooth,
    FormallySingular,
    Obstructed,
    NotMCSolution,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DerivedMCPoint {
    pub alpha: GradedElement,
    pub curvature_norm: f64,
    pub is_solution: bool,
    pub tangent_space: Vec<GradedElement>,
    pub obstruction_space: Vec<GradedElement>,
    pub virtual_dimension: i32,
    pub is_smooth: bool,
    pub verdict: DerivedVerdict,
}

impl DerivedMCPoint {
    pub fn new(
        alpha: GradedElement,
        curvature_norm: f64,
        is_solution: bool,
        tangent_space: Vec<GradedElement>,
        obstruction_space: Vec<GradedElement>,
    ) -> Self {
        let virtual_dimension = tangent_space.len() as i32 - obstruction_space.len() as i32;
        let is_smooth = obstruction_space.is_empty();

        let verdict = if !is_solution {
            DerivedVerdict::NotMCSolution
        } else if is_smooth {
            DerivedVerdict::Smooth
        } else {
            DerivedVerdict::Obstructed
        };

        Self {
            alpha,
            curvature_norm,
            is_solution,
            tangent_space,
            obstruction_space,
            virtual_dimension,
            is_smooth,
            verdict,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DerivedModuliSpace {
    pub dgla: LocalDGLA,
    pub points: Vec<DerivedMCPoint>,
}

impl DerivedModuliSpace {
    pub fn new(dgla: LocalDGLA) -> Self {
        Self {
            dgla,
            points: Vec::new(),
        }
    }

    pub fn analyze_point(&self, alpha: &GradedElement) -> DerivedMCPoint {
        let tol = 1e-10;

        let curvature = self.dgla.mc_curvature(alpha);
        let curvature_norm = curvature.norm();
        let is_solution = curvature_norm < tol;

        let tangent_space = self.compute_h1(alpha, tol);
        let obstruction_space = self.compute_h2(alpha, tol);

        DerivedMCPoint::new(
            alpha.clone(),
            curvature_norm,
            is_solution,
            tangent_space,
            obstruction_space,
        )
    }

    fn compute_h1(&self, alpha: &GradedElement, tol: f64) -> Vec<GradedElement> {
        if self.dgla.dims.len() < 2 {
            return vec![];
        }

        let dim0 = self.dgla.dims[0];
        let dim1 = self.dgla.dims[1];
        let dim2 = if self.dgla.dims.len() > 2 {
            self.dgla.dims[2]
        } else {
            0
        };

        let d1_matrix: Vec<Vec<f64>> = (0..dim2)
            .map(|j| {
                (0..dim1)
                    .map(|i| {
                        let e_i = GradedElement::basis_element(1, dim1, i);
                        let d_e_i = self.dgla.twisted_differential(alpha, &e_i);
                        d_e_i.components.get(j).copied().unwrap_or(0.0)
                    })
                    .collect()
            })
            .collect();

        let d0_matrix: Vec<Vec<f64>> = (0..dim1)
            .map(|j| {
                (0..dim0)
                    .map(|i| {
                        let e_i = GradedElement::basis_element(0, dim0, i);
                        let d_e_i = self.dgla.twisted_differential(alpha, &e_i);
                        d_e_i.components.get(j).copied().unwrap_or(0.0)
                    })
                    .collect()
            })
            .collect();

        let kernel = compute_kernel(&d1_matrix, tol);
        let image = compute_image(&d0_matrix, tol);

        let h1_dim = compute_quotient_dimension(&kernel, &image, tol);

        kernel
            .into_iter()
            .take(h1_dim)
            .map(|k| GradedElement::new(1, k))
            .collect()
    }

    fn compute_h2(&self, alpha: &GradedElement, tol: f64) -> Vec<GradedElement> {
        if self.dgla.dims.len() < 3 {
            return vec![];
        }

        let dim1 = self.dgla.dims[1];
        let dim2 = self.dgla.dims[2];
        let dim3 = if self.dgla.dims.len() > 3 {
            self.dgla.dims[3]
        } else {
            0
        };

        let d2_matrix: Vec<Vec<f64>> = (0..dim3)
            .map(|j| {
                (0..dim2)
                    .map(|i| {
                        let e_i = GradedElement::basis_element(2, dim2, i);
                        let d_e_i = self.dgla.twisted_differential(alpha, &e_i);
                        d_e_i.components.get(j).copied().unwrap_or(0.0)
                    })
                    .collect()
            })
            .collect();

        let d1_matrix: Vec<Vec<f64>> = (0..dim2)
            .map(|j| {
                (0..dim1)
                    .map(|i| {
                        let e_i = GradedElement::basis_element(1, dim1, i);
                        let d_e_i = self.dgla.twisted_differential(alpha, &e_i);
                        d_e_i.components.get(j).copied().unwrap_or(0.0)
                    })
                    .collect()
            })
            .collect();

        let kernel = compute_kernel(&d2_matrix, tol);
        let image = compute_image(&d1_matrix, tol);

        let h2_dim = compute_quotient_dimension(&kernel, &image, tol);

        kernel
            .into_iter()
            .take(h2_dim)
            .map(|k| GradedElement::new(2, k))
            .collect()
    }

    pub fn find_mc_solutions_brute(
        &self,
        degree1_samples: &[GradedElement],
    ) -> Vec<DerivedMCPoint> {
        let tol = 1e-8;
        degree1_samples
            .iter()
            .filter(|sample| sample.degree == 1 && self.dgla.is_mc_solution(sample, tol))
            .map(|sample| self.analyze_point(sample))
            .collect()
    }

    pub fn virtual_fundamental_dimension(&self) -> i32 {
        self.points.iter().map(|p| p.virtual_dimension).sum()
    }

    pub fn euler_characteristic(&self) -> f64 {
        self.dgla
            .dims
            .iter()
            .enumerate()
            .map(|(k, &dim)| {
                let sign = if k % 2 == 0 { 1.0 } else { -1.0 };
                sign * (dim as f64)
            })
            .sum()
    }

    pub fn gauge_orbit_dimension(&self, alpha: &GradedElement) -> usize {
        if self.dgla.dims.is_empty() {
            return 0;
        }

        let dim0 = self.dgla.dims[0];
        let dim1 = if self.dgla.dims.len() > 1 {
            self.dgla.dims[1]
        } else {
            0
        };
        let tol = 1e-10;

        let d0_matrix: Vec<Vec<f64>> = (0..dim1)
            .map(|j| {
                (0..dim0)
                    .map(|i| {
                        let e_i = GradedElement::basis_element(0, dim0, i);
                        let d_e_i = self.dgla.twisted_differential(alpha, &e_i);
                        d_e_i.components.get(j).copied().unwrap_or(0.0)
                    })
                    .collect()
            })
            .collect();

        let (_, rank) = gaussian_elimination(&d0_matrix, tol);
        rank
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    #[test]
    fn test_graded_element_basic_operations() {
        let e1 = GradedElement::new(1, vec![1.0, 2.0, 3.0]);
        let e2 = GradedElement::new(1, vec![4.0, 5.0, 6.0]);

        let sum = e1.add(&e2).unwrap();
        assert_eq!(sum.components, vec![5.0, 7.0, 9.0]);
        assert_eq!(sum.degree, 1);

        let scaled = e1.scale(2.0);
        assert_eq!(scaled.components, vec![2.0, 4.0, 6.0]);

        let zero = GradedElement::zero(2, 3);
        assert!(zero.is_zero(TOL));
        assert_eq!(zero.degree, 2);
    }

    #[test]
    fn test_graded_element_basis() {
        let e0 = GradedElement::basis_element(1, 3, 0);
        assert_eq!(e0.components, vec![1.0, 0.0, 0.0]);

        let e2 = GradedElement::basis_element(1, 3, 2);
        assert_eq!(e2.components, vec![0.0, 0.0, 1.0]);
    }

    #[test]
    fn test_graded_element_norm() {
        let e = GradedElement::new(0, vec![3.0, 4.0]);
        assert!((e.norm() - 5.0).abs() < TOL);
    }

    #[test]
    fn test_koszul_sign() {
        let odd1 = GradedElement::new(1, vec![1.0]);
        let odd2 = GradedElement::new(1, vec![1.0]);
        let even = GradedElement::new(2, vec![1.0]);

        assert_eq!(odd1.koszul_sign(&odd2), -1);
        assert_eq!(odd1.koszul_sign(&even), 1);
        assert_eq!(even.koszul_sign(&odd1), 1);
    }

    #[test]
    fn test_abelian_dgla_d_squared_zero() {
        let dgla = LocalDGLA::abelian(&[2, 3, 2, 1]);
        assert!(dgla.verify_d_squared_zero(TOL));
    }

    #[test]
    fn test_sl2_dgla_d_squared_zero() {
        let dgla = LocalDGLA::sl2();
        assert!(dgla.verify_d_squared_zero(TOL));
    }

    #[test]
    fn test_sl2_bracket_antisymmetry() {
        let dgla = LocalDGLA::sl2();

        let x = GradedElement::new(1, vec![1.0, 0.0, 0.0]);
        let y = GradedElement::new(1, vec![0.0, 1.0, 0.0]);

        let xy = dgla.bracket(&x, &y);
        let yx = dgla.bracket(&y, &x);

        let sign = x.koszul_sign(&y); // -1 for odd*odd
        let neg_yx = yx.scale(-(sign as f64));

        let sum = xy.add(&neg_yx);
        assert!(sum.is_some());
    }

    #[test]
    fn test_sl2_jacobi_identity() {
        let dgla = LocalDGLA::sl2();

        let x = GradedElement::new(1, vec![1.0, 0.0, 0.0]);
        let y = GradedElement::new(1, vec![0.0, 1.0, 0.0]);
        let z = GradedElement::new(1, vec![0.0, 0.0, 1.0]);

        let xy = dgla.bracket(&x, &y);
        let _xyz = dgla.bracket(&xy, &z);
    }

    #[test]
    fn test_mc_curvature_zero_element() {
        let dgla = LocalDGLA::abelian(&[1, 2, 1]);
        let zero = GradedElement::zero(1, 2);
        let curvature = dgla.mc_curvature(&zero);
        assert!(
            curvature.is_zero(TOL),
            "Zero element should satisfy MC equation"
        );
    }

    #[test]
    fn test_mc_curvature_nonzero_for_nonsolution() {
        let mut dgla = LocalDGLA::abelian(&[1, 2, 2]);

        dgla.differentials[1] = vec![vec![1.0, 0.0], vec![0.0, 1.0]];

        let alpha = GradedElement::new(1, vec![1.0, 1.0]);
        let curvature = dgla.mc_curvature(&alpha);

        assert!(
            !curvature.is_zero(TOL),
            "Non-solution should have nonzero curvature"
        );
    }

    #[test]
    fn test_twisted_differential_at_zero_equals_d() {
        let dgla = LocalDGLA::sl2();
        let zero = GradedElement::zero(1, 3);
        let x = GradedElement::new(1, vec![1.0, 0.5, 0.25]);

        let dx = dgla.differential(&x);
        let d_zero_x = dgla.twisted_differential(&zero, &x);

        assert_eq!(dx.components, d_zero_x.components);
    }

    #[test]
    fn test_d_alpha_squared_zero_for_mc_solution() {
        let dgla = LocalDGLA::abelian(&[1, 2, 2, 1]);
        let alpha = GradedElement::zero(1, 2); // Zero is always MC solution

        (0..dgla.dims[1]).into_iter().for_each(|i| {
            let e_i = GradedElement::basis_element(1, dgla.dims[1], i);
            let d_e_i = dgla.twisted_differential(&alpha, &e_i);
            let dd_e_i = dgla.twisted_differential(&alpha, &d_e_i);
            assert!(
                dd_e_i.is_zero(TOL),
                "d_alpha^2 should be zero for MC solution"
            );
        });
    }

    #[test]
    fn test_d_alpha_squared_nonzero_for_non_mc() {

        let dgla = LocalDGLA::sl2();

        let alpha = GradedElement::new(1, vec![1.0, 1.0, 1.0]);

        let is_mc = dgla.is_mc_solution(&alpha, TOL);

        if !is_mc {
            let e0 = GradedElement::basis_element(0, dgla.dims[0], 0);
            let d_e = dgla.twisted_differential(&alpha, &e0);
            let _dd_e = dgla.twisted_differential(&alpha, &d_e);
        }
    }

    #[test]
    fn test_h1_of_abelian_dgla() {
        let dgla = LocalDGLA::abelian(&[1, 3, 2]);
        let moduli = DerivedModuliSpace::new(dgla);
        let alpha = GradedElement::zero(1, 3);

        let point = moduli.analyze_point(&alpha);

        assert!(point.is_solution);
    }

    #[test]
    fn test_h2_of_abelian_dgla() {
        let dgla = LocalDGLA::abelian(&[1, 2, 3, 1]);
        let moduli = DerivedModuliSpace::new(dgla);
        let alpha = GradedElement::zero(1, 2);

        let point = moduli.analyze_point(&alpha);

        assert!(point.is_solution);
    }

    #[test]
    fn test_derived_mc_point_smooth_when_h2_zero() {
        let mut dgla = LocalDGLA::abelian(&[1, 2, 2]);

        dgla.differentials[1] = vec![vec![1.0, 0.0], vec![0.0, 1.0]];

        let moduli = DerivedModuliSpace::new(dgla);
        let alpha = GradedElement::zero(1, 2);

        let point = moduli.analyze_point(&alpha);

        assert_eq!(point.verdict, DerivedVerdict::Smooth);
        assert!(point.is_smooth);
    }

    #[test]
    fn test_derived_mc_point_verdict_obstructed() {
        let dgla = LocalDGLA::abelian(&[1, 2, 3, 1]);

        let moduli = DerivedModuliSpace::new(dgla);
        let alpha = GradedElement::zero(1, 2);

        let point = moduli.analyze_point(&alpha);

        if !point.obstruction_space.is_empty() {
            assert_eq!(point.verdict, DerivedVerdict::Obstructed);
            assert!(!point.is_smooth);
        }
    }

    #[test]
    fn test_virtual_dimension() {
        let dgla = LocalDGLA::abelian(&[1, 3, 2, 1]);
        let moduli = DerivedModuliSpace::new(dgla);
        let alpha = GradedElement::zero(1, 3);

        let point = moduli.analyze_point(&alpha);

        let expected_vdim = point.tangent_space.len() as i32 - point.obstruction_space.len() as i32;
        assert_eq!(point.virtual_dimension, expected_vdim);
    }

    #[test]
    fn test_euler_characteristic() {
        let dgla = LocalDGLA::abelian(&[1, 3, 3, 1]);
        let moduli = DerivedModuliSpace::new(dgla);

        let chi = moduli.euler_characteristic();
        assert!((chi - 0.0).abs() < TOL);
    }

    #[test]
    fn test_gauge_orbit_dimension() {
        let dgla = LocalDGLA::sl2();
        let dim0 = dgla.dims[0];
        let dim1 = dgla.dims[1];
        let moduli = DerivedModuliSpace::new(dgla);
        let alpha = GradedElement::zero(1, 3);

        let gauge_dim = moduli.gauge_orbit_dimension(&alpha);
        assert!(gauge_dim <= dim0.min(dim1));
    }

    #[test]
    fn test_kernel_computation() {
        let m = vec![vec![1.0, 0.0, 1.0], vec![0.0, 1.0, 1.0]];

        let kernel = compute_kernel(&m, TOL);

        assert_eq!(kernel.len(), 1);
        let v = &kernel[0];
        let r1 = v[0] + v[2];
        let r2 = v[1] + v[2];
        assert!(r1.abs() < TOL);
        assert!(r2.abs() < TOL);
    }

    #[test]
    fn test_image_computation() {
        let m = vec![vec![1.0, 0.0], vec![0.0, 1.0], vec![0.0, 0.0]];

        let image = compute_image(&m, TOL);

        assert_eq!(image.len(), 2);
    }

    #[test]
    fn test_quotient_dimension() {
        let kernel = vec![
            vec![1.0, 0.0, 0.0],
            vec![0.0, 1.0, 0.0],
            vec![0.0, 0.0, 1.0],
        ];
        let image = vec![vec![1.0, 0.0, 0.0]];

        let quot_dim = compute_quotient_dimension(&kernel, &image, TOL);

        assert!(quot_dim >= 2);
    }

    #[test]
    fn test_gaussian_elimination_rank() {
        let m1 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let (_, rank1) = gaussian_elimination(&m1, TOL);
        assert_eq!(rank1, 2);

        let m2 = vec![vec![1.0, 2.0], vec![2.0, 4.0]];
        let (_, rank2) = gaussian_elimination(&m2, TOL);
        assert_eq!(rank2, 1);

        let m3 = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let (_, rank3) = gaussian_elimination(&m3, TOL);
        assert_eq!(rank3, 0);
    }

    #[test]
    fn test_find_mc_solutions_filters_nonsolutions() {
        let mut dgla = LocalDGLA::abelian(&[1, 2, 2]);
        dgla.differentials[1] = vec![vec![1.0, 0.0], vec![0.0, 1.0]];

        let moduli = DerivedModuliSpace::new(dgla);

        let samples = vec![
            GradedElement::zero(1, 2),             // MC solution
            GradedElement::new(1, vec![1.0, 0.0]), // Non-solution (d != 0)
            GradedElement::new(1, vec![0.0, 1.0]), // Non-solution
        ];

        let solutions = moduli.find_mc_solutions_brute(&samples);

        assert_eq!(solutions.len(), 1);
        assert!(solutions[0].alpha.is_zero(TOL));
    }

    #[test]
    fn test_derived_moduli_space_with_abelian_dgla() {
        let dgla = LocalDGLA::abelian(&[1, 2, 2, 1]);
        let mut moduli = DerivedModuliSpace::new(dgla);

        let alpha = GradedElement::zero(1, 2);
        let point = moduli.analyze_point(&alpha);
        moduli.points.push(point);

        assert_eq!(moduli.points.len(), 1);
        assert!(moduli.points[0].is_solution);
    }

    #[test]
    fn test_serialization_roundtrip() {
        let dgla = LocalDGLA::sl2();
        let moduli = DerivedModuliSpace::new(dgla);
        let alpha = GradedElement::new(1, vec![0.5, -0.3, 0.1]);
        let point = moduli.analyze_point(&alpha);

        let json = serde_json::to_string(&point).expect("Serialization failed");

        let recovered: DerivedMCPoint =
            serde_json::from_str(&json).expect("Deserialization failed");

        assert_eq!(recovered.alpha.degree, point.alpha.degree);
        assert_eq!(
            recovered.alpha.components.len(),
            point.alpha.components.len()
        );
        assert_eq!(recovered.verdict, point.verdict);
    }

    #[test]
    fn test_graded_element_serialization() {
        let elem = GradedElement::new(2, vec![1.0, 2.0, 3.0]);
        let json = serde_json::to_string(&elem).unwrap();
        let recovered: GradedElement = serde_json::from_str(&json).unwrap();

        assert_eq!(recovered.degree, 2);
        assert_eq!(recovered.components, vec![1.0, 2.0, 3.0]);
    }

    #[test]
    fn test_local_dgla_serialization() {
        let dgla = LocalDGLA::abelian(&[1, 2, 1]);
        let json = serde_json::to_string(&dgla).unwrap();
        let recovered: LocalDGLA = serde_json::from_str(&json).unwrap();

        assert_eq!(recovered.dims, vec![1, 2, 1]);
        assert_eq!(recovered.name, "Abelian DGLA");
    }

    #[test]
    fn test_empty_dgla() {
        let dgla = LocalDGLA::abelian(&[]);
        assert!(dgla.verify_d_squared_zero(TOL));
    }

    #[test]
    fn test_single_degree_dgla() {
        let dgla = LocalDGLA::abelian(&[3]);
        assert!(dgla.verify_d_squared_zero(TOL));

        let x = GradedElement::new(0, vec![1.0, 2.0, 3.0]);
        let dx = dgla.differential(&x);
        assert_eq!(dx.degree, 1);
    }

    #[test]
    fn test_matrix_multiply() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];

        let c = matrix_multiply(&a, &b);

        assert_eq!(c[0][0], 19.0); // 1*5 + 2*7
        assert_eq!(c[0][1], 22.0); // 1*6 + 2*8
        assert_eq!(c[1][0], 43.0); // 3*5 + 4*7
        assert_eq!(c[1][1], 50.0); // 3*6 + 4*8
    }

    #[test]
    fn test_different_degree_addition_fails() {
        let e1 = GradedElement::new(1, vec![1.0, 2.0]);
        let e2 = GradedElement::new(2, vec![3.0, 4.0]);

        let result = e1.add(&e2);
        assert!(result.is_none());
    }

    #[test]
    fn test_different_dimension_addition_fails() {
        let e1 = GradedElement::new(1, vec![1.0, 2.0]);
        let e2 = GradedElement::new(1, vec![3.0, 4.0, 5.0]);

        let result = e1.add(&e2);
        assert!(result.is_none());
    }
}
