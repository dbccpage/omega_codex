

pub use crate::ascent::theory::ontology::chain_complex_types::{
    dense_matrix_multiply, DenseChainComplex,
};

pub type ChainComplex = DenseChainComplex;

#[inline]
pub fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    dense_matrix_multiply(a, b)
}

pub fn matrix_rank(matrix: &[Vec<f64>], tol: f64) -> usize {
    if matrix.is_empty() {
        return 0;
    }

    let m = matrix.len();
    let n = matrix[0].len();

    let mut work: Vec<Vec<f64>> = matrix.to_vec();

    let mut rank = 0;
    let mut pivot_col = 0;

    for row in 0..m {
        if pivot_col >= n {
            break;
        }

        let mut max_row = row;
        let mut max_val = work[row][pivot_col].abs();
        for r in (row + 1)..m {
            let val = work[r][pivot_col].abs();
            if val > max_val {
                max_val = val;
                max_row = r;
            }
        }

        if max_val <= tol {
            pivot_col += 1;
            continue;
        }

        work.swap(row, max_row);

        let pivot = work[row][pivot_col];
        for j in pivot_col..n {
            work[row][j] /= pivot;
        }

        for r in (row + 1)..m {
            let factor = work[r][pivot_col];
            if factor.abs() > tol {
                for j in pivot_col..n {
                    work[r][j] -= factor * work[row][j];
                }
            }
        }

        rank += 1;
        pivot_col += 1;
    }

    rank
}

pub fn image_dim(matrix: &[Vec<f64>], tol: f64) -> usize {
    matrix_rank(matrix, tol)
}

pub fn kernel_dim(matrix: &[Vec<f64>], tol: f64) -> usize {
    if matrix.is_empty() {
        return 0;
    }
    let n = matrix[0].len();
    let rank = matrix_rank(matrix, tol);
    n.saturating_sub(rank)
}

pub fn homology_dimensions(complex: &ChainComplex, tol: f64) -> Vec<(i32, usize)> {
    let mut result = Vec::new();
    let (min_deg, max_deg) = complex.degree_range();

    for n in min_deg..=max_deg {
        let idx = (n - complex.min_degree) as usize;

        let ker_dim = if idx == 0 || idx > complex.differentials.len() {
            complex.chain_group_dim(n)
        } else {
            let d = &complex.differentials[idx - 1];
            kernel_dim(d, tol)
        };

        let im_dim = if idx >= complex.differentials.len() {
            0
        } else {
            let d = &complex.differentials[idx];
            image_dim(d, tol)
        };

        let h_dim = ker_dim.saturating_sub(im_dim);
        result.push((n, h_dim));
    }

    result
}

pub fn euler_characteristic(complex: &ChainComplex) -> i32 {
    let mut chi = 0i32;
    for (i, &dim) in complex.dimensions.iter().enumerate() {
        let n = complex.min_degree + i as i32;
        let sign = if n % 2 == 0 { 1 } else { -1 };
        chi += sign * (dim as i32);
    }
    chi
}

pub fn euler_characteristic_from_homology(h_dims: &[(i32, usize)]) -> i32 {
    let mut chi = 0i32;
    for &(n, dim) in h_dims {
        let sign = if n % 2 == 0 { 1 } else { -1 };
        chi += sign * (dim as i32);
    }
    chi
}

pub fn betti_numbers(complex: &ChainComplex, tol: f64) -> Vec<usize> {
    homology_dimensions(complex, tol)
        .into_iter()
        .map(|(_, dim)| dim)
        .collect()
}

pub fn is_exact(complex: &ChainComplex, tol: f64) -> bool {
    let h_dims = homology_dimensions(complex, tol);
    h_dims.iter().all(|&(_, dim)| dim == 0)
}

pub fn is_acyclic(complex: &ChainComplex, tol: f64) -> bool {
    let h_dims = homology_dimensions(complex, tol);
    h_dims
        .iter()
        .all(|&(n, dim)| n == complex.min_degree || dim == 0)
}

#[derive(Debug, Clone)]
pub struct Resolution {
    pub length: usize,
    pub dimensions: Vec<usize>,
    pub is_projective: bool,
}

impl Resolution {
    pub fn new(length: usize, dimensions: Vec<usize>, is_projective: bool) -> Self {
        Self {
            length,
            dimensions,
            is_projective,
        }
    }
}

pub fn projective_dimension(resolution: &Resolution) -> usize {
    resolution.length
}

pub fn ext_dimension(res: &Resolution, n: usize) -> usize {
    if n > res.length || n >= res.dimensions.len() {
        0
    } else {
        res.dimensions[n]
    }
}

pub fn tor_dimension(res: &Resolution, n: usize) -> usize {
    if n > res.length || n >= res.dimensions.len() {
        0
    } else {
        res.dimensions[n]
    }
}

pub fn global_dimension(resolutions: &[Resolution]) -> usize {
    resolutions
        .iter()
        .map(|r| projective_dimension(r))
        .max()
        .unwrap_or(0)
}

#[derive(Debug, Clone)]
pub struct DGAElement {
    pub degree: i32,
    pub coefficients: Vec<f64>,
}

impl DGAElement {
    pub fn new(degree: i32, coefficients: Vec<f64>) -> Self {
        Self {
            degree,
            coefficients,
        }
    }

    pub fn zero(degree: i32, dim: usize) -> Self {
        Self {
            degree,
            coefficients: vec![0.0; dim],
        }
    }

    pub fn is_zero(&self, tol: f64) -> bool {
        self.coefficients.iter().all(|&c| c.abs() < tol)
    }
}

#[derive(Debug, Clone)]
pub struct DGA {
    pub elements: Vec<DGAElement>,
    pub differentials: Vec<Vec<Vec<f64>>>,
    pub multiplication: Vec<Vec<Vec<f64>>>,
    pub min_degree: i32,
    pub max_degree: i32,
    dimensions: Vec<usize>,
}

impl DGA {
    pub fn new(
        differentials: Vec<Vec<Vec<f64>>>,
        multiplication: Vec<Vec<Vec<f64>>>,
        dimensions: Vec<usize>,
        min_degree: i32,
    ) -> Self {
        let max_degree = min_degree + (dimensions.len() as i32) - 1;

        let mut elements = Vec::new();
        let mut idx = 0;
        for (i, &dim) in dimensions.iter().enumerate() {
            let degree = min_degree + i as i32;
            for j in 0..dim {
                let mut coeffs = vec![0.0; dim];
                if j < dim {
                    coeffs[j] = 1.0;
                }
                elements.push(DGAElement::new(degree, coeffs));
                idx += 1;
            }
        }
        let _ = idx; // suppress unused warning

        Self {
            elements,
            differentials,
            multiplication,
            min_degree,
            max_degree,
            dimensions,
        }
    }

    pub fn dim_at_degree(&self, n: i32) -> usize {
        let idx = (n - self.min_degree) as usize;
        if idx < self.dimensions.len() {
            self.dimensions[idx]
        } else {
            0
        }
    }

    fn basis_offset(&self, n: i32) -> usize {
        let idx = (n - self.min_degree) as usize;
        self.dimensions.iter().take(idx).sum()
    }

    pub fn total_dim(&self) -> usize {
        self.dimensions.iter().sum()
    }
}

pub fn dga_differential(dga: &DGA, element: &DGAElement) -> DGAElement {
    let n = element.degree;
    let idx = (n - dga.min_degree) as usize;

    if idx >= dga.differentials.len() {
        return DGAElement::zero(n + 1, dga.dim_at_degree(n + 1));
    }

    let d = &dga.differentials[idx];
    let target_dim = dga.dim_at_degree(n + 1);

    if d.is_empty() {
        return DGAElement::zero(n + 1, target_dim);
    }

    let mut result = vec![0.0; target_dim];
    for (i, row) in d.iter().enumerate() {
        if i < result.len() {
            for (j, &coeff) in element.coefficients.iter().enumerate() {
                if j < row.len() {
                    result[i] += row[j] * coeff;
                }
            }
        }
    }

    DGAElement::new(n + 1, result)
}

pub fn dga_multiply(dga: &DGA, a: &DGAElement, b: &DGAElement) -> DGAElement {
    let result_degree = a.degree + b.degree;
    let result_dim = dga.dim_at_degree(result_degree);

    if result_dim == 0 {
        return DGAElement::zero(result_degree, 0);
    }

    let a_offset = dga.basis_offset(a.degree);
    let b_offset = dga.basis_offset(b.degree);
    let result_offset = dga.basis_offset(result_degree);

    let total_dim = dga.total_dim();
    let mut result = vec![0.0; result_dim];

    for (i, &a_coeff) in a.coefficients.iter().enumerate() {
        if a_coeff.abs() < 1e-15 {
            continue;
        }
        let a_idx = a_offset + i;
        if a_idx >= total_dim || a_idx >= dga.multiplication.len() {
            continue;
        }

        for (j, &b_coeff) in b.coefficients.iter().enumerate() {
            if b_coeff.abs() < 1e-15 {
                continue;
            }
            let b_idx = b_offset + j;
            if b_idx >= total_dim || b_idx >= dga.multiplication[a_idx].len() {
                continue;
            }

            let prod_coeffs = &dga.multiplication[a_idx][b_idx];

            for (k, &prod_c) in prod_coeffs.iter().enumerate() {
                if k >= result_offset && k < result_offset + result_dim {
                    result[k - result_offset] += a_coeff * b_coeff * prod_c;
                }
            }
        }
    }

    DGAElement::new(result_degree, result)
}

pub fn verify_d_squared_dga(dga: &DGA, tol: f64) -> bool {
    if dga.differentials.len() < 2 {
        return true;
    }

    for i in 0..dga.differentials.len() - 1 {
        let d_low = &dga.differentials[i];
        let d_high = &dga.differentials[i + 1];

        if d_low.is_empty() || d_high.is_empty() {
            continue;
        }

        let composition = matrix_multiply(d_high, d_low);

        for row in &composition {
            for &val in row {
                if val.abs() > tol {
                    return false;
                }
            }
        }
    }

    true
}

pub fn verify_leibniz(dga: &DGA, a: &DGAElement, b: &DGAElement, tol: f64) -> bool {
    let ab = dga_multiply(dga, a, b);
    let d_ab = dga_differential(dga, &ab);

    let da = dga_differential(dga, a);
    let da_b = dga_multiply(dga, &da, b);

    let db = dga_differential(dga, b);
    let a_db = dga_multiply(dga, a, &db);
    let sign = if a.degree % 2 == 0 { 1.0 } else { -1.0 };

    if d_ab.coefficients.len() != da_b.coefficients.len() {
        let d_ab_zero = d_ab.is_zero(tol);
        let sum_zero = da_b.is_zero(tol) && a_db.is_zero(tol);
        return d_ab_zero && sum_zero;
    }

    for i in 0..d_ab.coefficients.len() {
        let lhs = d_ab.coefficients[i];
        let rhs_da_b = if i < da_b.coefficients.len() {
            da_b.coefficients[i]
        } else {
            0.0
        };
        let rhs_a_db = if i < a_db.coefficients.len() {
            a_db.coefficients[i]
        } else {
            0.0
        };
        let rhs = rhs_da_b + sign * rhs_a_db;

        if (lhs - rhs).abs() > tol {
            return false;
        }
    }

    true
}

pub fn dga_cohomology_dims(dga: &DGA, tol: f64) -> Vec<(i32, usize)> {
    let mut result = Vec::new();

    for n in dga.min_degree..=dga.max_degree {
        let idx = (n - dga.min_degree) as usize;

        let ker = if idx >= dga.differentials.len() {
            dga.dim_at_degree(n)
        } else {
            let d = &dga.differentials[idx];
            if d.is_empty() {
                dga.dim_at_degree(n)
            } else {
                kernel_dim(d, tol)
            }
        };

        let im = if idx == 0 {
            0
        } else {
            let d = &dga.differentials[idx - 1];
            if d.is_empty() {
                0
            } else {
                image_dim(d, tol)
            }
        };

        let h_dim = ker.saturating_sub(im);
        result.push((n, h_dim));
    }

    result
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    fn identity(n: usize) -> Vec<Vec<f64>> {
        let mut m = vec![vec![0.0; n]; n];
        for i in 0..n {
            m[i][i] = 1.0;
        }
        m
    }

    fn zero_matrix(rows: usize, cols: usize) -> Vec<Vec<f64>> {
        vec![vec![0.0; cols]; rows]
    }

    #[test]
    fn test_d_squared_zero_valid() {
        let differentials = vec![vec![vec![1.0, -1.0]]];
        let dimensions = vec![1, 2];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();
        assert!(complex.verify_d_squared(TOL));
    }

    #[test]
    fn test_d_squared_nonzero_invalid() {
        let differentials = vec![identity(2), identity(2)];
        let dimensions = vec![2, 2, 2];
        let result = ChainComplex::new(differentials, dimensions, 0);
        assert!(result.is_err());
    }

    #[test]
    fn test_homology_2_sphere() {

        let differentials = vec![
            zero_matrix(1, 0), // d_1: C_1 -> C_0 (empty)
            zero_matrix(0, 1), // d_2: C_2 -> C_1 (empty)
        ];
        let dimensions = vec![1, 0, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let h = homology_dimensions(&complex, TOL);
        assert_eq!(h.len(), 3);
        assert_eq!(h[0], (0, 1), "H_0 of S^2");
        assert_eq!(h[1], (1, 0), "H_1 of S^2");
        assert_eq!(h[2], (2, 1), "H_2 of S^2");
    }

    #[test]
    fn test_homology_torus() {

        let differentials = vec![
            zero_matrix(1, 2), // d_1: C_1 -> C_0
            zero_matrix(2, 1), // d_2: C_2 -> C_1
        ];
        let dimensions = vec![1, 2, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let h = homology_dimensions(&complex, TOL);
        assert_eq!(h[0], (0, 1), "H_0 of T^2");
        assert_eq!(h[1], (1, 2), "H_1 of T^2");
        assert_eq!(h[2], (2, 1), "H_2 of T^2");
    }

    #[test]
    fn test_euler_characteristic_equality() {
        let differentials = vec![zero_matrix(1, 2), zero_matrix(2, 1)];
        let dimensions = vec![1, 2, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let chi_chains = euler_characteristic(&complex);
        let h_dims = homology_dimensions(&complex, TOL);
        let chi_homology = euler_characteristic_from_homology(&h_dims);

        assert_eq!(chi_chains, chi_homology);
        assert_eq!(chi_chains, 0); // Torus has chi = 0
    }

    #[test]
    fn test_matrix_rank() {
        let m1 = vec![
            vec![1.0, 0.0, 0.0],
            vec![0.0, 1.0, 0.0],
            vec![0.0, 0.0, 1.0],
        ];
        assert_eq!(matrix_rank(&m1, TOL), 3);

        let m2 = vec![
            vec![1.0, 0.0, 1.0],
            vec![0.0, 1.0, 1.0],
            vec![1.0, 1.0, 2.0],
        ];
        assert_eq!(matrix_rank(&m2, TOL), 2);

        let m3 = vec![
            vec![1.0, 2.0, 3.0],
            vec![2.0, 4.0, 6.0],
            vec![3.0, 6.0, 9.0],
        ];
        assert_eq!(matrix_rank(&m3, TOL), 1);

        let m4 = zero_matrix(3, 3);
        assert_eq!(matrix_rank(&m4, TOL), 0);
    }

    #[test]
    fn test_kernel_dimension() {
        let m = vec![vec![1.0, 0.0, 1.0], vec![0.0, 1.0, 1.0]];
        assert_eq!(matrix_rank(&m, TOL), 2);
        assert_eq!(kernel_dim(&m, TOL), 1); // 3 - 2 = 1

        let m2 = vec![
            vec![1.0, 0.0, 1.0],
            vec![0.0, 1.0, 1.0],
            vec![1.0, 1.0, 2.0],
        ];
        assert_eq!(kernel_dim(&m2, TOL), 1);
    }

    #[test]
    fn test_exact_sequence() {
        let differentials = vec![
            vec![vec![1.0]], // d_1: R -> R (identity, but treated as C_1 -> C_0)
        ];
        let dimensions = vec![1, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let h = homology_dimensions(&complex, TOL);
        assert_eq!(h[0].1, 0, "H_0 should be 0");
        assert_eq!(h[1].1, 0, "H_1 should be 0");
        assert!(is_exact(&complex, TOL));
    }

    #[test]
    fn test_projective_dimension() {
        let res = Resolution::new(3, vec![1, 2, 1, 1], true);
        assert_eq!(projective_dimension(&res), 3);

        let res2 = Resolution::new(0, vec![1], true);
        assert_eq!(projective_dimension(&res2), 0);
    }

    #[test]
    fn test_dga_leibniz_trivial() {
        let differentials: Vec<Vec<Vec<f64>>> = vec![];
        let multiplication = vec![vec![vec![1.0]]]; // e_0 * e_0 = e_0
        let dimensions = vec![1];
        let dga = DGA::new(differentials, multiplication, dimensions, 0);

        let a = DGAElement::new(0, vec![1.0]);
        let b = DGAElement::new(0, vec![1.0]);

        assert!(verify_leibniz(&dga, &a, &b, TOL));
    }

    #[test]
    fn test_dga_d_squared() {
        let differentials = vec![
            vec![vec![1.0]], // d_0: A^0 -> A^1
            vec![vec![0.0]], // d_1: A^1 -> A^2
        ];
        let multiplication = vec![
            vec![vec![1.0, 0.0, 0.0]],
            vec![vec![0.0, 0.0, 0.0]],
            vec![vec![0.0, 0.0, 0.0]],
        ];
        let dimensions = vec![1, 1, 1];
        let dga = DGA::new(differentials, multiplication, dimensions, 0);

        assert!(verify_d_squared_dga(&dga, TOL));
    }

    #[test]
    fn test_ext_dimension() {
        let res = Resolution::new(2, vec![3, 2, 1], true);

        assert_eq!(ext_dimension(&res, 0), 3);
        assert_eq!(ext_dimension(&res, 1), 2);
        assert_eq!(ext_dimension(&res, 2), 1);
        assert_eq!(ext_dimension(&res, 3), 0); // Beyond length
    }

    #[test]
    fn test_chain_group_dim() {
        let differentials = vec![zero_matrix(2, 3)];
        let dimensions = vec![2, 3];
        let complex = ChainComplex::new(differentials, dimensions, -1).unwrap();

        assert_eq!(complex.chain_group_dim(-1), 2);
        assert_eq!(complex.chain_group_dim(0), 3);
        assert_eq!(complex.chain_group_dim(1), 0); // Out of range
    }

    #[test]
    fn test_degree_range() {
        let differentials = vec![zero_matrix(1, 2), zero_matrix(2, 3)];
        let dimensions = vec![1, 2, 3];
        let complex = ChainComplex::new(differentials, dimensions, -1).unwrap();

        assert_eq!(complex.degree_range(), (-1, 1));
    }

    #[test]
    fn test_betti_numbers() {
        let differentials: Vec<Vec<Vec<f64>>> = vec![];
        let dimensions = vec![1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let betti = betti_numbers(&complex, TOL);
        assert_eq!(betti, vec![1]);
    }

    #[test]
    fn test_is_acyclic() {
        let differentials = vec![
            vec![vec![1.0]], // d_1 surjective onto C_0
        ];
        let dimensions = vec![1, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let point_diff: Vec<Vec<Vec<f64>>> = vec![];
        let point_dims = vec![1];
        let point = ChainComplex::new(point_diff, point_dims, 0).unwrap();

        assert!(is_acyclic(&point, TOL)); // Only H_0 = 1
    }

    #[test]
    fn test_global_dimension() {
        let resolutions = vec![
            Resolution::new(2, vec![1, 1, 1], true),
            Resolution::new(4, vec![1, 2, 2, 1, 1], true),
            Resolution::new(1, vec![1, 1], true),
        ];

        assert_eq!(global_dimension(&resolutions), 4);
    }

    #[test]
    fn test_dga_cohomology() {
        let differentials = vec![
            vec![vec![0.0]], // d_0: A^0 -> A^1
            vec![vec![0.0]], // d_1: A^1 -> A^2
        ];
        let multiplication = vec![
            vec![vec![1.0, 0.0, 0.0]],
            vec![vec![0.0, 0.0, 0.0]],
            vec![vec![0.0, 0.0, 0.0]],
        ];
        let dimensions = vec![1, 1, 1];
        let dga = DGA::new(differentials, multiplication, dimensions, 0);

        let h = dga_cohomology_dims(&dga, TOL);
        assert_eq!(h.len(), 3);
        assert_eq!(h[0], (0, 1));
        assert_eq!(h[1], (1, 1));
        assert_eq!(h[2], (2, 1));
    }

    #[test]
    fn test_tor_dimension() {
        let res = Resolution::new(3, vec![2, 3, 2, 1], false);

        assert_eq!(tor_dimension(&res, 0), 2);
        assert_eq!(tor_dimension(&res, 1), 3);
        assert_eq!(tor_dimension(&res, 2), 2);
        assert_eq!(tor_dimension(&res, 3), 1);
        assert_eq!(tor_dimension(&res, 4), 0);
    }

    #[test]
    fn test_dga_element_is_zero() {
        let e1 = DGAElement::new(0, vec![0.0, 0.0, 0.0]);
        let e2 = DGAElement::new(0, vec![1.0, 0.0, 0.0]);
        let e3 = DGAElement::new(0, vec![1e-15, 1e-15, 1e-15]);

        assert!(e1.is_zero(TOL));
        assert!(!e2.is_zero(TOL));
        assert!(e3.is_zero(1e-10)); // Within tolerance
    }

    #[test]
    fn test_empty_complex() {
        let complex = ChainComplex::new(vec![], vec![1], 0).unwrap();
        assert!(complex.verify_d_squared(TOL));
        assert_eq!(complex.degree_range(), (0, 0));

        let h = homology_dimensions(&complex, TOL);
        assert_eq!(h, vec![(0, 1)]);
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
    fn test_sphere_euler_characteristic() {
        let differentials = vec![zero_matrix(1, 0), zero_matrix(0, 1)];
        let dimensions = vec![1, 0, 1];
        let complex = ChainComplex::new(differentials, dimensions, 0).unwrap();

        let chi = euler_characteristic(&complex);
        assert_eq!(chi, 2); // 1 - 0 + 1 = 2
    }

    #[test]
    fn test_resolution_new() {
        let res = Resolution::new(2, vec![1, 2, 1], true);
        assert_eq!(res.length, 2);
        assert_eq!(res.dimensions, vec![1, 2, 1]);
        assert!(res.is_projective);
    }
}
