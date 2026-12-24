
use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Neg};

use crate::ascent::lambdas::l097::linear::Parity;

pub use crate::ascent::theory::ontology::simplicial_complex_types::NamedSimplicialComplex;

pub type SimplicialComplex = NamedSimplicialComplex;

#[derive(Clone, Debug)]
pub struct Chain<const N: usize, R = f64> {
    pub coefficients: Vec<R>,
    pub dimension: usize,
}

impl<const N: usize> Chain<N, f64> {
    pub fn zero(dimension: usize) -> Self {
        Self {
            coefficients: vec![0.0; dimension],
            dimension,
        }
    }

    pub fn basis(dimension: usize, i: usize) -> Self {
        let mut coeffs = vec![0.0; dimension];
        if i < dimension {
            coeffs[i] = 1.0;
        }
        Self {
            coefficients: coeffs,
            dimension,
        }
    }

    pub fn from_coeffs(coefficients: Vec<f64>) -> Self {
        let dimension = coefficients.len();
        Self {
            coefficients,
            dimension,
        }
    }

    pub const fn degree(&self) -> usize {
        N
    }

    pub fn parity(&self) -> Parity {
        Parity::from_count(N)
    }

    pub fn is_zero(&self) -> bool {
        self.coefficients.iter().all(|&c| c.abs() < 1e-15)
    }

    pub fn norm(&self) -> f64 {
        self.coefficients.iter().map(|c| c * c).sum::<f64>().sqrt()
    }
}

impl<const N: usize> Add for Chain<N, f64> {
    type Output = Self;
    fn add(mut self, rhs: Self) -> Self {
        assert_eq!(self.dimension, rhs.dimension);
        for (a, b) in self.coefficients.iter_mut().zip(rhs.coefficients.iter()) {
            *a += b;
        }
        self
    }
}

impl<const N: usize> Neg for Chain<N, f64> {
    type Output = Self;
    fn neg(mut self) -> Self {
        for c in &mut self.coefficients {
            *c = -*c;
        }
        self
    }
}

impl<const N: usize> fmt::Display for Chain<N, f64> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "C_{}[", N)?;
        for (i, c) in self.coefficients.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{:.2}", c)?;
        }
        write!(f, "]")
    }
}

#[derive(Clone, Debug)]
pub struct Boundary<const N: usize, R = f64>
where
    [(); N - 1]:,
{
    inner: Chain<{ N - 1 }, R>,
    _boundary_marker: PhantomData<()>,
}

impl<const N: usize> Boundary<N, f64>
where
    [(); N - 1]:,
{
    pub fn as_chain(&self) -> &Chain<{ N - 1 }, f64> {
        &self.inner
    }

    pub fn into_chain(self) -> Chain<{ N - 1 }, f64> {
        self.inner
    }

    pub fn is_zero(&self) -> bool {
        self.inner.is_zero()
    }

    pub const fn degree(&self) -> usize {
        N - 1
    }
}

impl<const N: usize> fmt::Display for Boundary<N, f64>
where
    [(); N - 1]:,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "∂(C_{}) = {}", N, self.inner)
    }
}

#[derive(Clone, Debug)]
pub struct Differential<const N: usize, R = f64> {
    pub matrix: Vec<Vec<R>>,
    pub source_dim: usize,
    pub target_dim: usize,
}

impl<const N: usize> Differential<N, f64>
where
    [(); N - 1]:,
{
    pub fn from_matrix(matrix: Vec<Vec<f64>>) -> Self {
        let target_dim = matrix.len();
        let source_dim = matrix.first().map(|r| r.len()).unwrap_or(0);
        Self {
            matrix,
            source_dim,
            target_dim,
        }
    }

    pub fn zero(source_dim: usize, target_dim: usize) -> Self {
        Self {
            matrix: vec![vec![0.0; source_dim]; target_dim],
            source_dim,
            target_dim,
        }
    }

    pub fn apply(&self, chain: &Chain<N, f64>) -> Boundary<N, f64> {
        assert_eq!(chain.dimension, self.source_dim);

        let mut result = vec![0.0; self.target_dim];
        for (i, row) in self.matrix.iter().enumerate() {
            for (j, &coeff) in row.iter().enumerate() {
                result[i] += coeff * chain.coefficients[j];
            }
        }

        Boundary {
            inner: Chain {
                coefficients: result,
                dimension: self.target_dim,
            },
            _boundary_marker: PhantomData,
        }
    }

    pub const fn source_degree(&self) -> usize {
        N
    }

    pub const fn target_degree(&self) -> usize {
        N - 1
    }
}

pub struct TypedChainComplex<const L: usize> {
    pub dimensions: [usize; L],
    differentials: Vec<Vec<Vec<f64>>>,
}

impl<const L: usize> TypedChainComplex<L> {
    pub fn new(dimensions: [usize; L]) -> Self {
        Self {
            dimensions,
            differentials: Vec::new(),
        }
    }

    pub fn set_differential(&mut self, n: usize, matrix: Vec<Vec<f64>>) {
        assert!(n > 0 && n < L);
        while self.differentials.len() < n {
            self.differentials.push(Vec::new());
        }
        if self.differentials.len() == n {
            self.differentials.push(matrix);
        } else {
            self.differentials[n] = matrix;
        }
    }

    pub fn differential<const N: usize>(&self) -> Option<Differential<N, f64>>
    where
        [(); N - 1]:,
    {
        if N == 0 || N >= L {
            return None;
        }
        self.differentials
            .get(N)
            .map(|m| Differential::from_matrix(m.clone()))
    }

    pub fn verify_d_squared_zero(&self) -> bool {
        for n in 2..L {
            if n > self.differentials.len() || n - 1 > self.differentials.len() {
                continue;
            }
            let d_n = &self.differentials[n - 1];
            let d_n_minus_1 = &self.differentials[n - 2];

            let composed = matrix_multiply(d_n_minus_1, d_n);

            for row in &composed {
                for &val in row {
                    if val.abs() > 1e-10 {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub fn euler_characteristic(&self) -> i64 {
        self.dimensions
            .iter()
            .enumerate()
            .map(|(n, &dim)| {
                let sign = if n % 2 == 0 { 1 } else { -1 };
                sign * (dim as i64)
            })
            .sum()
    }
}

impl SimplicialComplex {
    pub fn chain_complex(&self) -> TypedChainComplex<3> {
        let dim_0 = self.vertices.len();
        let dim_1 = self.edges.len();
        let dim_2 = self.triangles.len();

        let mut complex = TypedChainComplex::new([dim_0, dim_1, dim_2]);

        let mut d1 = vec![vec![0.0; dim_1]; dim_0];
        for (e_idx, &(v0, v1)) in self.edges.iter().enumerate() {
            d1[v0][e_idx] = -1.0;
            d1[v1][e_idx] = 1.0;
        }
        complex.set_differential(1, d1);

        let mut d2 = vec![vec![0.0; dim_2]; dim_1];
        for (t_idx, &(v0, v1, v2)) in self.triangles.iter().enumerate() {
            if let Some(e01) = self.find_edge(v0, v1) {
                d2[e01][t_idx] = 1.0;
            }
            if let Some(e02) = self.find_edge(v0, v2) {
                d2[e02][t_idx] = -1.0;
            }
            if let Some(e12) = self.find_edge(v1, v2) {
                d2[e12][t_idx] = 1.0;
            }
        }
        complex.set_differential(2, d2);

        complex
    }

}

fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }

    let m = a.len();
    let n = b[0].len();
    let k = a[0].len();

    let mut result = vec![vec![0.0; n]; m];
    for i in 0..m {
        for j in 0..n {
            for l in 0..k {
                result[i][j] += a[i][l] * b[l][j];
            }
        }
    }
    result
}

#[derive(Clone, Debug)]
pub struct Cycle<const N: usize> {
    chain: Chain<N, f64>,
}

impl<const N: usize> Cycle<N> {
    pub fn try_from_chain<const M: usize>(
        chain: Chain<N, f64>,
        differential: &Differential<N, f64>,
    ) -> Option<Self>
    where
        [(); N - 1]:,
    {
        let boundary = differential.apply(&chain);
        if boundary.is_zero() {
            Some(Self { chain })
        } else {
            None
        }
    }

    pub fn as_chain(&self) -> &Chain<N, f64> {
        &self.chain
    }

    pub fn into_chain(self) -> Chain<N, f64> {
        self.chain
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_chain_operations() {
        let c1 = Chain::<2>::from_coeffs(vec![1.0, 2.0, 3.0]);
        let c2 = Chain::<2>::from_coeffs(vec![0.5, 0.5, 0.5]);

        let sum = c1.clone() + c2;
        assert!((sum.coefficients[0] - 1.5).abs() < 1e-10);
        assert_eq!(sum.degree(), 2);
    }

    #[test]
    fn test_differential_application() {
        let d: Differential<1> = Differential::from_matrix(vec![
            vec![-1.0], // coefficient of v_0
            vec![1.0],  // coefficient of v_1
        ]);

        let edge = Chain::<1>::from_coeffs(vec![1.0]);
        let boundary = d.apply(&edge);

        assert_eq!(boundary.degree(), 0);
        assert!((boundary.as_chain().coefficients[0] - (-1.0)).abs() < 1e-10);
        assert!((boundary.as_chain().coefficients[1] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_d_squared_zero_type_level() {

        let d2: Differential<2> =
            Differential::from_matrix(vec![vec![1.0, 0.0], vec![-1.0, 1.0], vec![0.0, -1.0]]);

        let c2 = Chain::<2>::from_coeffs(vec![1.0, 1.0]);
        let boundary = d2.apply(&c2);

        assert_eq!(boundary.degree(), 1);

        let c1: Chain<1> = boundary.into_chain();
        assert_eq!(c1.degree(), 1);

    }

    #[test]
    fn test_simplicial_complex() {
        let complex = SimplicialComplex {
            vertices: vec!["v0".into(), "v1".into(), "v2".into()],
            edges: vec![(0, 1), (0, 2), (1, 2)],
            triangles: vec![(0, 1, 2)],
        };

        let chain = complex.chain_complex();
        assert!(chain.verify_d_squared_zero());

        assert_eq!(chain.euler_characteristic(), 1);
    }

    #[test]
    fn test_cycle_verification() {

        let d1: Differential<1> = Differential::from_matrix(vec![
            vec![-1.0, -1.0, 0.0], // v0: from e_01, e_02
            vec![1.0, 0.0, -1.0],  // v1: to e_01, from e_12
            vec![0.0, 1.0, 1.0],   // v2: to e_02, to e_12
        ]);

        let c = Chain::<1>::from_coeffs(vec![1.0, -1.0, 1.0]);
        let cycle = Cycle::try_from_chain::<1>(c, &d1);

        assert!(cycle.is_some());
    }
}
