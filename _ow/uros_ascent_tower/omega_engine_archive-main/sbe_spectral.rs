
use nalgebra::DMatrix;

#[derive(Debug, Clone)]
pub struct GraphLaplacian {
    pub matrix: DMatrix<f64>,
    pub dim: usize,
}

impl GraphLaplacian {
    pub fn from_adjacency(adj: &DMatrix<f64>) -> Self {
        let n = adj.nrows();
        assert_eq!(n, adj.ncols(), "adjacency must be square");

        let mut laplacian = DMatrix::zeros(n, n);

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut degree = 0.0f64;
                        {
                            let mut __iter = (0..n).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        if i != j {
                                            let w = adj[(i, j)].max(0.0);
                                            laplacian[(i, j)] = -w;
                                            degree += w;
                                        }
                                    }
                                    None => break,
                                }
                            }
                        }
                        laplacian[(i, i)] = degree;
                    }
                    None => break,
                }
            }
        }

        GraphLaplacian {
            matrix: laplacian,
            dim: n,
        }
    }

    pub fn from_edges(nodes: usize, edges: &[(usize, usize)]) -> Self {
        let mut adj = DMatrix::zeros(nodes, nodes);
        {
            let mut __iter = (edges).into_iter();
            loop {
                match __iter.next() {
                    Some(&(u, v)) => {
                        if u < nodes && v < nodes {
                            adj[(u, v)] = 1.0;
                            adj[(v, u)] = 1.0;
                        }
                    }
                    None => break,
                }
            }
        }
        Self::from_adjacency(&adj)
    }

    pub fn from_correlations(
        dim: usize,
        correlations: &std::collections::HashMap<(usize, usize), f64>,
    ) -> Self {
        let mut adj = DMatrix::zeros(dim, dim);
        {
            let mut __iter = (correlations).into_iter();
            loop {
                match __iter.next() {
                    Some((&(i, j), &corr)) => {
                        if i < dim && j < dim && i != j {
                            let w = corr.abs();
                            adj[(i, j)] = w;
                            adj[(j, i)] = w;
                        }
                    }
                    None => break,
                }
            }
        }
        Self::from_adjacency(&adj)
    }

    pub fn eigen(&self) -> (Vec<f64>, DMatrix<f64>) {
        let eig = nalgebra::SymmetricEigen::new(self.matrix.clone());
        let n = eig.eigenvalues.len();

        let mut indexed: Vec<(usize, f64)> = eig
            .eigenvalues
            .iter()
            .enumerate()
            .map(|(i, &v)| (i, v.max(0.0))) // clamp numerical noise
            .collect();
        indexed.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap());

        let evals: Vec<f64> = indexed.iter().map(|(_, v)| *v).collect();
        let mut evecs = DMatrix::zeros(n, n);
        {
            let mut __iter = (indexed.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((new_col, &(old_col, _))) => {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(row) => {
                                    evecs[(row, new_col)] = eig.eigenvectors[(row, old_col)];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        (evals, evecs)
    }

    pub fn spectral_gap(&self) -> f64 {
        let (evals, _) = self.eigen();
        if evals.len() >= 2 {
            evals[1]
        } else {
            0.0
        }
    }

    pub fn connected_components(&self) -> usize {
        let (evals, _) = self.eigen();
        evals.iter().filter(|&&v| v < 1e-10).count()
    }
}

pub fn heat_kernel(laplacian: &GraphLaplacian, t: f64) -> DMatrix<f64> {
    let (evals, evecs) = laplacian.eigen();
    heat_kernel_from_eigen(&evals, &evecs, t)
}

pub fn heat_kernel_from_eigen(evals: &[f64], evecs: &DMatrix<f64>, t: f64) -> DMatrix<f64> {
    let n = evals.len();

    let exp_diag = DMatrix::from_diagonal(&nalgebra::DVector::from_iterator(
        n,
        (0..n).map(|i| (-t * evals[i]).exp()),
    ));

    evecs * exp_diag * evecs.transpose()
}

pub fn spectral_diffusion(rho: &DMatrix<f64>, laplacian: &GraphLaplacian, t: f64) -> DMatrix<f64> {
    let (evals, evecs) = laplacian.eigen();
    spectral_diffusion_from_eigen(rho, &evals, &evecs, t)
}

pub fn spectral_diffusion_from_eigen(
    rho: &DMatrix<f64>,
    evals: &[f64],
    evecs: &DMatrix<f64>,
    t: f64,
) -> DMatrix<f64> {
    let k = heat_kernel_from_eigen(evals, evecs, t);
    let evolved = &k * rho * k.transpose();

    let trace: f64 = (0..evolved.nrows()).map(|i| evolved[(i, i)]).sum();
    if trace > 1e-15 {
        evolved / trace
    } else {
        DMatrix::identity(rho.nrows(), rho.ncols()) / rho.nrows() as f64
    }
}

pub fn quantum_walk_step(rho: &DMatrix<f64>, laplacian: &GraphLaplacian, t: f64) -> DMatrix<f64> {
    let (evals, evecs) = laplacian.eigen();
    quantum_walk_step_from_eigen(rho, &evals, &evecs, t)
}

pub fn quantum_walk_step_from_eigen(
    rho: &DMatrix<f64>,
    evals: &[f64],
    evecs: &DMatrix<f64>,
    t: f64,
) -> DMatrix<f64> {
    let n = evals.len();

    let cos_diag = DMatrix::from_diagonal(&nalgebra::DVector::from_iterator(
        n,
        (0..n).map(|i| (t * evals[i]).cos()),
    ));

    let u = evecs * cos_diag * evecs.transpose();

    let evolved = &u * rho * u.transpose();

    let trace: f64 = (0..evolved.nrows()).map(|i| evolved[(i, i)]).sum();
    if trace > 1e-15 {
        evolved / trace
    } else {
        DMatrix::identity(n, n) / n as f64
    }
}

pub fn dirichlet_energy(rho: &DMatrix<f64>, laplacian: &GraphLaplacian) -> f64 {
    let product = rho * &laplacian.matrix;
    (0..product.nrows()).map(|i| product[(i, i)]).sum()
}

#[derive(Debug, Clone)]
pub struct SpectralEvolutionParams {
    pub diffusion_time: f64,
    pub walk_time: f64,
    pub walk_blend: f64,
}

impl Default for SpectralEvolutionParams {
    fn default() -> Self {
        SpectralEvolutionParams {
            diffusion_time: 0.1,
            walk_time: 0.5,
            walk_blend: 0.3,
        }
    }
}

pub fn spectral_evolve(
    rho: &DMatrix<f64>,
    laplacian: &GraphLaplacian,
    params: &SpectralEvolutionParams,
) -> DMatrix<f64> {
    let alpha = params.walk_blend.clamp(0.0, 1.0);

    let (evals, evecs) = laplacian.eigen();

    let diffused = spectral_diffusion_from_eigen(rho, &evals, &evecs, params.diffusion_time);

    if alpha < 1e-10 {
        return diffused;
    }

    let walked = quantum_walk_step_from_eigen(rho, &evals, &evecs, params.walk_time);

    let blended = &diffused * (1.0 - alpha) + &walked * alpha;

    let trace: f64 = (0..blended.nrows()).map(|i| blended[(i, i)]).sum();
    if trace > 1e-15 {
        blended / trace
    } else {
        DMatrix::identity(rho.nrows(), rho.ncols()) / rho.nrows() as f64
    }
}
