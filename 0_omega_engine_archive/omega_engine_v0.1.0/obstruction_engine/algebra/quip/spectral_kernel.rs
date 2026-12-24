use nalgebra::DMatrix;

pub fn clamp_eigenvalue_psd(val: f64) -> f64 {
    val.max(0.0)
}

pub fn threshold_spectral_trace(trace: f64, dim: usize, matrix: &DMatrix<f64>) -> DMatrix<f64> {
    if trace > 1e-15 {
        matrix / trace
    } else {
        DMatrix::identity(dim, dim) / dim as f64
    }
}

pub fn spectral_eigen(m: &DMatrix<f64>) -> (Vec<f64>, DMatrix<f64>) {
    let eig = nalgebra::SymmetricEigen::new(m.clone());
    let evals: Vec<f64> = eig.eigenvalues.iter().copied().collect();
    let evecs = eig.eigenvectors;
    (evals, evecs)
}

pub fn sort_eigen(evals: &[f64], evecs: &DMatrix<f64>) -> (Vec<f64>, DMatrix<f64>) {
    let n = evals.len();
    let mut indexed: Vec<(usize, f64)> = evals
        .iter()
        .enumerate()
        .map(|(i, &v)| (i, clamp_eigenvalue_psd(v)))
        .collect();

    indexed.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap());

    let sorted_evals: Vec<f64> = indexed.iter().map(|(_, v)| *v).collect();
    let mut sorted_evecs = DMatrix::zeros(n, n);
    for (new_col, &(old_col, _)) in indexed.iter().enumerate() {
        for row in 0..n {
            sorted_evecs[(row, new_col)] = evecs[(row, old_col)];
        }
    }
    (sorted_evals, sorted_evecs)
}

pub fn heat_kernel(evals: &[f64], evecs: &DMatrix<f64>, t: f64) -> DMatrix<f64> {
    let n = evals.len();
    let exp_diag = DMatrix::from_diagonal(&nalgebra::DVector::from_iterator(
        n,
        (0..n).map(|i| (-t * evals[i]).exp()),
    ));
    evecs * exp_diag * evecs.transpose()
}

pub fn spectral_diffusion(
    rho: &DMatrix<f64>,
    evals: &[f64],
    evecs: &DMatrix<f64>,
    t: f64,
) -> DMatrix<f64> {
    let k = heat_kernel(evals, evecs, t);
    let evolved = &k * rho * k.transpose();
    let evolved_sym = (evolved.clone() + evolved.transpose()) * 0.5;

    let trace: f64 = (0..evolved_sym.nrows()).map(|i| evolved_sym[(i, i)]).sum();
    threshold_spectral_trace(trace, rho.nrows(), &evolved_sym)
}

pub fn quantum_walk_step(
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
    let evolved_sym = (evolved.clone() + evolved.transpose()) * 0.5;

    let trace: f64 = (0..evolved_sym.nrows()).map(|i| evolved_sym[(i, i)]).sum();
    threshold_spectral_trace(trace, n, &evolved_sym)
}
