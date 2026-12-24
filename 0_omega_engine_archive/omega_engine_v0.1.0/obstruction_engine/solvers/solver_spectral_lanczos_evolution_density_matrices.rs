use crate::obstruction_engine::solvers::solver_spectral_lanczos_iteration::lanczos;
use crate::obstruction_engine::types::lanczos_types::{LanczosConfig, LanczosResult};
use nalgebra::DMatrix;

#[derive(Debug, Clone)]
pub struct SpectralLanczosOperatorResult {
    pub operator: DMatrix<f64>,
    pub lanczos: LanczosResult,
    pub tolerance_used: f64,
    pub spectral_residual: f64,
}

#[derive(Debug, Clone)]
pub struct SpectralLanczosEvolutionResult {
    pub evolved_density: DMatrix<f64>,
    pub kernel: DMatrix<f64>,
    pub lanczos: LanczosResult,
    pub trace_before: f64,
    pub trace_after: f64,
    pub hermiticity_residual: f64,
    pub tolerance_used: f64,
}

fn apply_evolution(
    kernel: &DMatrix<f64>,
    rho: &DMatrix<f64>,
    _config: &LanczosConfig,
) -> DMatrix<f64> {
    kernel * rho * kernel.transpose()
}

fn reconstruct_spectral_operator<F: Fn(f64) -> f64>(
    laplacian: &DMatrix<f64>,
    t: f64,
    k: usize,
    config: &LanczosConfig,
    spectral_fn: F,
) -> Result<SpectralLanczosOperatorResult, String> {
    if laplacian.nrows() != laplacian.ncols() {
        return Err("spectral reconstruction requires a square Laplacian".to_string());
    }
    if !t.is_finite() {
        return Err("spectral reconstruction time parameter is non-finite".to_string());
    }
    let n = laplacian.nrows();
    let k = k.min(n);

    let result = lanczos(laplacian, k, true, config)?;
    let evecs = result
        .eigenvectors
        .as_ref()
        .ok_or_else(|| "lanczos did not return eigenvectors".to_string())?;

    let actual_k = result.eigenvalues.len();
    let mut operator = DMatrix::zeros(n, n);

    for i in 0..actual_k {
        let coeff = spectral_fn(t * result.eigenvalues[i].max(0.0));
        let v = evecs.column(i);
        for r in 0..n {
            for c in r..n {
                let contribution = coeff * v[r] * v[c];
                operator[(r, c)] += contribution;
                if r != c {
                    operator[(c, r)] += contribution;
                }
            }
        }
    }

    let spectral_residual = result.max_residual;
    Ok(SpectralLanczosOperatorResult {
        operator,
        lanczos: result,
        tolerance_used: config.invariant_subspace_tolerance,
        spectral_residual,
    })
}

pub fn heat_kernel_lanczos(
    laplacian: &DMatrix<f64>,
    t: f64,
    k: usize,
    config: &LanczosConfig,
) -> Result<SpectralLanczosOperatorResult, String> {
    reconstruct_spectral_operator(laplacian, t, k, config, |x| (-x).exp())
}

pub fn cosine_kernel_lanczos(
    laplacian: &DMatrix<f64>,
    t: f64,
    k: usize,
    config: &LanczosConfig,
) -> Result<SpectralLanczosOperatorResult, String> {
    reconstruct_spectral_operator(laplacian, t, k, config, |x| x.cos())
}

pub fn spectral_diffusion_lanczos(
    rho: &DMatrix<f64>,
    laplacian: &DMatrix<f64>,
    t: f64,
    k: usize,
    config: &LanczosConfig,
) -> Result<SpectralLanczosEvolutionResult, String> {
    if rho.nrows() != rho.ncols() || rho.nrows() != laplacian.nrows() {
        return Err("density matrix must be square and match the Laplacian dimension".to_string());
    }
    let operator_result = heat_kernel_lanczos(laplacian, t, k, config)?;
    let evolved_density = apply_evolution(&operator_result.operator, rho, config);
    let hermiticity_residual = (&evolved_density - evolved_density.transpose()).amax();
    Ok(SpectralLanczosEvolutionResult {
        trace_before: rho.trace(),
        trace_after: evolved_density.trace(),
        evolved_density,
        kernel: operator_result.operator,
        lanczos: operator_result.lanczos,
        hermiticity_residual,
        tolerance_used: config.invariant_subspace_tolerance,
    })
}

pub fn cosine_walk_lanczos(
    rho: &DMatrix<f64>,
    laplacian: &DMatrix<f64>,
    t: f64,
    k: usize,
    config: &LanczosConfig,
) -> Result<SpectralLanczosEvolutionResult, String> {
    if rho.nrows() != rho.ncols() || rho.nrows() != laplacian.nrows() {
        return Err("density matrix must be square and match the Laplacian dimension".to_string());
    }
    let operator_result = cosine_kernel_lanczos(laplacian, t, k, config)?;
    let evolved_density = apply_evolution(&operator_result.operator, rho, config);
    let hermiticity_residual = (&evolved_density - evolved_density.transpose()).amax();
    Ok(SpectralLanczosEvolutionResult {
        trace_before: rho.trace(),
        trace_after: evolved_density.trace(),
        evolved_density,
        kernel: operator_result.operator,
        lanczos: operator_result.lanczos,
        hermiticity_residual,
        tolerance_used: config.invariant_subspace_tolerance,
    })
}
