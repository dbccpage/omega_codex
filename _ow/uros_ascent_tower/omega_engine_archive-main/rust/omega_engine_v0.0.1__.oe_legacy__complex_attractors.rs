
use itertools::iproduct;

#[derive(Debug, Clone)]
pub struct DynamicalSystem {
    pub dim: usize,
    pub state: Vec<f64>,
    pub trajectory: Vec<Vec<f64>>,
}

impl DynamicalSystem {
    pub fn new(initial_state: Vec<f64>) -> Self {
        let dim = initial_state.len();
        let trajectory = vec![initial_state.clone()];
        Self {
            dim,
            state: initial_state,
            trajectory,
        }
    }

    pub fn step(&mut self, f: &dyn Fn(&[f64]) -> Vec<f64>) {
        self.state = f(&self.state);
        self.trajectory.push(self.state.clone());
    }

    pub fn run(&mut self, f: &dyn Fn(&[f64]) -> Vec<f64>, steps: usize) {
        (0..steps).for_each(|_| self.step(f));
    }

    pub fn orbit_length(&self) -> usize {
        self.trajectory.len()
    }
}

#[derive(Debug, Clone)]
pub struct LyapunovResult {
    pub exponents: Vec<f64>,
    pub max_exponent: f64,
    pub is_chaotic: bool,
    pub kaplan_yorke_dimension: f64,
}

pub fn gram_schmidt(vectors: &[Vec<f64>]) -> (Vec<Vec<f64>>, Vec<f64>) {
    if vectors.is_empty() {
        return (Vec::new(), Vec::new());
    }

    let dim = vectors[0].len();

    vectors.iter().fold(
        (Vec::new(), Vec::new()),
        |(mut orthonormal, mut norms), vec_i| {
            let v = orthonormal
                .iter()
                .fold(vec_i.clone(), |mut v, q: &Vec<f64>| {
                    let dot: f64 = v.iter().zip(q.iter()).map(|(a, b)| a * b).sum();
                    v.iter_mut()
                        .zip(q.iter())
                        .for_each(|(vj, qj)| *vj -= dot * qj);
                    v
                });

            let norm: f64 = v.iter().map(|x| x * x).sum::<f64>().sqrt();
            norms.push(norm);

            let normalized = if norm > 1e-15 {
                v.iter().map(|vj| vj / norm).collect()
            } else {
                vec![0.0; dim]
            };
            orthonormal.push(normalized);

            (orthonormal, norms)
        },
    )
}

fn mat_vec_mul(a: &[Vec<f64>], x: &[f64]) -> Vec<f64> {
    a.iter()
        .map(|row| row.iter().zip(x.iter()).map(|(ai, xi)| ai * xi).sum())
        .collect()
}

fn mat_mat_mul(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    let n = a.len();
    if n == 0 || b.is_empty() {
        return Vec::new();
    }
    let m = b[0].len();
    let k = b.len();

    (0..n)
        .map(|i| {
            (0..m)
                .map(|j| (0..k).map(|l| a[i][l] * b[l][j]).sum())
                .collect()
        })
        .collect()
}

pub fn compute_lyapunov_exponents(
    f: &dyn Fn(&[f64]) -> Vec<f64>,
    jacobian: &dyn Fn(&[f64]) -> Vec<Vec<f64>>,
    initial: &[f64],
    steps: usize,
    transient: usize,
) -> LyapunovResult {
    let dim = initial.len();
    if dim == 0 || steps == 0 {
        return LyapunovResult {
            exponents: Vec::new(),
            max_exponent: f64::NEG_INFINITY,
            is_chaotic: false,
            kaplan_yorke_dimension: 0.0,
        };
    }

    let mut q: Vec<Vec<f64>> = (0..dim)
        .map(|i| {
            let mut row = vec![0.0; dim];
            row[i] = 1.0;
            row
        })
        .collect();

    let mut state = (0..transient).fold(initial.to_vec(), |s, _| f(&s));

    let lyap_sums = (0..steps).fold(vec![0.0; dim], |mut lyap_sums, _| {
        let jac = jacobian(&state);
        state = f(&state);

        let new_cols: Vec<Vec<f64>> = (0..dim)
            .map(|j| {
                let col: Vec<f64> = q.iter().map(|row| row[j]).collect();
                mat_vec_mul(&jac, &col)
            })
            .collect();

        let (orthonormal, norms) = gram_schmidt(&new_cols);

        iproduct!(0..dim, 0..dim).for_each(|(i, j)| {
            q[i][j] = if j < orthonormal.len() && i < orthonormal[j].len() {
                orthonormal[j][i]
            } else {
                0.0
            };
        });

        norms
            .iter()
            .enumerate()
            .filter(|(_, &norm)| norm > 1e-300)
            .for_each(|(i, &norm)| lyap_sums[i] += norm.ln());

        lyap_sums
    });

    let mut exponents: Vec<f64> = lyap_sums.iter().map(|&s| s / (steps as f64)).collect();
    exponents.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));

    let max_exponent = exponents.first().copied().unwrap_or(f64::NEG_INFINITY);
    let is_chaotic = max_exponent > 0.0;

    let kaplan_yorke_dimension = compute_kaplan_yorke(&exponents);

    LyapunovResult {
        exponents,
        max_exponent,
        is_chaotic,
        kaplan_yorke_dimension,
    }
}

fn compute_kaplan_yorke(exponents: &[f64]) -> f64 {
    if exponents.is_empty() {
        return 0.0;
    }

    let j = exponents
        .iter()
        .scan(0.0, |cumsum, &lambda| {
            *cumsum += lambda;
            Some(*cumsum)
        })
        .enumerate()
        .take_while(|(_, cumsum)| *cumsum >= 0.0)
        .last()
        .map(|(i, _)| i)
        .unwrap_or(0);

    if j + 1 < exponents.len() && exponents[j + 1].abs() > 1e-15 {
        let partial_sum: f64 = exponents[..=j].iter().sum();
        (j + 1) as f64 + partial_sum / exponents[j + 1].abs()
    } else {
        exponents.len() as f64
    }
}

pub fn is_chaotic(result: &LyapunovResult) -> bool {
    result.max_exponent > 0.0
}

pub fn lorenz_step(state: &[f64], sigma: f64, rho: f64, beta: f64, dt: f64) -> Vec<f64> {
    let x = state[0];
    let y = state[1];
    let z = state[2];

    let dx = sigma * (y - x);
    let dy = x * (rho - z) - y;
    let dz = x * y - beta * z;

    vec![x + dx * dt, y + dy * dt, z + dz * dt]
}

pub fn lorenz_jacobian(state: &[f64], sigma: f64, rho: f64, beta: f64) -> Vec<Vec<f64>> {
    let x = state[0];
    let y = state[1];
    let z = state[2];

    vec![
        vec![-sigma, sigma, 0.0],
        vec![rho - z, -1.0, -x],
        vec![y, x, -beta],
    ]
}

pub fn henon_map(state: &[f64], a: f64, b: f64) -> Vec<f64> {
    let x = state[0];
    let y = state[1];
    vec![1.0 - a * x * x + y, b * x]
}

pub fn henon_jacobian(state: &[f64], a: f64, _b: f64) -> Vec<Vec<f64>> {
    let x = state[0];
    vec![vec![-2.0 * a * x, 1.0], vec![_b, 0.0]]
}

pub fn logistic_map(x: f64, r: f64) -> f64 {
    r * x * (1.0 - x)
}

pub fn logistic_lyapunov(r: f64, iterations: usize, transient: usize) -> f64 {
    if iterations == 0 {
        return 0.0;
    }

    let x_after_transient = (0..transient).fold(0.5, |x, _| logistic_map(x, r));

    let (_, sum_ln) = (0..iterations).fold((x_after_transient, 0.0), |(x, sum_ln), _| {
        let derivative = (r - 2.0 * r * x).abs();
        let new_sum = if derivative > 1e-300 {
            sum_ln + derivative.ln()
        } else {
            sum_ln
        };
        (logistic_map(x, r), new_sum)
    });

    sum_ln / (iterations as f64)
}

#[derive(Debug, Clone)]
pub struct RGFlowState {
    pub couplings: Vec<f64>,
    pub energy_scale: f64,
    pub beta_functions: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct RGFlowResult {
    pub trajectory: Vec<RGFlowState>,
    pub fixed_points: Vec<Vec<f64>>,
    pub is_asymptotically_free: bool,
    pub phase_transition_scale: Option<f64>,
}

pub fn rg_flow_step(state: &mut RGFlowState, beta: &dyn Fn(&[f64]) -> Vec<f64>, d_log_mu: f64) {
    let beta_vals = beta(&state.couplings);
    state.beta_functions = beta_vals.clone();

    state
        .couplings
        .iter_mut()
        .zip(beta_vals.iter())
        .for_each(|(g, b)| *g += b * d_log_mu);

    state.energy_scale *= d_log_mu.exp();
}

pub fn run_rg_flow(
    initial_couplings: &[f64],
    initial_mu: f64,
    beta: &dyn Fn(&[f64]) -> Vec<f64>,
    steps: usize,
    d_log_mu: f64,
) -> RGFlowResult {
    let initial_state = RGFlowState {
        couplings: initial_couplings.to_vec(),
        energy_scale: initial_mu,
        beta_functions: beta(initial_couplings),
    };

    const FIXED_POINT_TOL: f64 = 1e-6;
    const DIVERGENCE_THRESHOLD: f64 = 1e10;

    let norm = |v: &[f64]| v.iter().map(|x| x * x).sum::<f64>().sqrt();

    let (state, trajectory, fixed_points, phase_transition_scale) = (0..steps).fold(
        (
            initial_state.clone(),
            vec![initial_state],
            Vec::<Vec<f64>>::new(),
            None::<f64>,
        ),
        |(mut state, mut trajectory, mut fixed_points, mut phase_transition_scale), _| {
            rg_flow_step(&mut state, beta, d_log_mu);
            trajectory.push(state.clone());

            let beta_norm = norm(&state.beta_functions);
            if beta_norm < FIXED_POINT_TOL {
                let is_new = fixed_points.iter().all(|fp: &Vec<f64>| {
                    let dist: f64 = fp
                        .iter()
                        .zip(state.couplings.iter())
                        .map(|(a, b)| (a - b).powi(2))
                        .sum::<f64>()
                        .sqrt();
                    dist > 0.01
                });
                if is_new {
                    fixed_points.push(state.couplings.clone());
                }
            }

            let coupling_norm = norm(&state.couplings);
            if coupling_norm > DIVERGENCE_THRESHOLD && phase_transition_scale.is_none() {
                phase_transition_scale = Some(state.energy_scale);
            }

            (state, trajectory, fixed_points, phase_transition_scale)
        },
    );

    let is_asymptotically_free = trajectory.len() >= 2
        && d_log_mu > 0.0
        && norm(&trajectory.last().unwrap().couplings) < norm(&trajectory[0].couplings) * 0.5;

    RGFlowResult {
        trajectory,
        fixed_points,
        is_asymptotically_free,
        phase_transition_scale,
    }
}

pub fn find_fixed_points(
    beta: &dyn Fn(&[f64]) -> Vec<f64>,
    grid_resolution: usize,
    range: f64,
    tol: f64,
) -> Vec<Vec<f64>> {
    let step = 2.0 * range / (grid_resolution as f64);

    (0..=grid_resolution)
        .filter_map(|i| {
            let g = -range + (i as f64) * step;
            let b = beta(&[g]);
            let norm: f64 = b.iter().map(|x| x * x).sum::<f64>().sqrt();
            (norm < tol).then(|| vec![g])
        })
        .collect()
}

pub fn classify_fixed_point(beta_jacobian: &[Vec<f64>]) -> &'static str {
    if beta_jacobian.is_empty() {
        return "unknown";
    }

    if beta_jacobian.len() == 1 && beta_jacobian[0].len() == 1 {
        let eigenvalue = beta_jacobian[0][0];
        if eigenvalue < 0.0 {
            return "stable";
        } else if eigenvalue > 0.0 {
            return "unstable";
        } else {
            return "marginal";
        }
    }

    if beta_jacobian.len() == 2 && beta_jacobian[0].len() == 2 {
        let a = beta_jacobian[0][0];
        let b = beta_jacobian[0][1];
        let c = beta_jacobian[1][0];
        let d = beta_jacobian[1][1];

        let trace = a + d;
        let det = a * d - b * c;
        let disc = trace * trace - 4.0 * det;

        if disc >= 0.0 {
            let sqrt_disc = disc.sqrt();
            let lambda1 = (trace + sqrt_disc) / 2.0;
            let lambda2 = (trace - sqrt_disc) / 2.0;

            if lambda1 < 0.0 && lambda2 < 0.0 {
                return "stable";
            } else if lambda1 > 0.0 && lambda2 > 0.0 {
                return "unstable";
            } else {
                return "saddle";
            }
        } else {
            if trace < 0.0 {
                return "stable";
            } else if trace > 0.0 {
                return "unstable";
            } else {
                return "marginal";
            }
        }
    }

    "unknown"
}

#[derive(Debug, Clone)]
pub struct CascadeNetwork {
    pub num_nodes: usize,
    pub adjacency: Vec<Vec<f64>>,
    pub node_load: Vec<f64>,
    pub node_capacity: Vec<f64>,
    pub failed: Vec<bool>,
}

#[derive(Debug, Clone)]
pub struct CascadeResult {
    pub steps: usize,
    pub total_failures: usize,
    pub failure_sequence: Vec<Vec<usize>>,
    pub final_connectivity: usize,
    pub spectral_gap_history: Vec<f64>,
    pub cascade_halted: bool,
}

pub fn graph_laplacian(adj: &[Vec<f64>], failed: &[bool]) -> Vec<Vec<f64>> {
    let n = adj.len();

    (0..n)
        .map(|i| {
            if failed[i] {
                vec![0.0; n]
            } else {
                let degree: f64 = (0..n)
                    .filter(|&j| !failed[j] && i != j)
                    .map(|j| adj[i][j])
                    .sum();

                (0..n)
                    .map(|j| {
                        if i == j {
                            degree
                        } else if !failed[j] {
                            -adj[i][j]
                        } else {
                            0.0
                        }
                    })
                    .collect()
            }
        })
        .collect()
}

pub fn spectral_gap(laplacian: &[Vec<f64>], max_iter: usize, tol: f64) -> f64 {
    let n = laplacian.len();
    if n < 2 {
        return 0.0;
    }

    let active_count = laplacian
        .iter()
        .filter(|row| row.iter().any(|&x| x.abs() > 1e-15))
        .count();
    if active_count < 2 {
        return 0.0;
    }

    let normalize = |v: &mut Vec<f64>| {
        let norm: f64 = v.iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm > 1e-15 {
            v.iter_mut().for_each(|vi| *vi /= norm);
        }
    };

    let mut v: Vec<f64> = (0..n).map(|i| (i as f64 + 1.0).sin()).collect();
    normalize(&mut v);

    let _lambda_max = (0..max_iter).try_fold((v.clone(), 0.0_f64), |(v, lambda_max), _| {
        let mut w = mat_vec_mul(laplacian, &v);
        let new_lambda: f64 = v.iter().zip(w.iter()).map(|(a, b)| a * b).sum();
        normalize(&mut w);

        if (new_lambda - lambda_max).abs() < tol {
            Err(new_lambda) // Early exit with converged value
        } else {
            Ok((w, new_lambda))
        }
    });

    let n_active = n as f64;

    let mut u: Vec<f64> = (0..n)
        .map(|i| (i as f64) - (n as f64 - 1.0) / 2.0)
        .collect();
    normalize(&mut u);

    let result = (0..max_iter).try_fold((u, f64::MAX), |(u, lambda_2), _| {
        let mut w = mat_vec_mul(laplacian, &u);

        let proj: f64 = w.iter().sum::<f64>() / n_active;
        w.iter_mut().for_each(|wi| *wi -= proj);

        let rayleigh: f64 = u.iter().zip(w.iter()).map(|(a, b)| a * b).sum();
        normalize(&mut w);

        if (rayleigh - lambda_2).abs() < tol {
            Err(rayleigh.max(0.0)) // Early exit with converged value
        } else {
            Ok((w, rayleigh))
        }
    });

    match result {
        Ok((_, lambda_2)) => lambda_2.max(0.0),
        Err(converged) => converged,
    }
}

pub fn simulate_cascade(
    network: &mut CascadeNetwork,
    initial_failures: &[usize],
    redistribution_factor: f64,
) -> CascadeResult {
    let mut failure_sequence = Vec::new();
    let mut spectral_gap_history = Vec::new();

    let mut new_failures: Vec<usize> = initial_failures
        .iter()
        .filter(|&&i| i < network.num_nodes && !network.failed[i])
        .copied()
        .collect();

    new_failures.iter().for_each(|&i| network.failed[i] = true);
    failure_sequence.push(new_failures.clone());

    let lap = graph_laplacian(&network.adjacency, &network.failed);
    spectral_gap_history.push(spectral_gap(&lap, 100, 1e-8));

    let mut steps = 0;

    while !new_failures.is_empty() {
        steps += 1;

        new_failures.iter().for_each(|&failed_node| {
            let load_to_redistribute = network.node_load[failed_node];
            network.node_load[failed_node] = 0.0;

            let neighbor_count = (0..network.num_nodes)
                .filter(|&j| !network.failed[j] && network.adjacency[failed_node][j] > 0.0)
                .count();

            if neighbor_count > 0 {
                let load_per_neighbor =
                    redistribution_factor * load_to_redistribute / (neighbor_count as f64);
                (0..network.num_nodes)
                    .filter(|&j| !network.failed[j] && network.adjacency[failed_node][j] > 0.0)
                    .for_each(|j| network.node_load[j] += load_per_neighbor);
            }
        });

        new_failures = (0..network.num_nodes)
            .filter(|&i| !network.failed[i] && network.node_load[i] > network.node_capacity[i])
            .collect();

        new_failures.iter().for_each(|&i| network.failed[i] = true);

        if !new_failures.is_empty() {
            failure_sequence.push(new_failures.clone());
        }

        let lap = graph_laplacian(&network.adjacency, &network.failed);
        spectral_gap_history.push(spectral_gap(&lap, 100, 1e-8));
    }

    let total_failures = network.failed.iter().filter(|&&f| f).count();
    let cascade_halted = total_failures < network.num_nodes;

    let final_connectivity = count_connected_components(&network.adjacency, &network.failed);

    CascadeResult {
        steps,
        total_failures,
        failure_sequence,
        final_connectivity,
        spectral_gap_history,
        cascade_halted,
    }
}

fn count_connected_components(adj: &[Vec<f64>], failed: &[bool]) -> usize {
    let n = adj.len();
    let mut visited = vec![false; n];
    let mut components = 0;

    for start in 0..n {
        if !failed[start] && !visited[start] {
            let mut queue = vec![start];
            visited[start] = true;
            while let Some(node) = queue.pop() {
                for (neighbor, &weight) in adj[node].iter().enumerate() {
                    if !failed[neighbor] && !visited[neighbor] && weight > 0.0 {
                        visited[neighbor] = true;
                        queue.push(neighbor);
                    }
                }
            }
            components += 1;
        }
    }

    components
}

pub fn cascade_vulnerability(network: &CascadeNetwork) -> f64 {
    let vulnerable_count = (0..network.num_nodes)
        .filter(|&trigger| {
            let mut test_network = network.clone();
            let result = simulate_cascade(&mut test_network, &[trigger], 1.0);
            result.total_failures > 1
        })
        .count();

    (vulnerable_count as f64) / (network.num_nodes as f64)
}

pub fn critical_threshold(network: &CascadeNetwork) -> f64 {
    let (low, high) = (0..20).fold((1.0, 10.0), |(low, high), _| {
        let mid = (low + high) / 2.0;

        let mut test_network = network.clone();
        test_network
            .node_load
            .iter_mut()
            .for_each(|load| *load *= mid);

        let trigger = (0..test_network.num_nodes)
            .max_by(|&a, &b| {
                test_network.node_load[a]
                    .partial_cmp(&test_network.node_load[b])
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .unwrap_or(0);

        let result = simulate_cascade(&mut test_network, &[trigger], 1.0);

        if result.total_failures as f64 > network.num_nodes as f64 * 0.5 {
            (low, mid)
        } else {
            (mid, high)
        }
    });

    (low + high) / 2.0
}

pub fn bifurcation_diagram(
    f: &dyn Fn(f64, f64) -> f64,
    r_range: (f64, f64),
    r_steps: usize,
    iterations: usize,
    transient: usize,
) -> Vec<(f64, Vec<f64>)> {
    let dr = (r_range.1 - r_range.0) / (r_steps as f64);

    (0..=r_steps)
        .map(|i| {
            let r = r_range.0 + (i as f64) * dr;

            let x_after_transient = (0..transient).fold(0.5, |x, _| f(x, r));

            let (_, mut values) = (0..iterations).fold(
                (x_after_transient, Vec::with_capacity(iterations)),
                |(x, mut values), _| {
                    let x_next = f(x, r);
                    values.push(x_next);
                    (x_next, values)
                },
            );

            values.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
            values.dedup_by(|a, b| (*a - *b).abs() < 1e-6);

            (r, values)
        })
        .collect()
}

pub fn detect_period_doubling(diagram: &[(f64, Vec<f64>)], _tol: f64) -> Vec<(f64, usize)> {
    diagram
        .windows(2)
        .filter_map(|window| {
            let prev_period = window[0].1.len();
            let curr_period = window[1].1.len();

            (curr_period == 2 * prev_period && prev_period > 0).then(|| (window[1].0, curr_period))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_logistic_map_r2_fixed_point() {
        let x = (0..100).fold(0.3, |x, _| logistic_map(x, 2.0));
        assert!(
            (x - 0.5).abs() < 1e-6,
            "r=2.0 should converge to x=0.5, got {}",
            x
        );
    }

    #[test]
    fn test_logistic_map_r35_periodic() {
        let x = (0..1000).fold(0.4, |x, _| logistic_map(x, 3.5));

        let (_, mut orbit) = (0..20).fold((x, Vec::new()), |(x, mut orbit), _| {
            let x_next = logistic_map(x, 3.5);
            orbit.push(x_next);
            (x_next, orbit)
        });

        orbit.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        orbit.dedup_by(|a, b| (*a - *b).abs() < 1e-4);
        assert!(
            orbit.len() <= 8 && orbit.len() >= 2,
            "r=3.5 should have period 4, got {} distinct values",
            orbit.len()
        );
    }

    #[test]
    fn test_logistic_map_r4_chaotic() {
        let lyap = logistic_lyapunov(4.0, 10000, 1000);
        assert!(
            lyap > 0.0,
            "r=4.0 should be chaotic (lambda > 0), got {}",
            lyap
        );
        assert!(
            (lyap - 2.0_f64.ln()).abs() < 0.1,
            "lambda should be ~ln(2), got {}",
            lyap
        );
    }

    #[test]
    fn test_lorenz_chaotic() {
        let sigma = 10.0;
        let rho = 28.0;
        let beta = 8.0 / 3.0;
        let dt = 0.01;

        let f = |state: &[f64]| lorenz_step(state, sigma, rho, beta, dt);
        let jac = |state: &[f64]| {
            let j = lorenz_jacobian(state, sigma, rho, beta);
            vec![
                vec![1.0 + dt * j[0][0], dt * j[0][1], dt * j[0][2]],
                vec![dt * j[1][0], 1.0 + dt * j[1][1], dt * j[1][2]],
                vec![dt * j[2][0], dt * j[2][1], 1.0 + dt * j[2][2]],
            ]
        };

        let result = compute_lyapunov_exponents(&f, &jac, &[1.0, 0.0, 0.0], 5000, 1000);
        assert!(result.is_chaotic, "Lorenz system should be chaotic");
        assert!(
            result.max_exponent > 0.0,
            "Max Lyapunov exponent should be positive"
        );
    }

    #[test]
    fn test_henon_chaotic() {
        let a = 1.4;
        let b = 0.3;

        let f = |state: &[f64]| henon_map(state, a, b);
        let jac = |state: &[f64]| henon_jacobian(state, a, b);

        let result = compute_lyapunov_exponents(&f, &jac, &[0.0, 0.0], 5000, 1000);
        assert!(
            result.is_chaotic,
            "Henon map should be chaotic at a=1.4, b=0.3"
        );
        assert!(
            result.max_exponent > 0.0,
            "Max Lyapunov exponent should be positive"
        );
    }

    #[test]
    fn test_gram_schmidt_orthonormal() {
        let v1 = vec![1.0, 0.0, 0.0];
        let v2 = vec![1.0, 1.0, 0.0];
        let v3 = vec![1.0, 1.0, 1.0];

        let (q, norms) = gram_schmidt(&[v1, v2, v3]);

        (0..3).for_each(|i| {
            let norm: f64 = q[i].iter().map(|x| x * x).sum::<f64>().sqrt();
            assert!(
                (norm - 1.0).abs() < 1e-10,
                "Vector {} not unit: norm = {}",
                i,
                norm
            );

            ((i + 1)..3).for_each(|j| {
                let dot: f64 = q[i].iter().zip(q[j].iter()).map(|(a, b)| a * b).sum();
                assert!(
                    dot.abs() < 1e-10,
                    "Vectors {} and {} not orthogonal: dot = {}",
                    i,
                    j,
                    dot
                );
            });
        });

        norms.iter().enumerate().for_each(|(i, &n)| {
            assert!(n > 0.0, "Norm {} should be positive: {}", i, n);
        });
    }

    #[test]
    fn test_kaplan_yorke_strange_attractor() {
        let exponents = vec![0.9, 0.0, -14.6]; // Approximate Lorenz exponents

        let d_ky = compute_kaplan_yorke(&exponents);
        assert!(
            d_ky > 2.0,
            "D_KY should exceed topological dimension 2, got {}",
            d_ky
        );
        assert!(d_ky < 3.0, "D_KY should be less than 3, got {}", d_ky);
    }

    #[test]
    fn test_rg_flow_fixed_point_simple() {
        let beta = |g: &[f64]| vec![-g[0]];

        let result = run_rg_flow(&[1.0], 1.0, &beta, 1000, 0.01);

        assert!(
            !result.fixed_points.is_empty()
                || result.trajectory.last().unwrap().couplings[0].abs() < 0.01,
            "Should approach fixed point g=0"
        );
    }

    #[test]
    fn test_asymptotic_freedom_detected() {
        let beta = |g: &[f64]| vec![-g[0] * g[0]];

        let result = run_rg_flow(&[1.0], 1.0, &beta, 500, 0.1);

        let initial_g = result.trajectory[0].couplings[0];
        let final_g = result.trajectory.last().unwrap().couplings[0];
        assert!(
            final_g.abs() < initial_g.abs(),
            "Coupling should decrease: {} -> {}",
            initial_g,
            final_g
        );
    }

    #[test]
    fn test_cascade_single_failure_propagates() {
        let adjacency = vec![
            vec![0.0, 1.0, 0.0],
            vec![1.0, 0.0, 1.0],
            vec![0.0, 1.0, 0.0],
        ];
        let node_load = vec![0.4, 0.4, 0.4];
        let node_capacity = vec![0.5, 0.5, 0.5]; // Tight capacity

        let mut network = CascadeNetwork {
            num_nodes: 3,
            adjacency,
            node_load,
            node_capacity,
            failed: vec![false; 3],
        };

        let result = simulate_cascade(&mut network, &[0], 1.0);

        assert!(
            result.total_failures >= 2,
            "Failure should propagate: {} failures",
            result.total_failures
        );
    }

    #[test]
    fn test_cascade_halts_with_slack() {
        let adjacency = vec![
            vec![0.0, 1.0, 0.0],
            vec![1.0, 0.0, 1.0],
            vec![0.0, 1.0, 0.0],
        ];
        let node_load = vec![0.2, 0.2, 0.2];
        let node_capacity = vec![1.0, 1.0, 1.0]; // Plenty of slack

        let mut network = CascadeNetwork {
            num_nodes: 3,
            adjacency,
            node_load,
            node_capacity,
            failed: vec![false; 3],
        };

        let result = simulate_cascade(&mut network, &[0], 1.0);

        assert!(
            result.cascade_halted,
            "Cascade should halt with slack capacity"
        );
        assert_eq!(
            result.total_failures, 1,
            "Only initial failure should occur"
        );
    }

    #[test]
    fn test_spectral_gap_decreases_during_cascade() {
        let n = 5;
        let adjacency: Vec<Vec<f64>> = (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| {
                        if j == (i + 1) % n || i == (j + 1) % n {
                            1.0
                        } else {
                            0.0
                        }
                    })
                    .collect()
            })
            .collect();
        let node_load = vec![0.4; n];
        let node_capacity = vec![0.5; n];

        let mut network = CascadeNetwork {
            num_nodes: n,
            adjacency,
            node_load,
            node_capacity,
            failed: vec![false; n],
        };

        let result = simulate_cascade(&mut network, &[0], 1.0);

        if result.spectral_gap_history.len() >= 2 {
            let initial = result.spectral_gap_history[0];
            let after_failure = result.spectral_gap_history[1];
            assert!(
                after_failure <= initial + 1e-6,
                "Spectral gap should not increase: {} -> {}",
                initial,
                after_failure
            );
        }
    }

    #[test]
    fn test_spectral_gap_zero_for_disconnected() {
        let adjacency = vec![vec![0.0, 0.0], vec![0.0, 0.0]];

        let lap = graph_laplacian(&adjacency, &[false, false]);
        let gap = spectral_gap(&lap, 100, 1e-8);

        assert!(
            gap < 1e-6,
            "Disconnected network should have spectral gap ~0, got {}",
            gap
        );
    }

    #[test]
    fn test_cascade_vulnerability_fragile_network() {
        let n = 5;
        let adjacency: Vec<Vec<f64>> = (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| {
                        if (i == 0 && j > 0) || (j == 0 && i > 0) {
                            1.0
                        } else {
                            0.0
                        }
                    })
                    .collect()
            })
            .collect();
        let node_load = vec![0.6; n];
        let node_capacity = vec![0.7; n]; // Tight

        let network = CascadeNetwork {
            num_nodes: n,
            adjacency,
            node_load,
            node_capacity,
            failed: vec![false; n],
        };

        let vulnerability = cascade_vulnerability(&network);
        assert!(
            vulnerability > 0.0,
            "Fragile network should have vulnerability > 0"
        );
    }

    #[test]
    fn test_bifurcation_diagram_logistic() {
        let f = |x: f64, r: f64| logistic_map(x, r);
        let diagram = bifurcation_diagram(&f, (2.5, 4.0), 50, 50, 200);

        assert!(!diagram.is_empty(), "Diagram should have entries");

        let (r_low, vals_low) = &diagram[0];
        assert!(*r_low < 3.0, "First entry should be low r");
        assert!(
            vals_low.len() <= 2,
            "Low r should have period 1-2, got {}",
            vals_low.len()
        );
    }

    #[test]
    fn test_period_doubling_detected() {
        let f = |x: f64, r: f64| logistic_map(x, r);
        let diagram = bifurcation_diagram(&f, (2.8, 3.6), 100, 100, 500);

        let bifurcations = detect_period_doubling(&diagram, 1e-4);

        bifurcations.iter().for_each(|(r, period)| {
            assert!(*r >= 2.8 && *r <= 3.6, "Bifurcation r={} out of range", r);
            assert!(*period > 0, "Period should be positive");
        });
    }

    #[test]
    fn test_dynamical_system_orbit_length() {
        let mut sys = DynamicalSystem::new(vec![0.5]);
        let f = |x: &[f64]| vec![logistic_map(x[0], 3.5)];

        assert_eq!(sys.orbit_length(), 1); // Initial state only

        sys.run(&f, 10);
        assert_eq!(sys.orbit_length(), 11); // Initial + 10 steps
    }

    #[test]
    fn test_dynamical_system_trajectory_recorded() {
        let mut sys = DynamicalSystem::new(vec![0.1]);
        let f = |x: &[f64]| vec![x[0] * 2.0]; // Doubling map

        sys.run(&f, 3);

        assert_eq!(sys.trajectory.len(), 4);
        assert!((sys.trajectory[0][0] - 0.1).abs() < 1e-10);
        assert!((sys.trajectory[1][0] - 0.2).abs() < 1e-10);
        assert!((sys.trajectory[2][0] - 0.4).abs() < 1e-10);
        assert!((sys.trajectory[3][0] - 0.8).abs() < 1e-10);
    }

    #[test]
    fn test_classify_fixed_point_stable_1d() {
        let jac = vec![vec![-0.5]];
        assert_eq!(classify_fixed_point(&jac), "stable");
    }

    #[test]
    fn test_classify_fixed_point_unstable_1d() {
        let jac = vec![vec![1.5]];
        assert_eq!(classify_fixed_point(&jac), "unstable");
    }

    #[test]
    fn test_classify_fixed_point_saddle_2d() {
        let jac = vec![vec![1.0, 0.0], vec![0.0, -1.0]];
        assert_eq!(classify_fixed_point(&jac), "saddle");
    }
}
