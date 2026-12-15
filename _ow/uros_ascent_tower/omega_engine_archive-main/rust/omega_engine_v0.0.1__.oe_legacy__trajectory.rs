
use super::complex::C64;
use super::density_matrix::DensityMatrix;
use super::metrics::{quantum_fidelity, trace_distance};

pub struct ReasoningTrajectory {
    pub states: Vec<DensityMatrix>,
    pub collapse_threshold: f64,
}

pub struct TrajectoryAnalysis {
    pub n_states: usize,

    pub step_trace_distances: Vec<f64>,
    pub step_bures_distances: Vec<f64>,
    pub step_fidelities: Vec<f64>,

    pub step_qfi_speeds: Vec<f64>,
    pub qfi_path_length: f64,

    pub purities: Vec<f64>,
    pub entropies: Vec<f64>,
    pub purity_drift: Vec<f64>,
    pub entropy_drift: Vec<f64>,

    pub commutator_magnitudes: Vec<f64>,

    pub total_trace_drift: f64,
    pub total_bures_drift: f64,
    pub path_length_trace: f64,
    pub path_length_bures: f64,

    pub geodesic_curvature: f64,
    pub curvature_ratio: f64,

    pub has_collapse: bool,
    pub max_step_index: usize,
    pub max_step_distance: f64,
}

impl ReasoningTrajectory {
    pub fn new(states: Vec<DensityMatrix>) -> Self {
        ReasoningTrajectory {
            states,
            collapse_threshold: 0.5,
        }
    }

    pub fn with_threshold(states: Vec<DensityMatrix>, threshold: f64) -> Self {
        ReasoningTrajectory {
            states,
            collapse_threshold: threshold,
        }
    }

    pub fn push(&mut self, state: DensityMatrix) {
        self.states.push(state);
    }

    pub fn len(&self) -> usize {
        self.states.len()
    }

    pub fn is_empty(&self) -> bool {
        self.states.is_empty()
    }

    pub fn analyze(&self) -> TrajectoryAnalysis {
        let n = self.states.len();

        if n < 2 {
            let purities: Vec<f64> = self.states.iter().map(|s| s.purity()).collect();
            let entropies: Vec<f64> = self
                .states
                .iter()
                .map(|s| s.von_neumann_entropy())
                .collect();
            return TrajectoryAnalysis {
                n_states: n,
                step_trace_distances: vec![],
                step_bures_distances: vec![],
                step_fidelities: vec![],
                step_qfi_speeds: vec![],
                qfi_path_length: 0.0,
                purities,
                entropies,
                purity_drift: vec![],
                entropy_drift: vec![],
                commutator_magnitudes: vec![],
                total_trace_drift: 0.0,
                total_bures_drift: 0.0,
                path_length_trace: 0.0,
                path_length_bures: 0.0,
                geodesic_curvature: 1.0,
                curvature_ratio: 1.0,
                has_collapse: false,
                max_step_index: 0,
                max_step_distance: 0.0,
            };
        }

        let purities: Vec<f64> = self.states.iter().map(|s| s.purity()).collect();
        let entropies: Vec<f64> = self
            .states
            .iter()
            .map(|s| s.von_neumann_entropy())
            .collect();

        let mut step_trace = Vec::with_capacity(n - 1);
        let mut step_bures = Vec::with_capacity(n - 1);
        let mut step_fids = Vec::with_capacity(n - 1);
        let mut step_qfi = Vec::with_capacity(n - 1);
        let mut purity_drift = Vec::with_capacity(n - 1);
        let mut entropy_drift = Vec::with_capacity(n - 1);
        let mut commutators = Vec::with_capacity(n - 1);

        {
            let mut __iter = (0..n - 1).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let a = &self.states[i];
                        let b = &self.states[i + 1];

                        step_trace.push(trace_distance(a, b));

                        let f = quantum_fidelity(a, b);
                        step_fids.push(f);

                        let bures = (2.0 * (1.0 - f.sqrt())).max(0.0).sqrt();
                        step_bures.push(bures);

                        step_qfi.push(2.0 * bures);

                        purity_drift.push(purities[i + 1] - purities[i]);
                        entropy_drift.push(entropies[i + 1] - entropies[i]);

                        commutators.push(commutator_frobenius(a, b));
                    }
                    None => break,
                }
            }
        }

        let total_trace = trace_distance(&self.states[0], &self.states[n - 1]);
        let f_total = quantum_fidelity(&self.states[0], &self.states[n - 1]);
        let total_bures = (2.0 * (1.0 - f_total.sqrt())).max(0.0).sqrt();

        let path_trace: f64 = step_trace.iter().sum();
        let path_bures: f64 = step_bures.iter().sum();
        let qfi_path: f64 = step_qfi.iter().sum();

        let geodesic_curvature = if total_bures > 1e-10 {
            path_bures / total_bures
        } else {
            1.0
        };

        let curvature_ratio = if total_trace > 1e-10 {
            path_trace / total_trace
        } else {
            1.0
        };

        let has_collapse = step_trace.iter().any(|&d| d > self.collapse_threshold);

        let (max_idx, &max_dist) = step_trace
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap())
            .unwrap_or((0, &0.0));

        TrajectoryAnalysis {
            n_states: n,
            step_trace_distances: step_trace,
            step_bures_distances: step_bures,
            step_fidelities: step_fids,
            step_qfi_speeds: step_qfi,
            qfi_path_length: qfi_path,
            purities,
            entropies,
            purity_drift,
            entropy_drift,
            commutator_magnitudes: commutators,
            total_trace_drift: total_trace,
            total_bures_drift: total_bures,
            path_length_trace: path_trace,
            path_length_bures: path_bures,
            geodesic_curvature,
            curvature_ratio,
            has_collapse,
            max_step_index: max_idx,
            max_step_distance: max_dist,
        }
    }
}

fn commutator_frobenius(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    let n = a.dim;
    assert_eq!(n, b.dim);

    let mut norm_sq = 0.0f64;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let mut rs = C64::ZERO;
                                    let mut sr = C64::ZERO;
                                    {
                                        let mut __iter = (0..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(k) => {
                                                    rs += a.data[i * n + k] * b.data[k * n + j];
                                                    sr += b.data[i * n + k] * a.data[k * n + j];
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                    let comm = rs - sr;
                                    norm_sq += comm.norm_sq();
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    norm_sq.sqrt()
}

pub fn quantum_fisher_information(rho: &DensityMatrix, observable: &DensityMatrix) -> f64 {
    assert_eq!(rho.dim, observable.dim);
    let n = rho.dim;

    if n == 0 {
        return 0.0;
    }

    let (eigs, vecs) = rho.eigendecomposition();

    let mut qfi = 0.0f64;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let lambda_i = eigs[i].max(0.0);

                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let lambda_j = eigs[j].max(0.0);
                                    let denom = lambda_i + lambda_j;

                                    if denom < 1e-15 {
                                        continue;
                                    }

                                    let mut a_ij = C64::ZERO;
                                    {
                                        let mut __iter = (0..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(k) => {
                                                    let mut __iter = (0..n).into_iter();
                                                    loop {
                                                        match __iter.next() {
                                                            Some(l) => {
                                                                a_ij += vecs[k * n + i].conj()
                                                                    * observable.data[k * n + l]
                                                                    * vecs[l * n + j];
                                                            }
                                                            None => break,
                                                        }
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }

                                    let numerator = (lambda_i - lambda_j) * (lambda_i - lambda_j);
                                    qfi += 2.0 * numerator / denom * a_ij.norm_sq();
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    qfi
}

pub fn qfi_statistical_speed(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    let f = quantum_fidelity(a, b);
    2.0 * f.sqrt().clamp(0.0, 1.0).acos()
}

pub fn bures_angle(a: &DensityMatrix, b: &DensityMatrix) -> f64 {
    let f = quantum_fidelity(a, b);
    f.sqrt().clamp(0.0, 1.0).acos()
}
