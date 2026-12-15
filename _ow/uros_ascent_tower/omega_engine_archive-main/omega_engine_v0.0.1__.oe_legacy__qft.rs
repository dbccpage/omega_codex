
use std::collections::HashMap;
use std::f64::consts::PI;

pub fn path_integral_weight(action: f64, hbar: f64) -> f64 {
    (-action / hbar).exp()
}

pub fn scalar_propagator(p_squared: f64, mass: f64) -> f64 {
    1.0 / (p_squared + mass * mass)
}

pub fn beta_function_phi4(lambda: f64) -> f64 {
    3.0 * lambda * lambda / (16.0 * PI * PI)
}

pub fn rg_fixed_point_phi4() -> f64 {
    0.0
}

pub fn wilson_rg_step(lambda: f64, d_log_mu: f64) -> f64 {
    lambda + beta_function_phi4(lambda) * d_log_mu
}

pub fn normal_ordered_expect() -> f64 {
    0.0
}

type WalkerState = HashMap<(i64, i8), (f64, f64)>;

#[derive(Debug, Clone)]
pub struct DiscretePathIntegralResult {
    pub alpha: f64,
    pub t_total: usize,
    pub probabilities: Vec<(i64, f64)>,
    pub classical_probs: Vec<(i64, f64)>,
    pub max_interference: f64,
    pub has_interference: bool,
    pub amplitudes_real: bool,
}

fn cmul(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

fn cadd(a: (f64, f64), b: (f64, f64)) -> (f64, f64) {
    (a.0 + b.0, a.1 + b.1)
}

fn cnorm_sq(z: (f64, f64)) -> f64 {
    z.0 * z.0 + z.1 * z.1
}

fn cexp_i(theta: f64) -> (f64, f64) {
    (theta.cos(), theta.sin())
}

fn evolve_quantum_walk(t_total: usize, alpha: f64) -> HashMap<i64, (f64, f64)> {
    let mut state = WalkerState::new();
    state.insert((0, 0), (1.0, 0.0)); // Start at origin, no prior direction

    for _t in 1..=t_total {
        let mut new_state = WalkerState::new();

        for (&(x, last_dir), &amp) in &state {
            for &new_dir in &[1_i8, -1_i8] {
                let turn = if last_dir != 0 && last_dir != new_dir {
                    1.0
                } else {
                    0.0
                };
                let phase = cexp_i(alpha * turn);
                let new_amp = cmul(amp, phase);
                let new_x = x + new_dir as i64;

                let entry = new_state.entry((new_x, new_dir)).or_insert((0.0, 0.0));
                *entry = cadd(*entry, new_amp);
            }
        }

        state = new_state;
    }

    let mut psi: HashMap<i64, (f64, f64)> = HashMap::new();
    for (&(x, _), &amp) in &state {
        let entry = psi.entry(x).or_insert((0.0, 0.0));
        *entry = cadd(*entry, amp);
    }
    psi
}

fn classical_binomial(t_total: usize) -> Vec<(i64, f64)> {
    let two_pow_t = (1u64 << t_total.min(62)) as f64;

    let mut coeffs = vec![1.0_f64];
    for _ in 0..t_total {
        let mut new_coeffs = vec![0.0; coeffs.len() + 1];
        for (j, &c) in coeffs.iter().enumerate() {
            new_coeffs[j] += c;
            new_coeffs[j + 1] += c;
        }
        coeffs = new_coeffs;
    }

    coeffs
        .iter()
        .enumerate()
        .map(|(k, &c)| {
            let x = k as i64 - t_total as i64; // position = k - T
            (x, c / two_pow_t)
        })
        .filter(|&(_, p)| p > 1e-15)
        .collect()
}

pub fn run_discrete_path_integral(t_total: usize, alpha: f64) -> DiscretePathIntegralResult {
    let psi = evolve_quantum_walk(t_total, alpha);

    let norm: f64 = psi.values().map(|&z| cnorm_sq(z)).sum();
    let mut probs: Vec<(i64, f64)> = if norm > 1e-30 {
        psi.iter().map(|(&x, &z)| (x, cnorm_sq(z) / norm)).collect()
    } else {
        Vec::new()
    };
    probs.sort_by_key(|&(x, _)| x);

    let max_imag: f64 = psi
        .values()
        .map(|&(_, im)| im.abs())
        .fold(0.0_f64, f64::max);
    let amplitudes_real = max_imag < 1e-10;

    let classical_probs = classical_binomial(t_total);

    let classical_map: HashMap<i64, f64> = classical_probs.iter().copied().collect();
    let quantum_map: HashMap<i64, f64> = probs.iter().copied().collect();

    let mut all_positions: Vec<i64> = quantum_map
        .keys()
        .chain(classical_map.keys())
        .copied()
        .collect();
    all_positions.sort();
    all_positions.dedup();

    let max_interference = all_positions
        .iter()
        .map(|&x| {
            let pq = quantum_map.get(&x).unwrap_or(&0.0);
            let pc = classical_map.get(&x).unwrap_or(&0.0);
            (pq - pc).abs()
        })
        .fold(0.0_f64, f64::max);

    let has_interference = max_interference > 0.01;

    DiscretePathIntegralResult {
        alpha,
        t_total,
        probabilities: probs,
        classical_probs,
        max_interference,
        has_interference,
        amplitudes_real,
    }
}

pub fn phase_sweep(t_total: usize, n_alpha: usize) -> Vec<(f64, f64)> {
    (0..=n_alpha)
        .map(|i| {
            let alpha = 2.0 * PI * i as f64 / n_alpha as f64;
            let result = run_discrete_path_integral(t_total, alpha);
            (alpha, result.max_interference)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_propagator_massive() {
        assert!((scalar_propagator(0.0, 2.0) - 0.25).abs() < 1e-10);
    }

    #[test]
    fn test_rg_fixed_point() {
        assert!(rg_fixed_point_phi4().abs() < 1e-10);
    }

    #[test]
    fn test_zero_phase_is_classical() {
        let result = run_discrete_path_integral(10, 0.0);

        assert!(
            result.amplitudes_real,
            "α=0 should produce purely real amplitudes"
        );
        assert!(
            !result.has_interference,
            "α=0 should show no interference: max_dev={:.4}",
            result.max_interference
        );
    }

    #[test]
    fn test_nonzero_phase_gives_interference() {
        let result = run_discrete_path_integral(12, PI / 2.0);

        assert!(
            result.has_interference,
            "α=π/2 should produce interference: max_dev={:.4}",
            result.max_interference
        );
    }

    #[test]
    fn test_2pi_periodicity() {
        let result = run_discrete_path_integral(10, 2.0 * PI);

        assert!(
            result.amplitudes_real,
            "α=2π should produce real amplitudes (periodicity)"
        );
        assert!(
            !result.has_interference,
            "α=2π should show no interference (periodicity): max_dev={:.4}",
            result.max_interference
        );
    }

    #[test]
    fn test_probabilities_normalized() {
        let result = run_discrete_path_integral(12, PI / 3.0);
        let total: f64 = result.probabilities.iter().map(|&(_, p)| p).sum();

        assert!(
            (total - 1.0).abs() < 1e-6,
            "Probabilities must sum to 1: got {:.6}",
            total
        );
    }

    #[test]
    fn test_classical_binomial_normalized() {
        let probs = classical_binomial(10);
        let total: f64 = probs.iter().map(|&(_, p)| p).sum();

        assert!(
            (total - 1.0).abs() < 1e-10,
            "Classical binomial must sum to 1: got {:.10}",
            total
        );
    }

    #[test]
    fn test_classical_binomial_symmetric() {
        let probs = classical_binomial(10);
        let map: HashMap<i64, f64> = probs.into_iter().collect();

        for (&x, &p) in &map {
            if let Some(&p_neg) = map.get(&(-x)) {
                assert!(
                    (p - p_neg).abs() < 1e-12,
                    "Classical walk should be symmetric: P({})={:.6} ≠ P({})={:.6}",
                    x,
                    p,
                    -x,
                    p_neg
                );
            }
        }
    }

    #[test]
    fn test_phase_sweep_structure() {
        let sweep = phase_sweep(8, 20);

        assert!(
            sweep[0].1 < 0.01,
            "α=0 should have no interference: got {:.4}",
            sweep[0].1
        );

        assert!(
            sweep.last().unwrap().1 < 0.01,
            "α=2π should have no interference: got {:.4}",
            sweep.last().unwrap().1
        );

        let max_mid = sweep[1..sweep.len() - 1]
            .iter()
            .map(|&(_, v)| v)
            .fold(0.0_f64, f64::max);
        assert!(
            max_mid > 0.01,
            "Some intermediate α should show interference: max={:.4}",
            max_mid
        );
    }

    #[test]
    fn test_walker_position_parity() {
        let t = 8;
        let result = run_discrete_path_integral(t, PI / 4.0);
        let t_parity = t as i64 % 2;

        for &(x, p) in &result.probabilities {
            if p > 1e-10 {
                assert_eq!(
                    x.rem_euclid(2),
                    t_parity,
                    "Position {} has wrong parity for T={}",
                    x,
                    t
                );
            }
        }
    }
}
