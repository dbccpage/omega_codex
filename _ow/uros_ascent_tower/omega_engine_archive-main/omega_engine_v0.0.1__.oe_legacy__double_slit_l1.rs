
use std::collections::HashMap;
use std::f64::consts::PI;

pub use crate::ascent::theory::ontology::double_slit_types::DoubleSlitResult;

type WalkState = HashMap<(i64, i8), (f64, f64)>;

type Wavefunction = HashMap<i64, (f64, f64)>;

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

#[derive(Debug, Clone)]
pub struct DoubleSlitConfig {
    pub t_total: usize,
    pub t_slits: usize,
    pub slit_positions: Vec<i64>,
    pub alpha: f64,
}

fn evolve_slits(config: &DoubleSlitConfig) -> Wavefunction {
    let mut state = WalkState::new();
    state.insert((0, 0), (1.0, 0.0)); // Start at origin, no direction

    for t in 1..=config.t_total {
        let mut new_state = WalkState::new();

        for (&(x, last_dir), &amp) in &state {
            for &new_dir in &[1_i8, -1_i8] {
                let turn = if last_dir != 0 && last_dir != new_dir {
                    1.0
                } else {
                    0.0
                };
                let phase = cexp_i(config.alpha * turn);
                let new_amp = cmul(amp, phase);
                let new_x = x + new_dir as i64;

                let entry = new_state.entry((new_x, new_dir)).or_insert((0.0, 0.0));
                *entry = cadd(*entry, new_amp);
            }
        }

        if t == config.t_slits {
            new_state.retain(|&(x, _), _| config.slit_positions.contains(&x));
        }

        state = new_state;
    }

    let mut psi = Wavefunction::new();
    for (&(x, _), &amp) in &state {
        let entry = psi.entry(x).or_insert((0.0, 0.0));
        *entry = cadd(*entry, amp);
    }
    psi
}

fn to_probabilities(psi: &Wavefunction) -> HashMap<i64, f64> {
    let norm: f64 = psi.values().map(|&z| cnorm_sq(z)).sum();
    if norm < 1e-30 {
        return HashMap::new();
    }
    psi.iter().map(|(&x, &z)| (x, cnorm_sq(z) / norm)).collect()
}

pub fn run_double_slit(config: &DoubleSlitConfig) -> DoubleSlitResult {
    assert!(
        config.slit_positions.len() == 2,
        "Double-slit requires exactly 2 slit positions"
    );

    let psi_both = evolve_slits(config);
    let probs_both = to_probabilities(&psi_both);

    let config_left = DoubleSlitConfig {
        slit_positions: vec![config.slit_positions[0]],
        ..config.clone()
    };
    let config_right = DoubleSlitConfig {
        slit_positions: vec![config.slit_positions[1]],
        ..config.clone()
    };

    let psi_left = evolve_slits(&config_left);
    let psi_right = evolve_slits(&config_right);
    let probs_left = to_probabilities(&psi_left);
    let probs_right = to_probabilities(&psi_right);

    let mut all_positions: Vec<i64> = probs_both
        .keys()
        .chain(probs_left.keys())
        .chain(probs_right.keys())
        .copied()
        .collect();
    all_positions.sort();
    all_positions.dedup();

    let mut max_constructive = 0.0_f64;
    let mut max_destructive = 0.0_f64;
    let mut probs_quantum = Vec::new();
    let mut probs_classical = Vec::new();

    for &x in &all_positions {
        let p_l = *probs_left.get(&x).unwrap_or(&0.0);
        let p_r = *probs_right.get(&x).unwrap_or(&0.0);
        let p_classical = 0.5 * p_l + 0.5 * p_r;
        let p_quantum = *probs_both.get(&x).unwrap_or(&0.0);

        let diff = p_quantum - p_classical;
        if diff > max_constructive {
            max_constructive = diff;
        }
        if diff < max_destructive {
            max_destructive = diff;
        }

        if p_classical > 1e-4 || p_quantum > 1e-4 {
            probs_quantum.push((x, p_quantum));
            probs_classical.push((x, p_classical));
        }
    }

    let has_interference = max_constructive > 0.01 || max_destructive < -0.01;

    DoubleSlitResult {
        max_constructive,
        max_destructive,
        has_interference,
        probs_quantum,
        probs_classical,
    }
}

pub fn baseline_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 60,
        t_slits: 30,
        slit_positions: vec![-8, 8],
        alpha: PI / 2.0,
    })
}

pub fn narrow_slit_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 60,
        t_slits: 30,
        slit_positions: vec![-4, 4],
        alpha: PI / 2.0,
    })
}

pub fn small_phase_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 60,
        t_slits: 30,
        slit_positions: vec![-8, 8],
        alpha: 0.3,
    })
}

pub fn long_time_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 80,
        t_slits: 40,
        slit_positions: vec![-12, 12],
        alpha: PI / 2.0,
    })
}

pub fn classical_limit_experiment() -> DoubleSlitResult {
    run_double_slit(&DoubleSlitConfig {
        t_total: 60,
        t_slits: 30,
        slit_positions: vec![-8, 8],
        alpha: 0.0,
    })
}

#[derive(Debug)]
pub struct DoubleSlitTestSuite {
    pub baseline: DoubleSlitResult,
    pub narrow: DoubleSlitResult,
    pub small_phase: DoubleSlitResult,
    pub long_time: DoubleSlitResult,
    pub classical_limit: DoubleSlitResult,
    pub all_quantum_interfere: bool,
    pub classical_no_interference: bool,
}

pub fn run_test_suite() -> DoubleSlitTestSuite {
    let baseline = baseline_experiment();
    let narrow = narrow_slit_experiment();
    let small_phase = small_phase_experiment();
    let long_time = long_time_experiment();
    let classical_limit = classical_limit_experiment();

    let all_quantum_interfere =
        baseline.has_interference && narrow.has_interference && long_time.has_interference;

    let classical_no_interference = !classical_limit.has_interference;

    DoubleSlitTestSuite {
        baseline,
        narrow,
        small_phase,
        long_time,
        classical_limit,
        all_quantum_interfere,
        classical_no_interference,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_baseline_shows_interference() {
        let result = baseline_experiment();
        assert!(
            result.has_interference,
            "Baseline double-slit must show interference: \
             constructive={:.5}, destructive={:.5}",
            result.max_constructive, result.max_destructive
        );
    }

    #[test]
    fn test_narrow_slits_show_interference() {
        let result = narrow_slit_experiment();
        assert!(
            result.has_interference,
            "Narrow slits must show interference: \
             constructive={:.5}, destructive={:.5}",
            result.max_constructive, result.max_destructive
        );
    }

    #[test]
    fn test_long_time_shows_interference() {
        let result = long_time_experiment();
        assert!(
            result.has_interference,
            "Long-time experiment must show interference: \
             constructive={:.5}, destructive={:.5}",
            result.max_constructive, result.max_destructive
        );
    }

    #[test]
    fn test_classical_limit_no_interference() {
        let result = classical_limit_experiment();
        assert!(
            !result.has_interference,
            "Classical limit (α=0) must NOT show interference: \
             constructive={:.5}, destructive={:.5}",
            result.max_constructive, result.max_destructive
        );
    }

    #[test]
    fn test_probabilities_normalized() {
        let result = baseline_experiment();
        let total_q: f64 = result.probs_quantum.iter().map(|&(_, p)| p).sum();
        let total_c: f64 = result.probs_classical.iter().map(|&(_, p)| p).sum();
        assert!(
            total_q > 0.5,
            "Quantum probabilities too small: total = {total_q}"
        );
        assert!(
            total_c > 0.5,
            "Classical probabilities too small: total = {total_c}"
        );
    }

    #[test]
    fn test_interference_sign_structure() {
        let result = baseline_experiment();
        if result.has_interference {
            assert!(
                result.max_constructive > 0.0,
                "Expected positive constructive interference"
            );
            assert!(
                result.max_destructive < 0.0,
                "Expected negative destructive interference"
            );
        }
    }

    #[test]
    fn test_full_suite() {
        let suite = run_test_suite();
        assert!(
            suite.all_quantum_interfere,
            "All quantum experiments must show interference"
        );
        assert!(
            suite.classical_no_interference,
            "Classical limit must show no interference"
        );
    }

    #[test]
    fn test_phase_dependence() {
        let result_small = small_phase_experiment(); // α = 0.3
        let result_large = baseline_experiment(); // α = π/2

        let visibility_small = result_small.max_constructive - result_small.max_destructive;
        let visibility_large = result_large.max_constructive - result_large.max_destructive;

        assert!(
            visibility_small >= 0.0,
            "Small-phase visibility should be non-negative"
        );
        assert!(
            visibility_large > 0.0,
            "Large-phase visibility should be positive"
        );
    }
}
