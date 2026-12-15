
use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub struct LandauerBound {
    pub bits_erased: f64,
    pub temperature_k: f64,
    pub min_heat_joules: f64,
}

#[derive(Debug, Clone)]
pub struct DepolarizingChannelOutput {
    pub noise_parameter: f64,
    pub output_bloch_vector: [f64; 3],
    pub is_entanglement_breaking: bool,
}

#[derive(Debug, Clone)]
pub struct ChannelCapacity {
    pub classical_capacity: f64,
    pub quantum_capacity: f64,
}

#[derive(Debug, Clone)]
pub struct ScramblingDiagnostic {
    pub lyapunov_exponent: f64,
    pub scrambling_time: f64,
    pub mss_bound: f64,
    pub saturates_bound: bool,
}

#[derive(Debug, Clone)]
pub struct RyuTakayanagi {
    pub minimal_surface_area: f64,
    pub newton_constant: f64,
    pub boundary_entropy: f64,
}

#[derive(Debug, Clone)]
pub struct TeleportationFidelity {
    pub squeezing_parameter: f64,
    pub fidelity: f64,
    pub exceeds_classical: bool,
}

#[derive(Debug, Clone)]
pub struct Ergotropy {
    pub extractable_work: f64,
    pub is_passive: bool,
}

const K_B: f64 = 1.381e-23;
const HBAR: f64 = 1.055e-34;

pub fn landauer_bound(bits_erased: f64, temperature_k: f64) -> LandauerBound {
    LandauerBound {
        bits_erased,
        temperature_k,
        min_heat_joules: K_B * temperature_k * 2.0_f64.ln() * bits_erased,
    }
}

pub fn depolarizing_channel(bloch_in: &[f64; 3], p: f64) -> DepolarizingChannelOutput {
    let shrink = 1.0 - 4.0 * p / 3.0;
    DepolarizingChannelOutput {
        noise_parameter: p,
        output_bloch_vector: [
            bloch_in[0] * shrink,
            bloch_in[1] * shrink,
            bloch_in[2] * shrink,
        ],
        is_entanglement_breaking: p >= 0.75,
    }
}

pub fn cv_teleportation_fidelity(squeezing_r: f64) -> TeleportationFidelity {
    let fidelity = 1.0 / (1.0 + (-2.0 * squeezing_r).exp());
    TeleportationFidelity {
        squeezing_parameter: squeezing_r,
        fidelity,
        exceeds_classical: fidelity > 0.5,
    }
}

pub fn ergotropy(state_eigenvalues: &[f64], energy_levels: &[f64]) -> Ergotropy {
    let sorted_r = {
        let mut v = state_eigenvalues.to_vec();
        v.sort_by(|a, b| b.partial_cmp(a).unwrap_or(std::cmp::Ordering::Equal));
        v
    };
    let sorted_e = {
        let mut v = energy_levels.to_vec();
        v.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        v
    };

    let current_energy: f64 = state_eigenvalues
        .iter()
        .zip(energy_levels.iter())
        .map(|(r, e)| r * e)
        .sum();

    let passive_energy: f64 = sorted_r
        .iter()
        .zip(sorted_e.iter())
        .map(|(r, e)| r * e)
        .sum();

    let work = current_energy - passive_energy;
    Ergotropy {
        extractable_work: work.max(0.0),
        is_passive: work.abs() < 1e-12,
    }
}

pub fn ryu_takayanagi_entropy(minimal_area: f64, newton_constant: f64) -> RyuTakayanagi {
    RyuTakayanagi {
        minimal_surface_area: minimal_area,
        newton_constant,
        boundary_entropy: minimal_area / (4.0 * newton_constant),
    }
}

pub fn erasure_channel_capacity(erasure_prob: f64) -> ChannelCapacity {
    ChannelCapacity {
        classical_capacity: 1.0 - erasure_prob,
        quantum_capacity: (1.0 - 2.0 * erasure_prob).max(0.0),
    }
}

pub fn scrambling_diagnostic(
    lyapunov_exponent: f64,
    temperature_k: f64,
    system_dof: f64,
) -> ScramblingDiagnostic {
    let mss_bound = 2.0 * PI * K_B * temperature_k / HBAR;
    let scrambling_time = system_dof.ln() / lyapunov_exponent;
    ScramblingDiagnostic {
        lyapunov_exponent,
        scrambling_time,
        mss_bound,
        saturates_bound: (lyapunov_exponent - mss_bound).abs() / mss_bound < 0.01,
    }
}

pub fn topological_entanglement_entropy(quantum_dimensions: &[f64]) -> f64 {
    let d_total_sq: f64 = quantum_dimensions.iter().map(|d| d * d).sum();
    d_total_sq.sqrt().ln()
}
