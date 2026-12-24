
use std::f64::consts::PI;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CyclinType {
    D,
    E,
    A,
    B,
}

impl CyclinType {
    pub fn primary_phase(&self) -> super::CellCyclePhase {
        match self {
            Self::D => super::CellCyclePhase::G1,
            Self::E => super::CellCyclePhase::G1, // G1/S boundary
            Self::A => super::CellCyclePhase::S,
            Self::B => super::CellCyclePhase::M,
        }
    }

    pub fn half_life_hours(&self) -> f64 {
        match self {
            Self::D => 0.5,  // Very short-lived, requires constant growth factor
            Self::E => 0.5,  // Short-lived, rapid turnover at G1/S
            Self::A => 2.0,  // Moderate stability
            Self::B => 0.25, // Rapidly destroyed at anaphase
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CDKType {
    CDK4_6,
    CDK2,
    CDK1,
}

#[derive(Debug, Clone, PartialEq)]
pub struct CyclinCDKComplex {
    pub cyclin: CyclinType,
    pub cdk: CDKType,
    pub cyclin_level: f64,
    pub activity: f64,
    pub inhibitor_level: f64,
}

impl CyclinCDKComplex {
    pub fn canonical(cyclin: CyclinType) -> Self {
        let cdk = match cyclin {
            CyclinType::D => CDKType::CDK4_6,
            CyclinType::E => CDKType::CDK2,
            CyclinType::A => CDKType::CDK2,
            CyclinType::B => CDKType::CDK1,
        };

        Self {
            cyclin,
            cdk,
            cyclin_level: 0.0,
            activity: 0.0,
            inhibitor_level: 0.0,
        }
    }

    pub fn compute_activity(&self, k_inhibitor: f64) -> f64 {
        let inhibition_factor = 1.0 + self.inhibitor_level / k_inhibitor.max(1e-10);
        self.cyclin_level / inhibition_factor
    }

    pub fn with_cyclin_level(self, level: f64, k_inhibitor: f64) -> Self {
        let activity = level / (1.0 + self.inhibitor_level / k_inhibitor.max(1e-10));
        Self {
            cyclin_level: level,
            activity,
            ..self
        }
    }

    pub fn with_inhibitor(self, inhibitor: f64, k_inhibitor: f64) -> Self {
        let activity = self.cyclin_level / (1.0 + inhibitor / k_inhibitor.max(1e-10));
        Self {
            inhibitor_level: inhibitor,
            activity,
            ..self
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DegradationMachinery {
    APC_Cdh1,
    APC_Cdc20,
    SCF_Skp2,
}

impl DegradationMachinery {
    pub fn targets(&self) -> Vec<CyclinType> {
        match self {
            Self::APC_Cdh1 => vec![CyclinType::A, CyclinType::B],
            Self::APC_Cdc20 => vec![CyclinType::B],
            Self::SCF_Skp2 => vec![CyclinType::E],
        }
    }

    pub fn active_phases(&self) -> Vec<super::CellCyclePhase> {
        match self {
            Self::APC_Cdh1 => vec![super::CellCyclePhase::G1],
            Self::APC_Cdc20 => vec![super::CellCyclePhase::M],
            Self::SCF_Skp2 => vec![super::CellCyclePhase::S],
        }
    }
}

#[derive(Debug, Clone)]
pub struct OscillatorState {
    pub cyc_d: f64,
    pub cyc_e: f64,
    pub cyc_a: f64,
    pub cyc_b: f64,
    pub cdk4_6_activity: f64,
    pub cdk2_activity: f64,
    pub cdk1_activity: f64,
    pub apc_activity: f64,
    pub wee1_activity: f64,
    pub cdc25_activity: f64,
    pub time: f64,
}

impl OscillatorState {
    pub fn initial_g1() -> Self {
        Self {
            cyc_d: 0.1,
            cyc_e: 0.0,
            cyc_a: 0.0,
            cyc_b: 0.0,
            cdk4_6_activity: 0.05,
            cdk2_activity: 0.0,
            cdk1_activity: 0.0,
            apc_activity: 1.0,
            wee1_activity: 1.0,
            cdc25_activity: 0.0,
            time: 0.0,
        }
    }

    pub fn total_cdk_activity(&self) -> f64 {
        self.cdk4_6_activity + self.cdk2_activity + self.cdk1_activity
    }

    pub fn dominant_cyclin(&self) -> CyclinType {
        let cyclins = [
            (self.cyc_d, CyclinType::D),
            (self.cyc_e, CyclinType::E),
            (self.cyc_a, CyclinType::A),
            (self.cyc_b, CyclinType::B),
        ];

        cyclins
            .iter()
            .fold(
                (0.0_f64, CyclinType::D),
                |(max_level, max_type), (level, cyc_type)| match *level > max_level {
                    true => (*level, *cyc_type),
                    false => (max_level, max_type),
                },
            )
            .1
    }

    pub fn inferred_phase(&self) -> super::CellCyclePhase {
        match self.dominant_cyclin() {
            CyclinType::D => super::CellCyclePhase::G1,
            CyclinType::E => super::CellCyclePhase::G1, // G1/S
            CyclinType::A => super::CellCyclePhase::S,
            CyclinType::B => super::CellCyclePhase::M,
        }
    }
}

#[derive(Debug, Clone)]
pub struct OscillatorParams {
    pub k_syn_d: f64,
    pub k_syn_e: f64,
    pub k_syn_a: f64,
    pub k_syn_b: f64,
    pub k_deg_basal: f64,
    pub k_deg_apc: f64,
    pub k_inhibitor: f64,
    pub wee1_strength: f64,
    pub cdc25_strength: f64,
    pub dt: f64,
}

impl Default for OscillatorParams {
    fn default() -> Self {
        Self {
            k_syn_d: 0.1,
            k_syn_e: 0.15,
            k_syn_a: 0.2,
            k_syn_b: 0.25,
            k_deg_basal: 0.05,
            k_deg_apc: 0.5,
            k_inhibitor: 0.1,
            wee1_strength: 1.0,
            cdc25_strength: 1.0,
            dt: 0.1,
        }
    }
}

pub fn hill_activation(x: f64, k: f64, n: f64) -> f64 {
    let x_n = x.powf(n);
    let k_n = k.powf(n);
    x_n / (k_n + x_n)
}

pub fn hill_inhibition(x: f64, k: f64, n: f64) -> f64 {
    1.0 - hill_activation(x, k, n)
}

pub fn oscillator_step(
    state: &OscillatorState,
    params: &OscillatorParams,
    growth_factor: f64,
) -> OscillatorState {
    let dt = params.dt;

    let e2f_activity = hill_activation(state.cdk4_6_activity, 0.3, 2.0);

    let syn_d = params.k_syn_d * growth_factor;
    let syn_e = params.k_syn_e * e2f_activity;
    let syn_a = params.k_syn_a * e2f_activity;
    let syn_b = params.k_syn_b * hill_activation(state.time / 10.0, 0.5, 4.0); // G2 accumulation

    let apc_deg = params.k_deg_apc * state.apc_activity;

    let cyc_d = (state.cyc_d + (syn_d - params.k_deg_basal * state.cyc_d) * dt).max(0.0);
    let cyc_e =
        (state.cyc_e + (syn_e - (params.k_deg_basal + apc_deg) * state.cyc_e) * dt).max(0.0);
    let cyc_a =
        (state.cyc_a + (syn_a - (params.k_deg_basal + apc_deg) * state.cyc_a) * dt).max(0.0);
    let cyc_b =
        (state.cyc_b + (syn_b - (params.k_deg_basal + apc_deg) * state.cyc_b) * dt).max(0.0);

    let cdk4_6_activity = cyc_d / (1.0 + state.cyc_e / params.k_inhibitor.max(1e-10)); // Cross-inhibition
    let cdk2_activity = (cyc_e + cyc_a) / (1.0 + 0.1); // Simplified

    let wee1_new = hill_inhibition(state.cdk1_activity, 0.5, 4.0);
    let cdc25_new = hill_activation(state.cdk1_activity, 0.3, 4.0);

    let cdk1_raw = cyc_b;
    let cdk1_activity = cdk1_raw
        * (1.0 - wee1_new * params.wee1_strength)
        * (0.2 + cdc25_new * params.cdc25_strength);

    let apc_new = hill_activation(cdk1_activity, 0.7, 4.0);

    OscillatorState {
        cyc_d,
        cyc_e,
        cyc_a,
        cyc_b,
        cdk4_6_activity,
        cdk2_activity,
        cdk1_activity: cdk1_activity.max(0.0).min(1.0),
        apc_activity: apc_new,
        wee1_activity: wee1_new,
        cdc25_activity: cdc25_new,
        time: state.time + dt,
    }
}

pub fn run_oscillator(
    initial: &OscillatorState,
    params: &OscillatorParams,
    steps: usize,
    growth_factor: f64,
) -> Vec<OscillatorState> {
    (0..steps)
        .scan(initial.clone(), |state, _| {
            let next = oscillator_step(state, params, growth_factor);
            *state = next.clone();
            Some(next)
        })
        .collect()
}

#[derive(Debug, Clone)]
pub struct PhasePortrait {
    pub amplitude_cyc_b: f64,
    pub period: f64,
    pub is_oscillating: bool,
    pub is_damped: bool,
    pub peak_cdk1: f64,
}

pub fn analyze_phase_portrait(trajectory: &[OscillatorState]) -> PhasePortrait {
    let cyc_b_values: Vec<f64> = trajectory.iter().map(|s| s.cyc_b).collect();

    let peaks: Vec<(usize, f64)> = cyc_b_values
        .windows(3)
        .enumerate()
        .filter_map(|(i, w)| match w[1] > w[0] && w[1] > w[2] {
            true => Some((i + 1, w[1])),
            false => None,
        })
        .collect();

    let troughs: Vec<(usize, f64)> = cyc_b_values
        .windows(3)
        .enumerate()
        .filter_map(|(i, w)| match w[1] < w[0] && w[1] < w[2] {
            true => Some((i + 1, w[1])),
            false => None,
        })
        .collect();

    let amplitude = match (peaks.first(), troughs.first()) {
        (Some((_, peak)), Some((_, trough))) => (peak - trough).abs(),
        _ => 0.0,
    };

    let periods: Vec<f64> = peaks
        .windows(2)
        .filter_map(|w| {
            let dt = (w[1].0 - w[0].0) as f64;
            match dt > 0.0 {
                true => Some(dt),
                false => None,
            }
        })
        .collect();

    let avg_period = match periods.is_empty() {
        true => 0.0,
        false => periods.iter().sum::<f64>() / periods.len() as f64,
    };

    let is_damped = match (peaks.first(), peaks.last()) {
        (Some((_, first)), Some((_, last))) => last / first.max(1e-10) < 0.8,
        _ => true,
    };

    let peak_cdk1 = trajectory
        .iter()
        .map(|s| s.cdk1_activity)
        .fold(0.0_f64, f64::max);

    PhasePortrait {
        amplitude_cyc_b: amplitude,
        period: avg_period,
        is_oscillating: amplitude > 0.1 && peaks.len() >= 2,
        is_damped,
        peak_cdk1,
    }
}

#[derive(Debug, Clone)]
pub struct OscillatorVerdict {
    pub final_state: OscillatorState,
    pub portrait: PhasePortrait,
    pub inferred_phase: super::CellCyclePhase,
    pub is_cycling: bool,
    pub cycle_time_hours: f64,
    pub warnings: Vec<String>,
}

pub fn analyze_oscillator(growth_factor: f64, simulation_steps: usize) -> OscillatorVerdict {
    let initial = OscillatorState::initial_g1();
    let params = OscillatorParams::default();

    let trajectory = run_oscillator(&initial, &params, simulation_steps, growth_factor);
    let portrait = analyze_phase_portrait(&trajectory);

    let final_state = trajectory.last().cloned().unwrap_or(initial);
    let inferred_phase = final_state.inferred_phase();

    let mut warnings = Vec::new();

    match growth_factor < 0.3 && !portrait.is_oscillating {
        true => warnings.push("low_growth_factor_quiescence".into()),
        false => {}
    }

    match portrait.is_damped {
        true => warnings.push("damped_oscillation".into()),
        false => {}
    }

    let cycle_time_hours = portrait.period * params.dt;

    OscillatorVerdict {
        final_state,
        portrait: portrait.clone(),
        inferred_phase,
        is_cycling: portrait.is_oscillating && !portrait.is_damped,
        cycle_time_hours,
        warnings,
    }
}

pub fn estimate_period(k_synthesis: f64, k_degradation: f64) -> f64 {
    let product = (k_synthesis * k_degradation).max(1e-10);
    2.0 * PI / product.sqrt()
}

pub fn estimate_cyclin_b_period(params: &OscillatorParams) -> f64 {
    estimate_period(params.k_syn_b, params.k_deg_apc)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hill_activation_midpoint() {
        let h = hill_activation(1.0, 1.0, 2.0);
        assert!((h - 0.5).abs() < 1e-10, "Hill(K, K, n) = 0.5");
    }

    #[test]
    fn test_hill_activation_saturation() {
        let h = hill_activation(10.0, 1.0, 2.0);
        assert!(h > 0.99, "Hill saturates near 1 for x >> K");
    }

    #[test]
    fn test_hill_inhibition_complement() {
        let k = 0.5;
        let n = 3.0;
        let x = 0.7;
        let act = hill_activation(x, k, n);
        let inh = hill_inhibition(x, k, n);
        assert!(
            (act + inh - 1.0).abs() < 1e-10,
            "Activation + Inhibition = 1"
        );
    }

    #[test]
    fn test_canonical_pairing() {
        let complex = CyclinCDKComplex::canonical(CyclinType::B);
        assert_eq!(complex.cdk, CDKType::CDK1, "Cyclin B pairs with CDK1");
    }

    #[test]
    fn test_inhibitor_reduces_activity() {
        let complex = CyclinCDKComplex::canonical(CyclinType::E)
            .with_cyclin_level(1.0, 0.1)
            .with_inhibitor(0.5, 0.1);

        assert!(complex.activity < 1.0, "Inhibitor reduces CDK activity");
    }

    #[test]
    fn test_initial_g1_state() {
        let state = OscillatorState::initial_g1();
        assert!(state.apc_activity > 0.9, "High APC in G1");
        assert!(state.cyc_b < 0.01, "Low Cyclin B in G1");
        assert_eq!(state.inferred_phase(), super::super::CellCyclePhase::G1);
    }

    #[test]
    fn test_dominant_cyclin() {
        let state = OscillatorState {
            cyc_d: 0.1,
            cyc_e: 0.2,
            cyc_a: 0.8,
            cyc_b: 0.3,
            ..OscillatorState::initial_g1()
        };
        assert_eq!(
            state.dominant_cyclin(),
            CyclinType::A,
            "Highest cyclin is dominant"
        );
    }

    #[test]
    fn test_oscillator_step_advances_time() {
        let state = OscillatorState::initial_g1();
        let params = OscillatorParams::default();
        let next = oscillator_step(&state, &params, 1.0);
        assert!(next.time > state.time, "Time advances");
    }

    #[test]
    fn test_growth_factor_drives_cyclin_d() {
        let state = OscillatorState::initial_g1();
        let params = OscillatorParams::default();

        let high_gf = run_oscillator(&state, &params, 50, 1.0);
        let low_gf = run_oscillator(&state, &params, 50, 0.1);

        let high_final_d = high_gf.last().map(|s| s.cyc_d).unwrap_or(0.0);
        let low_final_d = low_gf.last().map(|s| s.cyc_d).unwrap_or(0.0);

        assert!(high_final_d > low_final_d, "High GF drives higher Cyclin D");
    }

    #[test]
    fn test_oscillation_detection() {
        let state = OscillatorState::initial_g1();
        let params = OscillatorParams::default();
        let trajectory = run_oscillator(&state, &params, 500, 1.0);
        let portrait = analyze_phase_portrait(&trajectory);

        assert!(portrait.amplitude_cyc_b > 0.0, "Non-zero amplitude");
    }

    #[test]
    fn test_period_estimation() {
        let period = estimate_period(0.1, 0.1);
        let expected = 2.0 * PI / 0.1;
        assert!((period - expected).abs() < 1e-6, "Period ~ 2*pi/sqrt(k*k)");
    }

    #[test]
    fn test_oscillator_verdict() {
        let verdict = analyze_oscillator(1.0, 200);
        assert!(verdict.final_state.time > 0.0, "Simulation ran");
    }

    #[test]
    fn test_quiescence_at_low_growth_factor() {
        let verdict = analyze_oscillator(0.1, 200);
        assert!(
            verdict
                .warnings
                .contains(&"low_growth_factor_quiescence".to_string())
                || !verdict.is_cycling,
            "Low GF leads to quiescence or warning"
        );
    }
}
