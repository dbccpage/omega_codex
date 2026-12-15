
use std::f64::consts::PI;

#[derive(Debug, Clone, PartialEq)]
pub enum QuarkFlavor {
    Up,
    Down,
    Strange,
    Charm,
    Bottom,
    Top,
}

#[derive(Debug, Clone)]
pub struct Hadron {
    pub name: &'static str,
    pub quarks: Vec<QuarkFlavor>,
    pub electric_charge: f64,
    pub baryon_number: f64,
}

#[derive(Debug, Clone)]
pub struct NeutrinoOscillation {
    pub mixing_angle: f64,
    pub delta_m_squared: f64,
    pub energy_ev: f64,
    pub oscillation_length_m: f64,
}

#[derive(Debug, Clone)]
pub struct LensingResult {
    pub deflection_angle_rad: f64,
    pub deflection_angle_arcsec: f64,
}

#[derive(Debug, Clone)]
pub struct HawkingRadiation {
    pub mass_kg: f64,
    pub temperature_k: f64,
    pub entropy_bits: f64,
    pub evaporation_time_s: f64,
}

#[derive(Debug, Clone)]
pub struct PlanckScale {
    pub mass_kg: f64,
    pub length_m: f64,
    pub time_s: f64,
    pub energy_gev: f64,
}

#[derive(Debug, Clone)]
pub struct RunningCoupling {
    pub alpha_at_q: f64,
    pub q_gev: f64,
    pub n_flavors: usize,
    pub is_asymptotically_free: bool,
}

#[derive(Debug, Clone)]
pub struct WeinbergAngle {
    pub sin2_theta_w: f64,
    pub m_w_gev: f64,
    pub m_z_gev: f64,
    pub ratio_mw_mz: f64,
}

const G: f64 = 6.674e-11;
const C: f64 = 2.998e8;
const HBAR: f64 = 1.055e-34;
const K_B: f64 = 1.381e-23;

pub fn quark_charge(flavor: &QuarkFlavor) -> f64 {
    match flavor {
        QuarkFlavor::Up | QuarkFlavor::Charm | QuarkFlavor::Top => 2.0 / 3.0,
        QuarkFlavor::Down | QuarkFlavor::Strange | QuarkFlavor::Bottom => -1.0 / 3.0,
    }
}

pub fn construct_hadron(name: &'static str, quarks: Vec<QuarkFlavor>) -> Hadron {
    let electric_charge: f64 = quarks.iter().map(quark_charge).sum();
    let baryon_number = quarks.len() as f64 / 3.0;
    Hadron {
        name,
        quarks,
        electric_charge,
        baryon_number,
    }
}

pub fn proton() -> Hadron {
    construct_hadron(
        "proton",
        vec![QuarkFlavor::Up, QuarkFlavor::Up, QuarkFlavor::Down],
    )
}

pub fn neutron() -> Hadron {
    construct_hadron(
        "neutron",
        vec![QuarkFlavor::Up, QuarkFlavor::Down, QuarkFlavor::Down],
    )
}

pub fn neutrino_oscillation(
    mixing_angle_deg: f64,
    delta_m_sq_ev2: f64,
    energy_mev: f64,
) -> NeutrinoOscillation {
    let theta = mixing_angle_deg * PI / 180.0;
    let energy_ev = energy_mev * 1.0e6;
    let oscillation_length_m = 2.48 * energy_mev / delta_m_sq_ev2;
    NeutrinoOscillation {
        mixing_angle: theta,
        delta_m_squared: delta_m_sq_ev2,
        energy_ev,
        oscillation_length_m,
    }
}

pub fn oscillation_probability(osc: &NeutrinoOscillation, baseline_m: f64) -> f64 {
    let sin2_2theta = (2.0 * osc.mixing_angle).sin().powi(2);
    let phase = 1.27 * osc.delta_m_squared * baseline_m / (osc.energy_ev / 1.0e6);
    sin2_2theta * phase.sin().powi(2)
}

pub fn qcd_running_coupling(
    alpha_s_q0: f64,
    q0_gev: f64,
    q_gev: f64,
    n_flavors: usize,
) -> RunningCoupling {
    let b0 = 11.0 - 2.0 * n_flavors as f64 / 3.0;
    let alpha_inv = 1.0 / alpha_s_q0 + b0 / (2.0 * PI) * (q_gev / q0_gev).ln();
    RunningCoupling {
        alpha_at_q: 1.0 / alpha_inv,
        q_gev,
        n_flavors,
        is_asymptotically_free: b0 > 0.0,
    }
}

pub fn weinberg_angle(v_gev: f64, g: f64, g_prime: f64) -> WeinbergAngle {
    let m_w = g * v_gev / 2.0;
    let m_z = (g * g + g_prime * g_prime).sqrt() * v_gev / 2.0;
    let sin2_theta_w = g_prime * g_prime / (g * g + g_prime * g_prime);
    WeinbergAngle {
        sin2_theta_w,
        m_w_gev: m_w,
        m_z_gev: m_z,
        ratio_mw_mz: m_w / m_z,
    }
}

pub fn gravitational_deflection(mass_kg: f64, impact_parameter_m: f64) -> LensingResult {
    let alpha_rad = 4.0 * G * mass_kg / (impact_parameter_m * C * C);
    LensingResult {
        deflection_angle_rad: alpha_rad,
        deflection_angle_arcsec: alpha_rad * 206265.0,
    }
}

pub fn hawking_radiation(mass_kg: f64) -> HawkingRadiation {
    let temp = HBAR * C * C * C / (8.0 * PI * G * mass_kg * K_B);
    let r_s = 2.0 * G * mass_kg / (C * C);
    let area = 4.0 * PI * r_s * r_s;
    let l_p_sq = HBAR * G / (C * C * C);
    let entropy_nats = area / (4.0 * l_p_sq);
    let t_evap = 5120.0 * PI * G * G * mass_kg.powi(3) / (HBAR * C.powi(4));
    HawkingRadiation {
        mass_kg,
        temperature_k: temp,
        entropy_bits: entropy_nats / 2.0_f64.ln(),
        evaporation_time_s: t_evap,
    }
}

pub fn planck_scale() -> PlanckScale {
    let m_p = (HBAR * C / G).sqrt();
    let l_p = (HBAR * G / (C * C * C)).sqrt();
    let t_p = l_p / C;
    let e_p_gev = m_p * C * C / 1.602e-10;
    PlanckScale {
        mass_kg: m_p,
        length_m: l_p,
        time_s: t_p,
        energy_gev: e_p_gev,
    }
}
