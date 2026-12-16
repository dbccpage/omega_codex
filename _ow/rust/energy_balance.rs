// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l443_climate_modeling_presheaf__energy_balance.rs bytes=10392 sha256=c3dca349843ab722e24b0711039300bf3f4e230d2eb4732e391edf1d31b26fb3
//! --- yaml
//! title: climate_modeling_presheaf
//! file_name: energy_balance.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Planetary Energy Balance & Climate Sensitivity
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L443 — Climate Modeling Presheaf
//!
//! **Operator:** `RadiativeParams → EnergyBalance → ClimateSensitivity`
//!
//! Formalizes the Stefan-Boltzmann emission law, planetary radiative balance,
//! and equilibrium climate sensitivity (ECS) as presheaf sections on the
//! climate state manifold.
//!
//! ```text
//! f64 →[stefan_boltzmann_emission]→ f64  (T → radiant exitance)
//! &RadiativeParams →[radiative_balance]→ RadiativeBalance
//! &RadiativeBalance →[climate_sensitivity]→ ClimateSensitivity
//! ```
//!
//! ## H¹ Obstruction
//! Planetary radiative imbalance: N = S(1-α)/4 − εσT⁴ ≠ 0. Nonzero N
//! indicates the climate system is not in equilibrium (transient warming
//! or cooling) — a section of the energy balance presheaf that does not
//! yet satisfy the gluing condition.
//!
//! ## Tower bridges
//! ```text
//! down → L440 (Atmospheric Dynamics — atmospheric state)
//!        L442 (Ocean-Atmosphere — heat uptake/release)
//!        L439 (Remote Sensing — radiative budget measurements)
//! peer → L441 (Weather — circulation patterns under climate change)
//! up   → L060_2 (Geological Category — paleoclimate record)
//! ```

// ============================================================================
// Types
// ============================================================================

/// Stefan-Boltzmann constant (W·m⁻²·K⁻⁴).
pub const STEFAN_BOLTZMANN: f64 = 5.670_374_419e-8;

/// Solar constant (W/m²).
pub const SOLAR_CONSTANT: f64 = 1361.0;

/// Radiative parameters for the energy balance model.
#[derive(Debug, Clone)]
pub struct RadiativeParams {
    /// Planetary albedo (0-1).
    pub albedo: f64,
    /// Effective emissivity (0-1).
    pub emissivity: f64,
    /// Surface temperature (K).
    pub surface_temp_k: f64,
    /// Solar irradiance (W/m², defaults to solar constant).
    pub solar_irradiance: f64,
}

/// Result of the planetary radiative balance calculation.
#[derive(Debug, Clone)]
pub struct RadiativeBalance {
    /// Absorbed shortwave radiation (W/m²).
    pub absorbed_shortwave: f64,
    /// Outgoing longwave radiation (W/m²).
    pub outgoing_longwave: f64,
    /// Net radiative imbalance (W/m²): positive = warming.
    pub imbalance: f64,
    /// Whether system is in radiative equilibrium.
    pub is_equilibrium: bool,
}

/// Equilibrium climate sensitivity result.
#[derive(Debug, Clone)]
pub struct ClimateSensitivity {
    /// Equilibrium temperature for current params (K).
    pub equilibrium_temp_k: f64,
    /// Temperature change for CO2 doubling (K).
    pub ecs_k: f64,
    /// Climate feedback parameter (W·m⁻²·K⁻¹).
    pub feedback_parameter: f64,
}

/// Greenhouse gas forcing.
#[derive(Debug, Clone)]
pub struct GHGForcing {
    /// CO2 concentration (ppm).
    pub co2_ppm: f64,
    /// Reference CO2 concentration (ppm).
    pub co2_ref_ppm: f64,
    /// Radiative forcing (W/m²).
    pub forcing: f64,
}

/// Transient climate response.
#[derive(Debug, Clone)]
pub struct TransientResponse {
    /// Forcing (W/m²).
    pub forcing: f64,
    /// Ocean heat uptake (W/m²).
    pub ocean_heat_uptake: f64,
    /// Surface warming (K).
    pub warming: f64,
    /// Feedback parameter (W·m⁻²·K⁻¹).
    pub feedback: f64,
}

// ============================================================================
// Morphisms
// ============================================================================

/// Stefan-Boltzmann radiant exitance.
///
/// ```text
/// stefan_boltzmann_emission: f64 → f64  (T_K → W/m²)
/// ```
///
/// M = ε × σ × T⁴
pub fn stefan_boltzmann_emission(temperature_k: f64, emissivity: f64) -> f64 {
    emissivity * STEFAN_BOLTZMANN * temperature_k.powi(4)
}

/// Compute the planetary radiative balance.
///
/// ```text
/// radiative_balance: &RadiativeParams → RadiativeBalance
/// ```
///
/// Absorbed SW = S(1−α)/4
/// Outgoing LW = εσT⁴
/// Imbalance = ASW − OLR
pub fn radiative_balance(params: &RadiativeParams) -> RadiativeBalance {
    let asw = params.solar_irradiance * (1.0 - params.albedo) / 4.0;
    let olr = stefan_boltzmann_emission(params.surface_temp_k, params.emissivity);
    let imbalance = asw - olr;

    RadiativeBalance {
        absorbed_shortwave: asw,
        outgoing_longwave: olr,
        imbalance,
        is_equilibrium: imbalance.abs() < 1.0,
    }
}

/// Compute equilibrium temperature and climate sensitivity.
///
/// ```text
/// climate_sensitivity: (&RadiativeParams, f64) → ClimateSensitivity
/// ```
///
/// T_eq = (S(1−α)/(4εσ))^{1/4}
/// ECS ≈ ΔF_{2×CO2} / λ, where λ = 4εσT³ (Planck feedback)
pub fn climate_sensitivity(params: &RadiativeParams, co2_forcing: f64) -> ClimateSensitivity {
    let asw = params.solar_irradiance * (1.0 - params.albedo) / 4.0;
    let t_eq = (asw / (params.emissivity * STEFAN_BOLTZMANN)).powf(0.25);

    // Planck feedback parameter: λ = 4εσT³
    let lambda = 4.0 * params.emissivity * STEFAN_BOLTZMANN * t_eq.powi(3);

    let ecs = match lambda > 1e-15 {
        true => co2_forcing / lambda,
        false => 0.0,
    };

    ClimateSensitivity {
        equilibrium_temp_k: t_eq,
        ecs_k: ecs,
        feedback_parameter: lambda,
    }
}

/// Compute CO2 radiative forcing using the Myhre et al. (1998) formula.
///
/// ```text
/// co2_forcing: (f64, f64) → GHGForcing
/// ```
///
/// ΔF = 5.35 × ln(C/C₀) W/m²
pub fn co2_forcing(co2_ppm: f64, co2_ref_ppm: f64) -> GHGForcing {
    let forcing = match co2_ppm > 0.0 && co2_ref_ppm > 0.0 {
        true => 5.35 * (co2_ppm / co2_ref_ppm).ln(),
        false => 0.0,
    };
    GHGForcing {
        co2_ppm,
        co2_ref_ppm,
        forcing,
    }
}

/// Transient climate response: warming = (F − N) / λ.
///
/// ```text
/// transient_response: (f64, f64, f64) → TransientResponse
/// ```
///
/// F = forcing, N = ocean heat uptake, λ = feedback parameter.
pub fn transient_response(
    forcing: f64,
    ocean_heat_uptake: f64,
    feedback: f64,
) -> TransientResponse {
    let warming = match feedback > 1e-15 {
        true => (forcing - ocean_heat_uptake) / feedback,
        false => 0.0,
    };
    TransientResponse {
        forcing,
        ocean_heat_uptake,
        warming,
        feedback,
    }
}

/// Compute global mean temperature for a simple energy balance model.
///
/// ```text
/// simple_ebm_temperature: (f64, f64, f64) → f64
/// ```
///
/// T = (S(1-α) / (4εσ))^{1/4}
pub fn simple_ebm_temperature(solar: f64, albedo: f64, emissivity: f64) -> f64 {
    let absorbed = solar * (1.0 - albedo) / 4.0;
    match emissivity > 1e-15 {
        true => (absorbed / (emissivity * STEFAN_BOLTZMANN)).powf(0.25),
        false => 0.0,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stefan_boltzmann_earth() {
        // Earth at ~288K, emissivity ~1
        let m = stefan_boltzmann_emission(288.0, 1.0);
        // σ × 288⁴ ≈ 390 W/m²
        assert!(m > 380.0 && m < 400.0, "M = {}", m);
    }

    #[test]
    fn test_stefan_boltzmann_zero() {
        assert!(stefan_boltzmann_emission(0.0, 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_radiative_balance_earth() {
        let params = RadiativeParams {
            albedo: 0.30,
            emissivity: 0.612, // effective emissivity with greenhouse effect
            surface_temp_k: 288.0,
            solar_irradiance: SOLAR_CONSTANT,
        };
        let rb = radiative_balance(&params);
        // ASW ≈ 1361 × 0.7 / 4 ≈ 238 W/m²
        assert!(rb.absorbed_shortwave > 230.0 && rb.absorbed_shortwave < 250.0);
        // Should be near equilibrium if emissivity is tuned correctly
        assert!(rb.imbalance.abs() < 5.0, "imbalance = {}", rb.imbalance);
    }

    #[test]
    fn test_equilibrium_temperature_no_atmosphere() {
        // Bare Earth: no greenhouse, emissivity = 1
        let t = simple_ebm_temperature(SOLAR_CONSTANT, 0.30, 1.0);
        // Should be ~255 K (−18°C)
        assert!(t > 250.0 && t < 260.0, "T = {}", t);
    }

    #[test]
    fn test_co2_forcing_doubling() {
        let f = co2_forcing(560.0, 280.0);
        // ΔF = 5.35 × ln(2) ≈ 3.71 W/m²
        assert!((f.forcing - 3.71).abs() < 0.1, "forcing = {}", f.forcing);
    }

    #[test]
    fn test_co2_forcing_no_change() {
        let f = co2_forcing(280.0, 280.0);
        assert!(f.forcing.abs() < 1e-10);
    }

    #[test]
    fn test_climate_sensitivity_reasonable() {
        let params = RadiativeParams {
            albedo: 0.30,
            emissivity: 0.612,
            surface_temp_k: 288.0,
            solar_irradiance: SOLAR_CONSTANT,
        };
        let cs = climate_sensitivity(&params, 3.7); // 2×CO2 forcing
                                                    // ECS typically 1.5-4.5 K
        assert!(cs.ecs_k > 0.5 && cs.ecs_k < 6.0, "ECS = {}", cs.ecs_k);
    }

    #[test]
    fn test_transient_response() {
        let tr = transient_response(3.7, 0.7, 1.2);
        // Warming = (3.7 - 0.7) / 1.2 = 2.5 K
        assert!((tr.warming - 2.5).abs() < 0.01);
    }

    #[test]
    fn test_transient_response_zero_forcing() {
        let tr = transient_response(0.0, 0.0, 1.2);
        assert!(tr.warming.abs() < 1e-10);
    }

    #[test]
    fn test_radiative_balance_imbalance_detected() {
        let params = RadiativeParams {
            albedo: 0.30,
            emissivity: 0.5, // Too low → warming imbalance
            surface_temp_k: 250.0,
            solar_irradiance: SOLAR_CONSTANT,
        };
        let rb = radiative_balance(&params);
        assert!(!rb.is_equilibrium);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l443_climate_modeling_presheaf__energy_balance.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__energy_balance.rs bytes=5506 sha256=707190c69eb174e872424d8ed809149e59f356ae667b8e991d0b4a75a90b0185


pub const STEFAN_BOLTZMANN: f64 = 5.670_374_419e-8;

pub const SOLAR_CONSTANT: f64 = 1361.0;

#[derive(Debug, Clone)]
pub struct RadiativeParams {
    pub albedo: f64,
    pub emissivity: f64,
    pub surface_temp_k: f64,
    pub solar_irradiance: f64,
}

#[derive(Debug, Clone)]
pub struct RadiativeBalance {
    pub absorbed_shortwave: f64,
    pub outgoing_longwave: f64,
    pub imbalance: f64,
    pub is_equilibrium: bool,
}

#[derive(Debug, Clone)]
pub struct ClimateSensitivity {
    pub equilibrium_temp_k: f64,
    pub ecs_k: f64,
    pub feedback_parameter: f64,
}

#[derive(Debug, Clone)]
pub struct GHGForcing {
    pub co2_ppm: f64,
    pub co2_ref_ppm: f64,
    pub forcing: f64,
}

#[derive(Debug, Clone)]
pub struct TransientResponse {
    pub forcing: f64,
    pub ocean_heat_uptake: f64,
    pub warming: f64,
    pub feedback: f64,
}

pub fn stefan_boltzmann_emission(temperature_k: f64, emissivity: f64) -> f64 {
    emissivity * STEFAN_BOLTZMANN * temperature_k.powi(4)
}

pub fn radiative_balance(params: &RadiativeParams) -> RadiativeBalance {
    let asw = params.solar_irradiance * (1.0 - params.albedo) / 4.0;
    let olr = stefan_boltzmann_emission(params.surface_temp_k, params.emissivity);
    let imbalance = asw - olr;

    RadiativeBalance {
        absorbed_shortwave: asw,
        outgoing_longwave: olr,
        imbalance,
        is_equilibrium: imbalance.abs() < 1.0,
    }
}

pub fn climate_sensitivity(params: &RadiativeParams, co2_forcing: f64) -> ClimateSensitivity {
    let asw = params.solar_irradiance * (1.0 - params.albedo) / 4.0;
    let t_eq = (asw / (params.emissivity * STEFAN_BOLTZMANN)).powf(0.25);

    let lambda = 4.0 * params.emissivity * STEFAN_BOLTZMANN * t_eq.powi(3);

    let ecs = match lambda > 1e-15 {
        true => co2_forcing / lambda,
        false => 0.0,
    };

    ClimateSensitivity {
        equilibrium_temp_k: t_eq,
        ecs_k: ecs,
        feedback_parameter: lambda,
    }
}

pub fn co2_forcing(co2_ppm: f64, co2_ref_ppm: f64) -> GHGForcing {
    let forcing = match co2_ppm > 0.0 && co2_ref_ppm > 0.0 {
        true => 5.35 * (co2_ppm / co2_ref_ppm).ln(),
        false => 0.0,
    };
    GHGForcing {
        co2_ppm,
        co2_ref_ppm,
        forcing,
    }
}

pub fn transient_response(
    forcing: f64,
    ocean_heat_uptake: f64,
    feedback: f64,
) -> TransientResponse {
    let warming = match feedback > 1e-15 {
        true => (forcing - ocean_heat_uptake) / feedback,
        false => 0.0,
    };
    TransientResponse {
        forcing,
        ocean_heat_uptake,
        warming,
        feedback,
    }
}

pub fn simple_ebm_temperature(solar: f64, albedo: f64, emissivity: f64) -> f64 {
    let absorbed = solar * (1.0 - albedo) / 4.0;
    match emissivity > 1e-15 {
        true => (absorbed / (emissivity * STEFAN_BOLTZMANN)).powf(0.25),
        false => 0.0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stefan_boltzmann_earth() {
        let m = stefan_boltzmann_emission(288.0, 1.0);
        assert!(m > 380.0 && m < 400.0, "M = {}", m);
    }

    #[test]
    fn test_stefan_boltzmann_zero() {
        assert!(stefan_boltzmann_emission(0.0, 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_radiative_balance_earth() {
        let params = RadiativeParams {
            albedo: 0.30,
            emissivity: 0.612, // effective emissivity with greenhouse effect
            surface_temp_k: 288.0,
            solar_irradiance: SOLAR_CONSTANT,
        };
        let rb = radiative_balance(&params);
        assert!(rb.absorbed_shortwave > 230.0 && rb.absorbed_shortwave < 250.0);
        assert!(rb.imbalance.abs() < 5.0, "imbalance = {}", rb.imbalance);
    }

    #[test]
    fn test_equilibrium_temperature_no_atmosphere() {
        let t = simple_ebm_temperature(SOLAR_CONSTANT, 0.30, 1.0);
        assert!(t > 250.0 && t < 260.0, "T = {}", t);
    }

    #[test]
    fn test_co2_forcing_doubling() {
        let f = co2_forcing(560.0, 280.0);
        assert!((f.forcing - 3.71).abs() < 0.1, "forcing = {}", f.forcing);
    }

    #[test]
    fn test_co2_forcing_no_change() {
        let f = co2_forcing(280.0, 280.0);
        assert!(f.forcing.abs() < 1e-10);
    }

    #[test]
    fn test_climate_sensitivity_reasonable() {
        let params = RadiativeParams {
            albedo: 0.30,
            emissivity: 0.612,
            surface_temp_k: 288.0,
            solar_irradiance: SOLAR_CONSTANT,
        };
        let cs = climate_sensitivity(&params, 3.7); // 2×CO2 forcing
        assert!(cs.ecs_k > 0.5 && cs.ecs_k < 6.0, "ECS = {}", cs.ecs_k);
    }

    #[test]
    fn test_transient_response() {
        let tr = transient_response(3.7, 0.7, 1.2);
        assert!((tr.warming - 2.5).abs() < 0.01);
    }

    #[test]
    fn test_transient_response_zero_forcing() {
        let tr = transient_response(0.0, 0.0, 1.2);
        assert!(tr.warming.abs() < 1e-10);
    }

    #[test]
    fn test_radiative_balance_imbalance_detected() {
        let params = RadiativeParams {
            albedo: 0.30,
            emissivity: 0.5, // Too low → warming imbalance
            surface_temp_k: 250.0,
            solar_irradiance: SOLAR_CONSTANT,
        };
        let rb = radiative_balance(&params);
        assert!(!rb.is_equilibrium);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__energy_balance.rs
