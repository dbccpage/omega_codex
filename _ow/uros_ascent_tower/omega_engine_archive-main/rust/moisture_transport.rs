// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l440_atmospheric_dynamics_sheaf__moisture_transport.rs bytes=9293 sha256=b03e421604dfaa13c39c1b37e304813e04d0bccf91e834e8fa8591523334f3ea
//! --- yaml
//! title: atmospheric_dynamics_moisture
//! file_name: moisture_transport.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Clausius-Clapeyron & Precipitation Morphisms
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L440 — Atmospheric Dynamics Sheaf: Moisture Transport
//!
//! **Operator:** `ThermodynamicState → MoistureField → PrecipitationRate`
//!
//! Formalizes the Clausius-Clapeyron relation, moisture transport, and
//! precipitation morphisms as sections of the atmospheric moisture sheaf.
//!
//! ```text
//! f64 →[clausius_clapeyron]→ f64  (T → e_s saturation vapor pressure)
//! (&MoistureState, &WindVector) →[moisture_flux]→ MoistureFlux
//! (&MoistureState) →[precipitation_morphism]→ PrecipitationRate
//! ```
//!
//! ## H¹ Obstruction
//! Condensation rate imbalance: when moisture convergence exceeds the
//! Clausius-Clapeyron capacity, the excess precipitates — a boundary
//! condition enforced by the sheaf gluing axiom.
//!
//! ## Tower bridges
//! ```text
//! peer → L440/pressure_wind (wind drives moisture transport)
//! up   → L441 (Weather Patterns — precipitation type classification)
//!        L442 (Ocean-Atmosphere — evaporation source)
//!        L443 (Climate Modeling — water cycle budget)
//! ```

// ============================================================================
// Types
// ============================================================================

/// Moisture state at a grid point.
#[derive(Debug, Clone)]
pub struct MoistureState {
    /// Temperature in Kelvin.
    pub temperature_k: f64,
    /// Specific humidity (kg/kg).
    pub specific_humidity: f64,
    /// Pressure in Pa.
    pub pressure_pa: f64,
}

/// A 2D wind vector (imported concept from pressure_wind).
#[derive(Debug, Clone)]
pub struct WindVec2 {
    pub u: f64,
    pub v: f64,
}

/// Moisture flux vector (kg/(m·s)).
#[derive(Debug, Clone)]
pub struct MoistureFlux {
    pub flux_u: f64,
    pub flux_v: f64,
    pub magnitude: f64,
}

/// Precipitation rate at a point (mm/hr equivalent).
#[derive(Debug, Clone)]
pub struct PrecipitationRate {
    pub rate_mm_hr: f64,
    /// Whether condensation is occurring (supersaturation).
    pub is_condensing: bool,
}

/// Moisture budget diagnostic.
#[derive(Debug, Clone)]
pub struct MoistureBudget {
    pub evaporation: f64,
    pub precipitation: f64,
    pub convergence: f64,
    /// Residual (E - P + convergence should ≈ 0 for steady state).
    pub residual: f64,
    pub is_balanced: bool,
}

// ============================================================================
// Morphisms
// ============================================================================

/// Clausius-Clapeyron saturation vapor pressure.
///
/// ```text
/// clausius_clapeyron: f64 → f64  (T in K → e_s in Pa)
/// ```
///
/// Uses the Magnus-Tetens approximation:
/// e_s = 610.78 × exp(17.27 × (T − 273.15) / (T − 35.85))
pub fn clausius_clapeyron(temperature_k: f64) -> f64 {
    let t_c = temperature_k - 273.15;
    610.78 * (17.27 * t_c / (t_c + 237.3)).exp()
}

/// Saturation specific humidity at given temperature and pressure.
///
/// ```text
/// saturation_specific_humidity: (f64, f64) → f64  (T_K, P_Pa → q_s)
/// ```
///
/// q_s ≈ 0.622 × e_s / (P − 0.378 × e_s)
pub fn saturation_specific_humidity(temperature_k: f64, pressure_pa: f64) -> f64 {
    let e_s = clausius_clapeyron(temperature_k);
    let denom = pressure_pa - 0.378 * e_s;
    match denom > 0.0 {
        true => 0.622 * e_s / denom,
        false => 0.0,
    }
}

/// Relative humidity from moisture state.
///
/// ```text
/// relative_humidity: &MoistureState → f64  (0.0 to 1.0+)
/// ```
pub fn relative_humidity(state: &MoistureState) -> f64 {
    let q_sat = saturation_specific_humidity(state.temperature_k, state.pressure_pa);
    match q_sat > 1e-15 {
        true => state.specific_humidity / q_sat,
        false => 0.0,
    }
}

/// Compute moisture flux from moisture state and wind.
///
/// ```text
/// moisture_flux: (&MoistureState, &WindVec2) → MoistureFlux
/// ```
///
/// F = ρ × q × V (simplified with ρ ≈ p/(R·T))
pub fn moisture_flux(state: &MoistureState, wind: &WindVec2) -> MoistureFlux {
    let r_gas = 287.0;
    let density = state.pressure_pa / (r_gas * state.temperature_k);
    let fu = density * state.specific_humidity * wind.u;
    let fv = density * state.specific_humidity * wind.v;
    MoistureFlux {
        flux_u: fu,
        flux_v: fv,
        magnitude: (fu * fu + fv * fv).sqrt(),
    }
}

/// Precipitation morphism: compute condensation rate from supersaturation.
///
/// ```text
/// precipitation_morphism: &MoistureState → PrecipitationRate
/// ```
///
/// When q > q_sat, the excess precipitates. Rate ∝ (q − q_sat) × ρ.
pub fn precipitation_morphism(state: &MoistureState) -> PrecipitationRate {
    let q_sat = saturation_specific_humidity(state.temperature_k, state.pressure_pa);
    let excess = state.specific_humidity - q_sat;

    match excess > 0.0 {
        true => {
            let r_gas = 287.0;
            let density = state.pressure_pa / (r_gas * state.temperature_k);
            // Convert kg/m³·(kg/kg) to mm/hr (rough scaling)
            let rate = excess * density * 3600.0;
            PrecipitationRate {
                rate_mm_hr: rate,
                is_condensing: true,
            }
        }
        false => PrecipitationRate {
            rate_mm_hr: 0.0,
            is_condensing: false,
        },
    }
}

/// Moisture budget check (H¹ obstruction diagnostic).
///
/// ```text
/// moisture_budget: (f64, f64, f64, f64) → MoistureBudget
/// ```
pub fn moisture_budget(
    evaporation: f64,
    precipitation: f64,
    convergence: f64,
    tolerance: f64,
) -> MoistureBudget {
    let residual = evaporation - precipitation + convergence;
    MoistureBudget {
        evaporation,
        precipitation,
        convergence,
        residual,
        is_balanced: residual.abs() < tolerance,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_clausius_clapeyron_freezing() {
        let e_s = clausius_clapeyron(273.15);
        // At 0°C, saturation vapor pressure ≈ 611 Pa
        assert!((e_s - 611.0).abs() < 5.0, "e_s = {}", e_s);
    }

    #[test]
    fn test_clausius_clapeyron_boiling() {
        let e_s = clausius_clapeyron(373.15);
        // At 100°C, should be ~101325 Pa
        assert!(e_s > 90000.0 && e_s < 120000.0, "e_s = {}", e_s);
    }

    #[test]
    fn test_clausius_clapeyron_increases_with_temp() {
        let e1 = clausius_clapeyron(280.0);
        let e2 = clausius_clapeyron(300.0);
        assert!(e2 > e1);
    }

    #[test]
    fn test_saturation_humidity_positive() {
        let qs = saturation_specific_humidity(293.15, 101325.0);
        assert!(qs > 0.0 && qs < 0.1);
    }

    #[test]
    fn test_relative_humidity_saturated() {
        let qs = saturation_specific_humidity(293.15, 101325.0);
        let state = MoistureState {
            temperature_k: 293.15,
            specific_humidity: qs,
            pressure_pa: 101325.0,
        };
        let rh = relative_humidity(&state);
        assert!((rh - 1.0).abs() < 0.01);
    }

    #[test]
    fn test_moisture_flux_direction() {
        let state = MoistureState {
            temperature_k: 293.15,
            specific_humidity: 0.01,
            pressure_pa: 101325.0,
        };
        let wind = WindVec2 { u: 10.0, v: 0.0 };
        let flux = moisture_flux(&state, &wind);
        assert!(flux.flux_u > 0.0);
        assert!(flux.flux_v.abs() < 1e-10);
    }

    #[test]
    fn test_precipitation_dry() {
        let state = MoistureState {
            temperature_k: 293.15,
            specific_humidity: 0.001, // well below saturation
            pressure_pa: 101325.0,
        };
        let precip = precipitation_morphism(&state);
        assert!(!precip.is_condensing);
        assert!(precip.rate_mm_hr.abs() < 1e-10);
    }

    #[test]
    fn test_precipitation_supersaturated() {
        let qs = saturation_specific_humidity(280.0, 101325.0);
        let state = MoistureState {
            temperature_k: 280.0,
            specific_humidity: qs * 1.5, // 50% supersaturated
            pressure_pa: 101325.0,
        };
        let precip = precipitation_morphism(&state);
        assert!(precip.is_condensing);
        assert!(precip.rate_mm_hr > 0.0);
    }

    #[test]
    fn test_moisture_budget_balanced() {
        let budget = moisture_budget(5.0, 3.0, -2.0, 0.1);
        // E - P + C = 5 - 3 + (-2) = 0
        assert!(budget.is_balanced);
    }

    #[test]
    fn test_moisture_budget_imbalanced() {
        let budget = moisture_budget(5.0, 1.0, 0.0, 0.1);
        assert!(!budget.is_balanced);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l440_atmospheric_dynamics_sheaf__moisture_transport.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__moisture_transport.rs bytes=5552 sha256=9d177f30eefb85167c87c753fa00bb6908cedadc3d4f61f7d014386eed4a5ff6


#[derive(Debug, Clone)]
pub struct MoistureState {
    pub temperature_k: f64,
    pub specific_humidity: f64,
    pub pressure_pa: f64,
}

#[derive(Debug, Clone)]
pub struct WindVec2 {
    pub u: f64,
    pub v: f64,
}

#[derive(Debug, Clone)]
pub struct MoistureFlux {
    pub flux_u: f64,
    pub flux_v: f64,
    pub magnitude: f64,
}

#[derive(Debug, Clone)]
pub struct PrecipitationRate {
    pub rate_mm_hr: f64,
    pub is_condensing: bool,
}

#[derive(Debug, Clone)]
pub struct MoistureBudget {
    pub evaporation: f64,
    pub precipitation: f64,
    pub convergence: f64,
    pub residual: f64,
    pub is_balanced: bool,
}

pub fn clausius_clapeyron(temperature_k: f64) -> f64 {
    let t_c = temperature_k - 273.15;
    610.78 * (17.27 * t_c / (t_c + 237.3)).exp()
}

pub fn saturation_specific_humidity(temperature_k: f64, pressure_pa: f64) -> f64 {
    let e_s = clausius_clapeyron(temperature_k);
    let denom = pressure_pa - 0.378 * e_s;
    match denom > 0.0 {
        true => 0.622 * e_s / denom,
        false => 0.0,
    }
}

pub fn relative_humidity(state: &MoistureState) -> f64 {
    let q_sat = saturation_specific_humidity(state.temperature_k, state.pressure_pa);
    match q_sat > 1e-15 {
        true => state.specific_humidity / q_sat,
        false => 0.0,
    }
}

pub fn moisture_flux(state: &MoistureState, wind: &WindVec2) -> MoistureFlux {
    let r_gas = 287.0;
    let density = state.pressure_pa / (r_gas * state.temperature_k);
    let fu = density * state.specific_humidity * wind.u;
    let fv = density * state.specific_humidity * wind.v;
    MoistureFlux {
        flux_u: fu,
        flux_v: fv,
        magnitude: (fu * fu + fv * fv).sqrt(),
    }
}

pub fn precipitation_morphism(state: &MoistureState) -> PrecipitationRate {
    let q_sat = saturation_specific_humidity(state.temperature_k, state.pressure_pa);
    let excess = state.specific_humidity - q_sat;

    match excess > 0.0 {
        true => {
            let r_gas = 287.0;
            let density = state.pressure_pa / (r_gas * state.temperature_k);
            let rate = excess * density * 3600.0;
            PrecipitationRate {
                rate_mm_hr: rate,
                is_condensing: true,
            }
        }
        false => PrecipitationRate {
            rate_mm_hr: 0.0,
            is_condensing: false,
        },
    }
}

pub fn moisture_budget(
    evaporation: f64,
    precipitation: f64,
    convergence: f64,
    tolerance: f64,
) -> MoistureBudget {
    let residual = evaporation - precipitation + convergence;
    MoistureBudget {
        evaporation,
        precipitation,
        convergence,
        residual,
        is_balanced: residual.abs() < tolerance,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_clausius_clapeyron_freezing() {
        let e_s = clausius_clapeyron(273.15);
        assert!((e_s - 611.0).abs() < 5.0, "e_s = {}", e_s);
    }

    #[test]
    fn test_clausius_clapeyron_boiling() {
        let e_s = clausius_clapeyron(373.15);
        assert!(e_s > 90000.0 && e_s < 120000.0, "e_s = {}", e_s);
    }

    #[test]
    fn test_clausius_clapeyron_increases_with_temp() {
        let e1 = clausius_clapeyron(280.0);
        let e2 = clausius_clapeyron(300.0);
        assert!(e2 > e1);
    }

    #[test]
    fn test_saturation_humidity_positive() {
        let qs = saturation_specific_humidity(293.15, 101325.0);
        assert!(qs > 0.0 && qs < 0.1);
    }

    #[test]
    fn test_relative_humidity_saturated() {
        let qs = saturation_specific_humidity(293.15, 101325.0);
        let state = MoistureState {
            temperature_k: 293.15,
            specific_humidity: qs,
            pressure_pa: 101325.0,
        };
        let rh = relative_humidity(&state);
        assert!((rh - 1.0).abs() < 0.01);
    }

    #[test]
    fn test_moisture_flux_direction() {
        let state = MoistureState {
            temperature_k: 293.15,
            specific_humidity: 0.01,
            pressure_pa: 101325.0,
        };
        let wind = WindVec2 { u: 10.0, v: 0.0 };
        let flux = moisture_flux(&state, &wind);
        assert!(flux.flux_u > 0.0);
        assert!(flux.flux_v.abs() < 1e-10);
    }

    #[test]
    fn test_precipitation_dry() {
        let state = MoistureState {
            temperature_k: 293.15,
            specific_humidity: 0.001, // well below saturation
            pressure_pa: 101325.0,
        };
        let precip = precipitation_morphism(&state);
        assert!(!precip.is_condensing);
        assert!(precip.rate_mm_hr.abs() < 1e-10);
    }

    #[test]
    fn test_precipitation_supersaturated() {
        let qs = saturation_specific_humidity(280.0, 101325.0);
        let state = MoistureState {
            temperature_k: 280.0,
            specific_humidity: qs * 1.5, // 50% supersaturated
            pressure_pa: 101325.0,
        };
        let precip = precipitation_morphism(&state);
        assert!(precip.is_condensing);
        assert!(precip.rate_mm_hr > 0.0);
    }

    #[test]
    fn test_moisture_budget_balanced() {
        let budget = moisture_budget(5.0, 3.0, -2.0, 0.1);
        assert!(budget.is_balanced);
    }

    #[test]
    fn test_moisture_budget_imbalanced() {
        let budget = moisture_budget(5.0, 1.0, 0.0, 0.1);
        assert!(!budget.is_balanced);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__moisture_transport.rs
