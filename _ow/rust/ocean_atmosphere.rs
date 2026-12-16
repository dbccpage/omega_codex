// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l442_ocean_atmosphere_coupling__ocean_atmosphere.rs bytes=11617 sha256=9ddc313398d4fa9ba46a73d011fd60f27dbb9f61869cf1542c44830420aa3eca
//! --- yaml
//! title: ocean_atmosphere_coupling
//! file_name: ocean_atmosphere.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Bulk Aerodynamic Flux & ENSO Index
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L442 — Ocean-Atmosphere Coupling
//!
//! **Operator:** `(OceanState, AtmosphericState) → SurfaceFlux → ENSOIndex`
//!
//! Formalizes the bulk aerodynamic flux formulas for sensible/latent heat
//! exchange, thermohaline state, and ENSO index as sheaf morphisms
//! coupling the ocean and atmospheric state manifolds.
//!
//! ```text
//! (&OceanSurface, &AtmSurface) →[bulk_aerodynamic_flux]→ SurfaceHeatFlux
//! (&OceanColumn) →[thermohaline_state]→ ThermohalineState
//! &[f64] →[enso_index]→ ENSOState
//! ```
//!
//! ## H¹ Obstruction
//! Net heat flux imbalance: |Q_sw − Q_lw − Q_sh − Q_lh| > ε indicates
//! unmeasured energy sources/sinks at the ocean-atmosphere interface.
//!
//! ## Tower bridges
//! ```text
//! down → L055 (Navier-Stokes — ocean current dynamics)
//!        L440 (Atmospheric Dynamics — wind stress, moisture)
//! peer → L441 (Weather Patterns — SST influence on weather)
//! up   → L443 (Climate Modeling — coupled GCM energy budget)
//! ```

// ============================================================================
// Types
// ============================================================================

/// Ocean surface state.
#[derive(Debug, Clone)]
pub struct OceanSurface {
    /// Sea surface temperature (K).
    pub sst_k: f64,
    /// Surface salinity (psu).
    pub salinity_psu: f64,
    /// Current speed (m/s).
    pub current_speed: f64,
}

/// Atmospheric surface state (just above the ocean).
#[derive(Debug, Clone)]
pub struct AtmSurface {
    /// Air temperature at 10m (K).
    pub air_temp_k: f64,
    /// Specific humidity at 10m (kg/kg).
    pub specific_humidity: f64,
    /// Wind speed at 10m (m/s).
    pub wind_speed: f64,
    /// Sea-level pressure (Pa).
    pub pressure_pa: f64,
}

/// Surface heat flux components (W/m²).
#[derive(Debug, Clone)]
pub struct SurfaceHeatFlux {
    /// Sensible heat flux (positive = ocean → atmosphere).
    pub sensible: f64,
    /// Latent heat flux (positive = evaporation).
    pub latent: f64,
    /// Net flux (sensible + latent).
    pub net: f64,
}

/// Ocean column state for thermohaline analysis.
#[derive(Debug, Clone)]
pub struct OceanColumn {
    pub depths: Vec<f64>,
    pub temperatures: Vec<f64>,
    pub salinities: Vec<f64>,
}

/// Thermohaline state diagnostic.
#[derive(Debug, Clone)]
pub struct ThermohalineState {
    /// Mixed layer depth (m).
    pub mixed_layer_depth: f64,
    /// Thermocline strength (°C/m).
    pub thermocline_gradient: f64,
    /// Surface density (kg/m³).
    pub surface_density: f64,
    /// Brunt-Väisälä frequency squared (s⁻²).
    pub n2_max: f64,
}

/// ENSO state classification.
#[derive(Debug, Clone, PartialEq)]
pub enum ENSOPhase {
    ElNino,
    LaNina,
    Neutral,
}

/// ENSO index result.
#[derive(Debug, Clone)]
pub struct ENSOState {
    /// Niño 3.4 SST anomaly (°C).
    pub nino34_anomaly: f64,
    pub phase: ENSOPhase,
}

/// Heat flux balance diagnostic (H¹ obstruction).
#[derive(Debug, Clone)]
pub struct FluxBalance {
    pub shortwave_in: f64,
    pub longwave_out: f64,
    pub sensible_out: f64,
    pub latent_out: f64,
    pub residual: f64,
    pub is_balanced: bool,
}

// ============================================================================
// Morphisms
// ============================================================================

/// Bulk aerodynamic flux formulas for sensible and latent heat.
///
/// ```text
/// bulk_aerodynamic_flux: (&OceanSurface, &AtmSurface) → SurfaceHeatFlux
/// ```
///
/// Q_sh = ρ × c_p × C_H × U × (SST − T_air)
/// Q_lh = ρ × L_v × C_E × U × (q_s(SST) − q_air)
pub fn bulk_aerodynamic_flux(ocean: &OceanSurface, atm: &AtmSurface) -> SurfaceHeatFlux {
    let rho = 1.225; // kg/m³ (approximate air density at sea level)
    let cp = 1004.0; // J/(kg·K) specific heat of air
    let lv = 2.5e6; // J/kg latent heat of vaporization
    let ch = 1.3e-3; // sensible heat transfer coefficient
    let ce = 1.5e-3; // latent heat transfer coefficient

    let u = atm.wind_speed;
    let dt = ocean.sst_k - atm.air_temp_k;

    // Saturation specific humidity at SST
    let t_c = ocean.sst_k - 273.15;
    let e_s = 610.78 * (17.27 * t_c / (t_c + 237.3)).exp();
    let q_s = 0.622 * e_s / (atm.pressure_pa - 0.378 * e_s);
    let dq = q_s - atm.specific_humidity;

    let sensible = rho * cp * ch * u * dt;
    let latent = rho * lv * ce * u * dq;

    SurfaceHeatFlux {
        sensible,
        latent,
        net: sensible + latent,
    }
}

/// Thermohaline state analysis from an ocean column profile.
///
/// ```text
/// thermohaline_state: &OceanColumn → ThermohalineState
/// ```
///
/// Mixed layer depth: depth where T drops > 0.5°C from surface.
/// Thermocline gradient: maximum dT/dz in the profile.
pub fn thermohaline_state(column: &OceanColumn) -> ThermohalineState {
    let surface_t = column.temperatures.first().copied().unwrap_or(15.0);
    let surface_s = column.salinities.first().copied().unwrap_or(35.0);

    // Mixed layer depth: first depth where |T - T_surface| > 0.5
    let mld = column
        .depths
        .iter()
        .zip(column.temperatures.iter())
        .find(|(_, &t)| (t - surface_t).abs() > 0.5)
        .map(|(&d, _)| d)
        .unwrap_or(*column.depths.last().unwrap_or(&0.0));

    // Maximum temperature gradient
    let thermocline_gradient = column
        .temperatures
        .windows(2)
        .zip(column.depths.windows(2))
        .map(|(ts, ds)| {
            let dt = (ts[0] - ts[1]).abs();
            let dz = (ds[1] - ds[0]).abs().max(1e-3);
            dt / dz
        })
        .fold(0.0_f64, f64::max);

    // Simplified density (UNESCO equation approximation)
    let surface_density = 1000.0 + 0.8 * surface_s - 0.2 * (surface_t - 273.15_f64.max(0.0));

    // Brunt-Väisälä frequency squared (simplified)
    let g = 9.81;
    let n2 = match mld > 1.0 {
        true => g * thermocline_gradient / surface_t.max(1.0),
        false => 0.0,
    };

    ThermohalineState {
        mixed_layer_depth: mld,
        thermocline_gradient,
        surface_density,
        n2_max: n2,
    }
}

/// Compute ENSO index from Niño 3.4 region SST anomalies.
///
/// ```text
/// enso_index: &[f64] → ENSOState
/// ```
///
/// Input: monthly SST anomalies in the Niño 3.4 region (5°N-5°S, 170°W-120°W).
/// El Niño: 3-month running mean > +0.5°C
/// La Niña: 3-month running mean < −0.5°C
pub fn enso_index(monthly_anomalies: &[f64]) -> ENSOState {
    let mean_anomaly = match monthly_anomalies.is_empty() {
        true => 0.0,
        false => {
            // Use last 3 months (or all if < 3)
            let n = monthly_anomalies.len().min(3);
            let recent: f64 = monthly_anomalies.iter().rev().take(n).sum::<f64>();
            recent / n as f64
        }
    };

    let phase = match mean_anomaly {
        a if a > 0.5 => ENSOPhase::ElNino,
        a if a < -0.5 => ENSOPhase::LaNina,
        _ => ENSOPhase::Neutral,
    };

    ENSOState {
        nino34_anomaly: mean_anomaly,
        phase,
    }
}

/// Heat flux balance diagnostic (H¹ obstruction).
///
/// ```text
/// flux_balance: (f64, f64, f64, f64, f64) → FluxBalance
/// ```
pub fn flux_balance(
    shortwave_in: f64,
    longwave_out: f64,
    sensible_out: f64,
    latent_out: f64,
    tolerance: f64,
) -> FluxBalance {
    let residual = shortwave_in - longwave_out - sensible_out - latent_out;
    FluxBalance {
        shortwave_in,
        longwave_out,
        sensible_out,
        latent_out,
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
    fn test_bulk_flux_warm_sst() {
        let ocean = OceanSurface {
            sst_k: 300.0, // 27°C
            salinity_psu: 35.0,
            current_speed: 0.5,
        };
        let atm = AtmSurface {
            air_temp_k: 295.0, // 22°C
            specific_humidity: 0.01,
            wind_speed: 8.0,
            pressure_pa: 101325.0,
        };
        let flux = bulk_aerodynamic_flux(&ocean, &atm);
        assert!(flux.sensible > 0.0, "Warm SST → positive sensible flux");
        assert!(flux.latent > 0.0, "Warm SST → evaporation");
    }

    #[test]
    fn test_bulk_flux_cold_sst() {
        let ocean = OceanSurface {
            sst_k: 275.0, // 2°C
            salinity_psu: 35.0,
            current_speed: 0.2,
        };
        let atm = AtmSurface {
            air_temp_k: 280.0, // 7°C
            specific_humidity: 0.005,
            wind_speed: 5.0,
            pressure_pa: 101325.0,
        };
        let flux = bulk_aerodynamic_flux(&ocean, &atm);
        assert!(
            flux.sensible < 0.0,
            "Cold SST → negative sensible flux (atmosphere → ocean)"
        );
    }

    #[test]
    fn test_bulk_flux_zero_wind() {
        let ocean = OceanSurface {
            sst_k: 300.0,
            salinity_psu: 35.0,
            current_speed: 0.0,
        };
        let atm = AtmSurface {
            air_temp_k: 290.0,
            specific_humidity: 0.01,
            wind_speed: 0.0,
            pressure_pa: 101325.0,
        };
        let flux = bulk_aerodynamic_flux(&ocean, &atm);
        assert!(flux.sensible.abs() < 1e-10, "No wind → no turbulent flux");
    }

    #[test]
    fn test_thermohaline_mld() {
        let column = OceanColumn {
            depths: vec![0.0, 10.0, 20.0, 50.0, 100.0, 200.0],
            temperatures: vec![25.0, 25.0, 24.8, 20.0, 10.0, 5.0],
            salinities: vec![35.0, 35.0, 35.1, 35.2, 35.0, 34.8],
        };
        let state = thermohaline_state(&column);
        // MLD should be around 50m (where T drops from 25 to 20)
        assert!(state.mixed_layer_depth > 20.0 && state.mixed_layer_depth <= 50.0);
    }

    #[test]
    fn test_enso_el_nino() {
        let anomalies = vec![0.8, 1.0, 1.2];
        let state = enso_index(&anomalies);
        assert_eq!(state.phase, ENSOPhase::ElNino);
        assert!(state.nino34_anomaly > 0.5);
    }

    #[test]
    fn test_enso_la_nina() {
        let anomalies = vec![-0.8, -1.0, -0.9];
        let state = enso_index(&anomalies);
        assert_eq!(state.phase, ENSOPhase::LaNina);
    }

    #[test]
    fn test_enso_neutral() {
        let anomalies = vec![0.1, -0.2, 0.3];
        let state = enso_index(&anomalies);
        assert_eq!(state.phase, ENSOPhase::Neutral);
    }

    #[test]
    fn test_flux_balance_balanced() {
        let fb = flux_balance(200.0, 100.0, 50.0, 50.0, 5.0);
        // 200 - 100 - 50 - 50 = 0
        assert!(fb.is_balanced);
    }

    #[test]
    fn test_flux_balance_imbalanced() {
        let fb = flux_balance(300.0, 100.0, 50.0, 50.0, 5.0);
        // 300 - 100 - 50 - 50 = 100
        assert!(!fb.is_balanced);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l442_ocean_atmosphere_coupling__ocean_atmosphere.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__ocean_atmosphere.rs bytes=7419 sha256=272338748500c14ac22a7e1fb264bb752e3d57a1d6623cd3c88e14c8c510a1ae


#[derive(Debug, Clone)]
pub struct OceanSurface {
    pub sst_k: f64,
    pub salinity_psu: f64,
    pub current_speed: f64,
}

#[derive(Debug, Clone)]
pub struct AtmSurface {
    pub air_temp_k: f64,
    pub specific_humidity: f64,
    pub wind_speed: f64,
    pub pressure_pa: f64,
}

#[derive(Debug, Clone)]
pub struct SurfaceHeatFlux {
    pub sensible: f64,
    pub latent: f64,
    pub net: f64,
}

#[derive(Debug, Clone)]
pub struct OceanColumn {
    pub depths: Vec<f64>,
    pub temperatures: Vec<f64>,
    pub salinities: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct ThermohalineState {
    pub mixed_layer_depth: f64,
    pub thermocline_gradient: f64,
    pub surface_density: f64,
    pub n2_max: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ENSOPhase {
    ElNino,
    LaNina,
    Neutral,
}

#[derive(Debug, Clone)]
pub struct ENSOState {
    pub nino34_anomaly: f64,
    pub phase: ENSOPhase,
}

#[derive(Debug, Clone)]
pub struct FluxBalance {
    pub shortwave_in: f64,
    pub longwave_out: f64,
    pub sensible_out: f64,
    pub latent_out: f64,
    pub residual: f64,
    pub is_balanced: bool,
}

pub fn bulk_aerodynamic_flux(ocean: &OceanSurface, atm: &AtmSurface) -> SurfaceHeatFlux {
    let rho = 1.225; // kg/m³ (approximate air density at sea level)
    let cp = 1004.0; // J/(kg·K) specific heat of air
    let lv = 2.5e6; // J/kg latent heat of vaporization
    let ch = 1.3e-3; // sensible heat transfer coefficient
    let ce = 1.5e-3; // latent heat transfer coefficient

    let u = atm.wind_speed;
    let dt = ocean.sst_k - atm.air_temp_k;

    let t_c = ocean.sst_k - 273.15;
    let e_s = 610.78 * (17.27 * t_c / (t_c + 237.3)).exp();
    let q_s = 0.622 * e_s / (atm.pressure_pa - 0.378 * e_s);
    let dq = q_s - atm.specific_humidity;

    let sensible = rho * cp * ch * u * dt;
    let latent = rho * lv * ce * u * dq;

    SurfaceHeatFlux {
        sensible,
        latent,
        net: sensible + latent,
    }
}

pub fn thermohaline_state(column: &OceanColumn) -> ThermohalineState {
    let surface_t = column.temperatures.first().copied().unwrap_or(15.0);
    let surface_s = column.salinities.first().copied().unwrap_or(35.0);

    let mld = column
        .depths
        .iter()
        .zip(column.temperatures.iter())
        .find(|(_, &t)| (t - surface_t).abs() > 0.5)
        .map(|(&d, _)| d)
        .unwrap_or(*column.depths.last().unwrap_or(&0.0));

    let thermocline_gradient = column
        .temperatures
        .windows(2)
        .zip(column.depths.windows(2))
        .map(|(ts, ds)| {
            let dt = (ts[0] - ts[1]).abs();
            let dz = (ds[1] - ds[0]).abs().max(1e-3);
            dt / dz
        })
        .fold(0.0_f64, f64::max);

    let surface_density = 1000.0 + 0.8 * surface_s - 0.2 * (surface_t - 273.15_f64.max(0.0));

    let g = 9.81;
    let n2 = match mld > 1.0 {
        true => g * thermocline_gradient / surface_t.max(1.0),
        false => 0.0,
    };

    ThermohalineState {
        mixed_layer_depth: mld,
        thermocline_gradient,
        surface_density,
        n2_max: n2,
    }
}

pub fn enso_index(monthly_anomalies: &[f64]) -> ENSOState {
    let mean_anomaly = match monthly_anomalies.is_empty() {
        true => 0.0,
        false => {
            let n = monthly_anomalies.len().min(3);
            let recent: f64 = monthly_anomalies.iter().rev().take(n).sum::<f64>();
            recent / n as f64
        }
    };

    let phase = match mean_anomaly {
        a if a > 0.5 => ENSOPhase::ElNino,
        a if a < -0.5 => ENSOPhase::LaNina,
        _ => ENSOPhase::Neutral,
    };

    ENSOState {
        nino34_anomaly: mean_anomaly,
        phase,
    }
}

pub fn flux_balance(
    shortwave_in: f64,
    longwave_out: f64,
    sensible_out: f64,
    latent_out: f64,
    tolerance: f64,
) -> FluxBalance {
    let residual = shortwave_in - longwave_out - sensible_out - latent_out;
    FluxBalance {
        shortwave_in,
        longwave_out,
        sensible_out,
        latent_out,
        residual,
        is_balanced: residual.abs() < tolerance,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bulk_flux_warm_sst() {
        let ocean = OceanSurface {
            sst_k: 300.0, // 27°C
            salinity_psu: 35.0,
            current_speed: 0.5,
        };
        let atm = AtmSurface {
            air_temp_k: 295.0, // 22°C
            specific_humidity: 0.01,
            wind_speed: 8.0,
            pressure_pa: 101325.0,
        };
        let flux = bulk_aerodynamic_flux(&ocean, &atm);
        assert!(flux.sensible > 0.0, "Warm SST → positive sensible flux");
        assert!(flux.latent > 0.0, "Warm SST → evaporation");
    }

    #[test]
    fn test_bulk_flux_cold_sst() {
        let ocean = OceanSurface {
            sst_k: 275.0, // 2°C
            salinity_psu: 35.0,
            current_speed: 0.2,
        };
        let atm = AtmSurface {
            air_temp_k: 280.0, // 7°C
            specific_humidity: 0.005,
            wind_speed: 5.0,
            pressure_pa: 101325.0,
        };
        let flux = bulk_aerodynamic_flux(&ocean, &atm);
        assert!(
            flux.sensible < 0.0,
            "Cold SST → negative sensible flux (atmosphere → ocean)"
        );
    }

    #[test]
    fn test_bulk_flux_zero_wind() {
        let ocean = OceanSurface {
            sst_k: 300.0,
            salinity_psu: 35.0,
            current_speed: 0.0,
        };
        let atm = AtmSurface {
            air_temp_k: 290.0,
            specific_humidity: 0.01,
            wind_speed: 0.0,
            pressure_pa: 101325.0,
        };
        let flux = bulk_aerodynamic_flux(&ocean, &atm);
        assert!(flux.sensible.abs() < 1e-10, "No wind → no turbulent flux");
    }

    #[test]
    fn test_thermohaline_mld() {
        let column = OceanColumn {
            depths: vec![0.0, 10.0, 20.0, 50.0, 100.0, 200.0],
            temperatures: vec![25.0, 25.0, 24.8, 20.0, 10.0, 5.0],
            salinities: vec![35.0, 35.0, 35.1, 35.2, 35.0, 34.8],
        };
        let state = thermohaline_state(&column);
        assert!(state.mixed_layer_depth > 20.0 && state.mixed_layer_depth <= 50.0);
    }

    #[test]
    fn test_enso_el_nino() {
        let anomalies = vec![0.8, 1.0, 1.2];
        let state = enso_index(&anomalies);
        assert_eq!(state.phase, ENSOPhase::ElNino);
        assert!(state.nino34_anomaly > 0.5);
    }

    #[test]
    fn test_enso_la_nina() {
        let anomalies = vec![-0.8, -1.0, -0.9];
        let state = enso_index(&anomalies);
        assert_eq!(state.phase, ENSOPhase::LaNina);
    }

    #[test]
    fn test_enso_neutral() {
        let anomalies = vec![0.1, -0.2, 0.3];
        let state = enso_index(&anomalies);
        assert_eq!(state.phase, ENSOPhase::Neutral);
    }

    #[test]
    fn test_flux_balance_balanced() {
        let fb = flux_balance(200.0, 100.0, 50.0, 50.0, 5.0);
        assert!(fb.is_balanced);
    }

    #[test]
    fn test_flux_balance_imbalanced() {
        let fb = flux_balance(300.0, 100.0, 50.0, 50.0, 5.0);
        assert!(!fb.is_balanced);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__ocean_atmosphere.rs
