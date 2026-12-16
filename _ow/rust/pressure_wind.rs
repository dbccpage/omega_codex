// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l440_atmospheric_dynamics_sheaf__pressure_wind.rs bytes=8815 sha256=62b5c161e69b80c4965940c40318be4ad3c9639b49aec236dac6b0b931407704
//! --- yaml
//! title: atmospheric_dynamics_pressure_wind
//! file_name: pressure_wind.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Geostrophic & Gradient Wind Balance
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L440 — Atmospheric Dynamics Sheaf: Pressure-Wind Morphisms
//!
//! **Operator:** `PressureField → WindField`
//!
//! Formalizes the geostrophic wind balance, thermal wind, and ageostrophic
//! departure as sheaf morphisms on the atmospheric state manifold.
//!
//! ```text
//! (&PressureGradient, f64) →[geostrophic_wind]→ WindVector
//! (&[AtmosphericLevel]) →[thermal_wind]→ WindVector
//! (&WindVector, &WindVector) →[ageostrophic_departure]→ AgeostrophicResidual
//! ```
//!
//! ## H¹ Obstruction
//! Ageostrophic departure: ‖V_actual − V_geo‖ measures deviation from
//! balanced flow. Large departures indicate jet streaks, frontal zones,
//! or tropical dynamics where geostrophy breaks down (H¹ tear in the
//! pressure-wind balance sheaf).
//!
//! ## Tower bridges
//! ```text
//! down → L055 (Navier-Stokes — full momentum equation)
//!        L039 (Attractors — rotating fluid dynamics)
//! peer → L440/moisture_transport (moisture carried by wind)
//! up   → L441 (Weather Patterns — synoptic classification)
//!        L442 (Ocean-Atmosphere — surface wind stress)
//! ```

// ============================================================================
// Types
// ============================================================================

/// A horizontal pressure gradient at a point (Pa/m in x and y directions).
#[derive(Debug, Clone)]
pub struct PressureGradient {
    pub dp_dx: f64,
    pub dp_dy: f64,
}

/// A horizontal wind vector (m/s).
#[derive(Debug, Clone, PartialEq)]
pub struct WindVector {
    pub u: f64, // eastward component
    pub v: f64, // northward component
}

impl WindVector {
    /// Wind speed (magnitude).
    pub fn speed(&self) -> f64 {
        (self.u * self.u + self.v * self.v).sqrt()
    }
}

/// An atmospheric level with pressure, temperature, and height.
#[derive(Debug, Clone)]
pub struct AtmosphericLevel {
    pub pressure_pa: f64,
    pub temperature_k: f64,
    pub height_m: f64,
}

/// Ageostrophic departure (H¹ obstruction).
#[derive(Debug, Clone)]
pub struct AgeostrophicResidual {
    pub du: f64,
    pub dv: f64,
    pub magnitude: f64,
    pub is_obstructed: bool,
}

/// Coriolis parameter.
#[derive(Debug, Clone)]
pub struct CoriolisParam {
    pub f: f64,
}

// ============================================================================
// Morphisms
// ============================================================================

/// Compute the Coriolis parameter at a given latitude.
///
/// ```text
/// coriolis: f64 → CoriolisParam
/// ```
///
/// f = 2Ω sin(φ), where Ω = 7.2921 × 10⁻⁵ rad/s.
pub fn coriolis(lat_rad: f64) -> CoriolisParam {
    let omega = 7.2921e-5;
    CoriolisParam {
        f: 2.0 * omega * lat_rad.sin(),
    }
}

/// Geostrophic wind from pressure gradient and Coriolis parameter.
///
/// ```text
/// geostrophic_wind: (&PressureGradient, f64, f64) → WindVector
/// ```
///
/// V_g = (1/ρf) k × ∇p
/// u_g = -(1/ρf) ∂p/∂y
/// v_g = (1/ρf) ∂p/∂x
pub fn geostrophic_wind(grad: &PressureGradient, f_coriolis: f64, density: f64) -> WindVector {
    let inv_rho_f = match (density * f_coriolis).abs() > 1e-15 {
        true => 1.0 / (density * f_coriolis),
        false => 0.0,
    };
    WindVector {
        u: -inv_rho_f * grad.dp_dy,
        v: inv_rho_f * grad.dp_dx,
    }
}

/// Thermal wind between two pressure levels.
///
/// ```text
/// thermal_wind: (&AtmosphericLevel, &AtmosphericLevel, f64) → WindVector
/// ```
///
/// The thermal wind is proportional to the horizontal temperature gradient
/// between two levels, reflecting hydrostatic + geostrophic balance.
/// ΔV ∝ (R/f) × ∇T × ln(p₁/p₂)
pub fn thermal_wind(
    lower: &AtmosphericLevel,
    upper: &AtmosphericLevel,
    f_coriolis: f64,
) -> WindVector {
    let r_gas = 287.0; // J/(kg·K) for dry air
    let dt = upper.temperature_k - lower.temperature_k;
    let dz = upper.height_m - lower.height_m;
    let mean_t = (lower.temperature_k + upper.temperature_k) / 2.0;

    let factor = match (f_coriolis.abs() > 1e-15, dz.abs() > 1e-3) {
        (true, true) => r_gas / (f_coriolis * mean_t) * dt / dz,
        _ => 0.0,
    };

    // Simplified: thermal wind magnitude without explicit horizontal T gradient
    // In practice, the temperature gradient would be provided; here we use the
    // lapse rate as a proxy for thermal wind shear.
    WindVector {
        u: factor * dz * 0.001, // scaled approximation
        v: 0.0,
    }
}

/// Compute the ageostrophic departure (H¹ obstruction).
///
/// ```text
/// ageostrophic_departure: (&WindVector, &WindVector, f64) → AgeostrophicResidual
/// ```
///
/// Measures the difference between actual and geostrophic wind.
/// Large departures indicate dynamically active regions.
pub fn ageostrophic_departure(
    actual: &WindVector,
    geostrophic: &WindVector,
    threshold: f64,
) -> AgeostrophicResidual {
    let du = actual.u - geostrophic.u;
    let dv = actual.v - geostrophic.v;
    let mag = (du * du + dv * dv).sqrt();
    AgeostrophicResidual {
        du,
        dv,
        magnitude: mag,
        is_obstructed: mag > threshold,
    }
}

/// Pressure altitude from barometric formula.
///
/// ```text
/// pressure_altitude: (f64, f64, f64) → f64
/// ```
///
/// z = (T/L) × (1 − (p/p₀)^(R·L/g))
/// Simplified: standard atmosphere ISA model.
pub fn pressure_altitude(pressure_pa: f64, sea_level_pa: f64, temperature_k: f64) -> f64 {
    let lapse_rate = 0.0065; // K/m (tropospheric)
    let g = 9.80665;
    let r_gas = 287.0;
    let exponent = r_gas * lapse_rate / g;

    match pressure_pa > 0.0 {
        true => {
            let ratio = pressure_pa / sea_level_pa;
            (temperature_k / lapse_rate) * (1.0 - ratio.powf(exponent))
        }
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
    fn test_coriolis_equator() {
        let c = coriolis(0.0);
        assert!(c.f.abs() < 1e-10, "Coriolis should be zero at equator");
    }

    #[test]
    fn test_coriolis_45n() {
        let c = coriolis(std::f64::consts::FRAC_PI_4);
        // f ≈ 2 × 7.2921e-5 × sin(45°) ≈ 1.031e-4
        assert!((c.f - 1.031e-4).abs() < 1e-6);
    }

    #[test]
    fn test_geostrophic_wind_basic() {
        let grad = PressureGradient {
            dp_dx: 0.01,
            dp_dy: 0.0,
        };
        let f = 1e-4;
        let rho = 1.225;
        let wind = geostrophic_wind(&grad, f, rho);
        // v_g = (1/ρf) × dp/dx > 0
        assert!(wind.v > 0.0);
        assert!(wind.u.abs() < 1e-10);
    }

    #[test]
    fn test_geostrophic_wind_perpendicular() {
        let grad = PressureGradient {
            dp_dx: 0.0,
            dp_dy: 0.01,
        };
        let f = 1e-4;
        let rho = 1.225;
        let wind = geostrophic_wind(&grad, f, rho);
        // u_g = -(1/ρf) × dp/dy < 0
        assert!(wind.u < 0.0);
    }

    #[test]
    fn test_ageostrophic_zero() {
        let w = WindVector { u: 10.0, v: 5.0 };
        let res = ageostrophic_departure(&w, &w, 1.0);
        assert!(res.magnitude < 1e-10);
        assert!(!res.is_obstructed);
    }

    #[test]
    fn test_ageostrophic_obstructed() {
        let actual = WindVector { u: 20.0, v: 0.0 };
        let geo = WindVector { u: 10.0, v: 0.0 };
        let res = ageostrophic_departure(&actual, &geo, 5.0);
        assert!(res.is_obstructed);
        assert!((res.magnitude - 10.0).abs() < 1e-10);
    }

    #[test]
    fn test_pressure_altitude_sea_level() {
        let alt = pressure_altitude(101325.0, 101325.0, 288.15);
        assert!(
            alt.abs() < 1.0,
            "Sea-level pressure should give ~0 altitude"
        );
    }

    #[test]
    fn test_pressure_altitude_500hpa() {
        let alt = pressure_altitude(50000.0, 101325.0, 288.15);
        // 500 hPa ≈ 5500 m in standard atmosphere
        assert!(alt > 4000.0 && alt < 7000.0, "alt = {}", alt);
    }

    #[test]
    fn test_wind_speed() {
        let w = WindVector { u: 3.0, v: 4.0 };
        assert!((w.speed() - 5.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l440_atmospheric_dynamics_sheaf__pressure_wind.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__pressure_wind.rs bytes=4879 sha256=18593a78cf3f35d5105ded5a5af9bc3de49966352bb442ae83216ced13c52575


#[derive(Debug, Clone)]
pub struct PressureGradient {
    pub dp_dx: f64,
    pub dp_dy: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct WindVector {
    pub u: f64, // eastward component
    pub v: f64, // northward component
}

impl WindVector {
    pub fn speed(&self) -> f64 {
        (self.u * self.u + self.v * self.v).sqrt()
    }
}

#[derive(Debug, Clone)]
pub struct AtmosphericLevel {
    pub pressure_pa: f64,
    pub temperature_k: f64,
    pub height_m: f64,
}

#[derive(Debug, Clone)]
pub struct AgeostrophicResidual {
    pub du: f64,
    pub dv: f64,
    pub magnitude: f64,
    pub is_obstructed: bool,
}

#[derive(Debug, Clone)]
pub struct CoriolisParam {
    pub f: f64,
}

pub fn coriolis(lat_rad: f64) -> CoriolisParam {
    let omega = 7.2921e-5;
    CoriolisParam {
        f: 2.0 * omega * lat_rad.sin(),
    }
}

pub fn geostrophic_wind(grad: &PressureGradient, f_coriolis: f64, density: f64) -> WindVector {
    let inv_rho_f = match (density * f_coriolis).abs() > 1e-15 {
        true => 1.0 / (density * f_coriolis),
        false => 0.0,
    };
    WindVector {
        u: -inv_rho_f * grad.dp_dy,
        v: inv_rho_f * grad.dp_dx,
    }
}

pub fn thermal_wind(
    lower: &AtmosphericLevel,
    upper: &AtmosphericLevel,
    f_coriolis: f64,
) -> WindVector {
    let r_gas = 287.0; // J/(kg·K) for dry air
    let dt = upper.temperature_k - lower.temperature_k;
    let dz = upper.height_m - lower.height_m;
    let mean_t = (lower.temperature_k + upper.temperature_k) / 2.0;

    let factor = match (f_coriolis.abs() > 1e-15, dz.abs() > 1e-3) {
        (true, true) => r_gas / (f_coriolis * mean_t) * dt / dz,
        _ => 0.0,
    };

    WindVector {
        u: factor * dz * 0.001, // scaled approximation
        v: 0.0,
    }
}

pub fn ageostrophic_departure(
    actual: &WindVector,
    geostrophic: &WindVector,
    threshold: f64,
) -> AgeostrophicResidual {
    let du = actual.u - geostrophic.u;
    let dv = actual.v - geostrophic.v;
    let mag = (du * du + dv * dv).sqrt();
    AgeostrophicResidual {
        du,
        dv,
        magnitude: mag,
        is_obstructed: mag > threshold,
    }
}

pub fn pressure_altitude(pressure_pa: f64, sea_level_pa: f64, temperature_k: f64) -> f64 {
    let lapse_rate = 0.0065; // K/m (tropospheric)
    let g = 9.80665;
    let r_gas = 287.0;
    let exponent = r_gas * lapse_rate / g;

    match pressure_pa > 0.0 {
        true => {
            let ratio = pressure_pa / sea_level_pa;
            (temperature_k / lapse_rate) * (1.0 - ratio.powf(exponent))
        }
        false => 0.0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_coriolis_equator() {
        let c = coriolis(0.0);
        assert!(c.f.abs() < 1e-10, "Coriolis should be zero at equator");
    }

    #[test]
    fn test_coriolis_45n() {
        let c = coriolis(std::f64::consts::FRAC_PI_4);
        assert!((c.f - 1.031e-4).abs() < 1e-6);
    }

    #[test]
    fn test_geostrophic_wind_basic() {
        let grad = PressureGradient {
            dp_dx: 0.01,
            dp_dy: 0.0,
        };
        let f = 1e-4;
        let rho = 1.225;
        let wind = geostrophic_wind(&grad, f, rho);
        assert!(wind.v > 0.0);
        assert!(wind.u.abs() < 1e-10);
    }

    #[test]
    fn test_geostrophic_wind_perpendicular() {
        let grad = PressureGradient {
            dp_dx: 0.0,
            dp_dy: 0.01,
        };
        let f = 1e-4;
        let rho = 1.225;
        let wind = geostrophic_wind(&grad, f, rho);
        assert!(wind.u < 0.0);
    }

    #[test]
    fn test_ageostrophic_zero() {
        let w = WindVector { u: 10.0, v: 5.0 };
        let res = ageostrophic_departure(&w, &w, 1.0);
        assert!(res.magnitude < 1e-10);
        assert!(!res.is_obstructed);
    }

    #[test]
    fn test_ageostrophic_obstructed() {
        let actual = WindVector { u: 20.0, v: 0.0 };
        let geo = WindVector { u: 10.0, v: 0.0 };
        let res = ageostrophic_departure(&actual, &geo, 5.0);
        assert!(res.is_obstructed);
        assert!((res.magnitude - 10.0).abs() < 1e-10);
    }

    #[test]
    fn test_pressure_altitude_sea_level() {
        let alt = pressure_altitude(101325.0, 101325.0, 288.15);
        assert!(
            alt.abs() < 1.0,
            "Sea-level pressure should give ~0 altitude"
        );
    }

    #[test]
    fn test_pressure_altitude_500hpa() {
        let alt = pressure_altitude(50000.0, 101325.0, 288.15);
        assert!(alt > 4000.0 && alt < 7000.0, "alt = {}", alt);
    }

    #[test]
    fn test_wind_speed() {
        let w = WindVector { u: 3.0, v: 4.0 };
        assert!((w.speed() - 5.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__pressure_wind.rs
