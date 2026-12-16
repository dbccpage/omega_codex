// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l437_geographic_surface_morphisms__cartographic_projection.rs bytes=8656 sha256=4c4e24f7e5efec6b8cd52d1dc3670a6a66e5c7439b8b9e0b1a1ad7f485f0f7e2
//! --- yaml
//! title: cartographic_projection
//! file_name: cartographic_projection.rs
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Map Projection Morphisms
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L437 — Geographic Surface Morphisms: Cartographic Projections
//!
//! **Operator:** `GeodeticCoord → ProjectedCoord`
//!
//! Implements map projections as morphisms from the ellipsoidal manifold (L444)
//! to the Euclidean plane, with Tissot indicatrix distortion analysis.
//!
//! ```text
//! GeodeticCoord →[mercator_project]→ ProjectedCoord
//! GeodeticCoord →[lambert_project]→ ProjectedCoord
//! GeodeticCoord →[tissot_indicatrix]→ TissotEllipse
//! ```
//!
//! ## H¹ Obstruction
//! Tissot angular distortion ω > 0 indicates the projection is not conformal
//! at that point (section tear in the angle-preserving sheaf).
//!
//! ## Tower bridges
//! ```text
//! down → L444 (Coordinate Manifold — source ellipsoid)
//! peer → L437/terrain_morse (surface analysis on projected data)
//! up   → L445 (Geostatistics — interpolation on projected grids)
//! ```

use std::f64::consts::PI;

// ============================================================================
// Types
// ============================================================================

/// A projected 2D coordinate (easting, northing in metres).
#[derive(Debug, Clone, PartialEq)]
pub struct ProjectedCoord {
    pub easting: f64,
    pub northing: f64,
}

/// Tissot indicatrix ellipse at a specific geographic location.
#[derive(Debug, Clone)]
pub struct TissotEllipse {
    /// Scale factor along meridian (h).
    pub h: f64,
    /// Scale factor along parallel (k).
    pub k: f64,
    /// Angular distortion (ω) in radians.
    pub omega_rad: f64,
    /// Areal scale factor (h × k × sin θ').
    pub areal_scale: f64,
}

/// Projection distortion summary for a set of points.
#[derive(Debug, Clone)]
pub struct DistortionSummary {
    pub max_angular_distortion_rad: f64,
    pub max_areal_scale: f64,
    pub min_areal_scale: f64,
    pub mean_areal_scale: f64,
}

// ============================================================================
// Morphisms
// ============================================================================

/// Standard Mercator projection.
///
/// ```text
/// mercator_project: (f64, f64) → ProjectedCoord
/// ```
///
/// x = R · λ
/// y = R · ln(tan(π/4 + φ/2))
///
/// Conformal (ω = 0) but areal distortion grows as sec²(φ).
pub fn mercator_project(lat_rad: f64, lon_rad: f64, radius: f64) -> ProjectedCoord {
    let easting = radius * lon_rad;
    let northing = radius * (PI / 4.0 + lat_rad / 2.0).tan().ln();
    ProjectedCoord { easting, northing }
}

/// Inverse Mercator projection.
///
/// ```text
/// mercator_inverse: (&ProjectedCoord, f64) → (f64, f64)
/// ```
pub fn mercator_inverse(coord: &ProjectedCoord, radius: f64) -> (f64, f64) {
    let lon = coord.easting / radius;
    let lat = 2.0 * (coord.northing / radius).exp().atan() - PI / 2.0;
    (lat, lon)
}

/// Lambert Conformal Conic projection (single standard parallel).
///
/// ```text
/// lambert_project: (f64, f64, f64, f64) → ProjectedCoord
/// ```
///
/// Parameters: lat, lon (radians), standard parallel φ₁ (radians), radius.
pub fn lambert_project(
    lat_rad: f64,
    lon_rad: f64,
    std_parallel_rad: f64,
    radius: f64,
) -> ProjectedCoord {
    let n = std_parallel_rad.sin();
    let f_val =
        (PI / 4.0 + std_parallel_rad / 2.0).tan().powf(n) / (std_parallel_rad.cos() + 1e-30);
    let rho_0 = radius * f_val / n;

    let t = (PI / 4.0 + lat_rad / 2.0).tan().powf(n);
    let rho = match t.abs() > 1e-30 {
        true => radius * f_val / (t + 1e-30),
        false => rho_0,
    };

    let theta = n * lon_rad;
    ProjectedCoord {
        easting: rho * theta.sin(),
        northing: rho_0 - rho * theta.cos(),
    }
}

/// Compute Tissot indicatrix for the Mercator projection at a given latitude.
///
/// ```text
/// tissot_mercator: f64 → TissotEllipse
/// ```
///
/// For Mercator: h = k = sec(φ), ω = 0 (conformal).
pub fn tissot_mercator(lat_rad: f64) -> TissotEllipse {
    let sec_phi = 1.0 / lat_rad.cos();
    let h = sec_phi.abs();
    let k = sec_phi.abs();
    TissotEllipse {
        h,
        k,
        omega_rad: 0.0,
        areal_scale: h * k,
    }
}

/// Compute Tissot indicatrix for a generic equal-area projection.
///
/// ```text
/// tissot_equal_area: (f64, f64) → TissotEllipse
/// ```
///
/// For equal-area projections: h × k = 1 but ω > 0 (not conformal).
/// h = sec(φ) along meridian for cylindrical equal-area.
pub fn tissot_equal_area(lat_rad: f64) -> TissotEllipse {
    let h = 1.0 / lat_rad.cos().abs().max(1e-10);
    let k = 1.0 / h; // ensures h * k = 1
    let omega = ((h - k) / (h + k)).abs().asin() * 2.0;
    TissotEllipse {
        h,
        k,
        omega_rad: omega,
        areal_scale: 1.0,
    }
}

/// Summarize distortion across a set of Tissot ellipses.
///
/// ```text
/// distortion_summary: &[TissotEllipse] → DistortionSummary
/// ```
pub fn distortion_summary(ellipses: &[TissotEllipse]) -> DistortionSummary {
    let max_omega = ellipses.iter().map(|e| e.omega_rad).fold(0.0_f64, f64::max);
    let max_areal = ellipses
        .iter()
        .map(|e| e.areal_scale)
        .fold(0.0_f64, f64::max);
    let min_areal = ellipses
        .iter()
        .map(|e| e.areal_scale)
        .fold(f64::INFINITY, f64::min);
    let mean_areal = match ellipses.is_empty() {
        true => 1.0,
        false => ellipses.iter().map(|e| e.areal_scale).sum::<f64>() / ellipses.len() as f64,
    };

    DistortionSummary {
        max_angular_distortion_rad: max_omega,
        max_areal_scale: max_areal,
        min_areal_scale: min_areal,
        mean_areal_scale: mean_areal,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    const R: f64 = 6_371_000.0; // Mean Earth radius in metres

    #[test]
    fn test_mercator_equator() {
        let p = mercator_project(0.0, 0.0, R);
        assert!(p.easting.abs() < 1e-6);
        assert!(p.northing.abs() < 1e-6);
    }

    #[test]
    fn test_mercator_roundtrip() {
        let lat = 0.7; // ~40°
        let lon = -1.3;
        let p = mercator_project(lat, lon, R);
        let (lat2, lon2) = mercator_inverse(&p, R);
        assert!((lat2 - lat).abs() < 1e-10);
        assert!((lon2 - lon).abs() < 1e-10);
    }

    #[test]
    fn test_mercator_northing_increases_with_latitude() {
        let p1 = mercator_project(0.5, 0.0, R);
        let p2 = mercator_project(0.8, 0.0, R);
        assert!(p2.northing > p1.northing);
    }

    #[test]
    fn test_lambert_origin() {
        let p = lambert_project(0.7, 0.0, 0.7, R);
        // At standard parallel with zero longitude, northing should be near zero
        assert!(p.easting.abs() < 1e-3);
    }

    #[test]
    fn test_tissot_mercator_conformal() {
        let t = tissot_mercator(0.5);
        assert!(t.omega_rad.abs() < 1e-10, "Mercator should be conformal");
        assert!((t.h - t.k).abs() < 1e-10);
    }

    #[test]
    fn test_tissot_mercator_pole_distortion() {
        let t = tissot_mercator(1.4); // ~80°
        assert!(
            t.areal_scale > 10.0,
            "High latitude should have large areal distortion"
        );
    }

    #[test]
    fn test_tissot_equal_area_unit() {
        let t = tissot_equal_area(0.5);
        assert!(
            (t.areal_scale - 1.0).abs() < 1e-10,
            "Equal-area must have areal_scale = 1"
        );
    }

    #[test]
    fn test_tissot_equal_area_has_angular_distortion() {
        let t = tissot_equal_area(1.0);
        assert!(
            t.omega_rad > 0.0,
            "Equal-area at high lat should have angular distortion"
        );
    }

    #[test]
    fn test_distortion_summary() {
        let ellipses: Vec<TissotEllipse> =
            (0..10).map(|i| tissot_mercator(i as f64 * 0.1)).collect();
        let summary = distortion_summary(&ellipses);
        assert!(summary.max_areal_scale >= summary.min_areal_scale);
        assert!(summary.max_angular_distortion_rad.abs() < 1e-10); // Mercator is conformal
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l437_geographic_surface_morphisms__cartographic_projection.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__cartographic_projection.rs bytes=5276 sha256=d1743bf4135558326ec122def697508c8a7b00a67f90b2996463b35d0041d281

use std::f64::consts::PI;

#[derive(Debug, Clone, PartialEq)]
pub struct ProjectedCoord {
    pub easting: f64,
    pub northing: f64,
}

#[derive(Debug, Clone)]
pub struct TissotEllipse {
    pub h: f64,
    pub k: f64,
    pub omega_rad: f64,
    pub areal_scale: f64,
}

#[derive(Debug, Clone)]
pub struct DistortionSummary {
    pub max_angular_distortion_rad: f64,
    pub max_areal_scale: f64,
    pub min_areal_scale: f64,
    pub mean_areal_scale: f64,
}

pub fn mercator_project(lat_rad: f64, lon_rad: f64, radius: f64) -> ProjectedCoord {
    let easting = radius * lon_rad;
    let northing = radius * (PI / 4.0 + lat_rad / 2.0).tan().ln();
    ProjectedCoord { easting, northing }
}

pub fn mercator_inverse(coord: &ProjectedCoord, radius: f64) -> (f64, f64) {
    let lon = coord.easting / radius;
    let lat = 2.0 * (coord.northing / radius).exp().atan() - PI / 2.0;
    (lat, lon)
}

pub fn lambert_project(
    lat_rad: f64,
    lon_rad: f64,
    std_parallel_rad: f64,
    radius: f64,
) -> ProjectedCoord {
    let n = std_parallel_rad.sin();
    let f_val =
        (PI / 4.0 + std_parallel_rad / 2.0).tan().powf(n) / (std_parallel_rad.cos() + 1e-30);
    let rho_0 = radius * f_val / n;

    let t = (PI / 4.0 + lat_rad / 2.0).tan().powf(n);
    let rho = match t.abs() > 1e-30 {
        true => radius * f_val / (t + 1e-30),
        false => rho_0,
    };

    let theta = n * lon_rad;
    ProjectedCoord {
        easting: rho * theta.sin(),
        northing: rho_0 - rho * theta.cos(),
    }
}

pub fn tissot_mercator(lat_rad: f64) -> TissotEllipse {
    let sec_phi = 1.0 / lat_rad.cos();
    let h = sec_phi.abs();
    let k = sec_phi.abs();
    TissotEllipse {
        h,
        k,
        omega_rad: 0.0,
        areal_scale: h * k,
    }
}

pub fn tissot_equal_area(lat_rad: f64) -> TissotEllipse {
    let h = 1.0 / lat_rad.cos().abs().max(1e-10);
    let k = 1.0 / h; // ensures h * k = 1
    let omega = ((h - k) / (h + k)).abs().asin() * 2.0;
    TissotEllipse {
        h,
        k,
        omega_rad: omega,
        areal_scale: 1.0,
    }
}

pub fn distortion_summary(ellipses: &[TissotEllipse]) -> DistortionSummary {
    let max_omega = ellipses.iter().map(|e| e.omega_rad).fold(0.0_f64, f64::max);
    let max_areal = ellipses
        .iter()
        .map(|e| e.areal_scale)
        .fold(0.0_f64, f64::max);
    let min_areal = ellipses
        .iter()
        .map(|e| e.areal_scale)
        .fold(f64::INFINITY, f64::min);
    let mean_areal = match ellipses.is_empty() {
        true => 1.0,
        false => ellipses.iter().map(|e| e.areal_scale).sum::<f64>() / ellipses.len() as f64,
    };

    DistortionSummary {
        max_angular_distortion_rad: max_omega,
        max_areal_scale: max_areal,
        min_areal_scale: min_areal,
        mean_areal_scale: mean_areal,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const R: f64 = 6_371_000.0; // Mean Earth radius in metres

    #[test]
    fn test_mercator_equator() {
        let p = mercator_project(0.0, 0.0, R);
        assert!(p.easting.abs() < 1e-6);
        assert!(p.northing.abs() < 1e-6);
    }

    #[test]
    fn test_mercator_roundtrip() {
        let lat = 0.7; // ~40°
        let lon = -1.3;
        let p = mercator_project(lat, lon, R);
        let (lat2, lon2) = mercator_inverse(&p, R);
        assert!((lat2 - lat).abs() < 1e-10);
        assert!((lon2 - lon).abs() < 1e-10);
    }

    #[test]
    fn test_mercator_northing_increases_with_latitude() {
        let p1 = mercator_project(0.5, 0.0, R);
        let p2 = mercator_project(0.8, 0.0, R);
        assert!(p2.northing > p1.northing);
    }

    #[test]
    fn test_lambert_origin() {
        let p = lambert_project(0.7, 0.0, 0.7, R);
        assert!(p.easting.abs() < 1e-3);
    }

    #[test]
    fn test_tissot_mercator_conformal() {
        let t = tissot_mercator(0.5);
        assert!(t.omega_rad.abs() < 1e-10, "Mercator should be conformal");
        assert!((t.h - t.k).abs() < 1e-10);
    }

    #[test]
    fn test_tissot_mercator_pole_distortion() {
        let t = tissot_mercator(1.4); // ~80°
        assert!(
            t.areal_scale > 10.0,
            "High latitude should have large areal distortion"
        );
    }

    #[test]
    fn test_tissot_equal_area_unit() {
        let t = tissot_equal_area(0.5);
        assert!(
            (t.areal_scale - 1.0).abs() < 1e-10,
            "Equal-area must have areal_scale = 1"
        );
    }

    #[test]
    fn test_tissot_equal_area_has_angular_distortion() {
        let t = tissot_equal_area(1.0);
        assert!(
            t.omega_rad > 0.0,
            "Equal-area at high lat should have angular distortion"
        );
    }

    #[test]
    fn test_distortion_summary() {
        let ellipses: Vec<TissotEllipse> =
            (0..10).map(|i| tissot_mercator(i as f64 * 0.1)).collect();
        let summary = distortion_summary(&ellipses);
        assert!(summary.max_areal_scale >= summary.min_areal_scale);
        assert!(summary.max_angular_distortion_rad.abs() < 1e-10); // Mercator is conformal
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__cartographic_projection.rs
