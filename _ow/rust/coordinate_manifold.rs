// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l444_geographic_coordinate_manifold__coordinate_manifold.rs bytes=15776 sha256=131f56f002eca13209282aa8b05873866f69dfaba0a77ed489f38bbf0d6b9a13
//! --- yaml
//! title: geographic_coordinate_manifold
//! file_name: coordinate_manifold.rs
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Geodetic Coordinate Geometry
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L444 — Geographic Coordinate Manifold
//!
//! **Operator:** `GeodeticCoord → ECEF → GeodesicArc`
//!
//! Formalizes the WGS-84 ellipsoid as a Riemannian 2-manifold, with morphisms
//! for coordinate conversions (geodetic ↔ ECEF), geodesic computation (Vincenty),
//! and datum transforms via Helmert 7-parameter similarity.
//!
//! ```text
//! GeodeticCoord →[geodetic_to_ecef]→ EcefPoint
//! (GeodeticCoord, GeodeticCoord) →[vincenty_geodesic]→ GeodesicArc
//! EcefPoint →[datum_transform]→ EcefPoint
//! ```
//!
//! ## H¹ Obstruction
//! Datum transform residual: nonzero ‖T(p) − p_expected‖ indicates the
//! 7-parameter model cannot absorb local geoid undulation (H¹ tear in the
//! datum compatibility sheaf).
//!
//! ## Tower bridges
//! ```text
//! down → L021 (Point-Set Topology — manifold charts, atlas)
//! up   → L437 (Geographic Surface Morphisms — elevation over coordinates)
//!        L445 (Geostatistics — spatial interpolation on the manifold)
//! ```

use std::f64::consts::PI;

// ============================================================================
// Types
// ============================================================================

/// WGS-84 ellipsoid constants.
pub struct Wgs84;

impl Wgs84 {
    /// Semi-major axis (equatorial radius) in metres.
    pub const A: f64 = 6_378_137.0;
    /// Flattening.
    pub const F: f64 = 1.0 / 298.257_223_563;
    /// Semi-minor axis.
    pub const B: f64 = Self::A * (1.0 - Self::F);
    /// First eccentricity squared.
    pub const E2: f64 = 2.0 * Self::F - Self::F * Self::F;
}

/// Geodetic coordinates (latitude, longitude in radians; height in metres above ellipsoid).
#[derive(Debug, Clone, PartialEq)]
pub struct GeodeticCoord {
    pub lat_rad: f64,
    pub lon_rad: f64,
    pub height_m: f64,
}

/// Earth-Centred Earth-Fixed Cartesian coordinates (metres).
#[derive(Debug, Clone, PartialEq)]
pub struct EcefPoint {
    pub x: f64,
    pub y: f64,
    pub z: f64,
}

/// Result of a geodesic computation between two points on the ellipsoid.
#[derive(Debug, Clone)]
pub struct GeodesicArc {
    /// Distance in metres along the ellipsoid surface.
    pub distance_m: f64,
    /// Forward azimuth at the start point (radians, clockwise from north).
    pub azimuth_start_rad: f64,
    /// Forward azimuth at the end point (radians).
    pub azimuth_end_rad: f64,
    /// Number of iterations used by Vincenty.
    pub iterations: usize,
}

/// 7-parameter Helmert datum transformation.
#[derive(Debug, Clone)]
pub struct HelmertParams {
    /// Translation vector (metres).
    pub tx: f64,
    pub ty: f64,
    pub tz: f64,
    /// Rotation angles (radians, typically micro-radians in practice).
    pub rx: f64,
    pub ry: f64,
    pub rz: f64,
    /// Scale factor (1 + ppm × 1e-6).
    pub scale: f64,
}

/// Tissot indicatrix at a point: measures local distortion of a map projection.
#[derive(Debug, Clone)]
pub struct TissotIndicatrix {
    /// Semi-major axis of the distortion ellipse.
    pub a: f64,
    /// Semi-minor axis of the distortion ellipse.
    pub b: f64,
    /// Angular distortion (max deviation from conformality) in radians.
    pub omega: f64,
    /// Areal distortion factor (a * b).
    pub areal_scale: f64,
}

/// Datum transform residual (H¹ obstruction).
#[derive(Debug, Clone)]
pub struct DatumResidual {
    pub residual_m: f64,
    pub is_obstructed: bool,
}

// ============================================================================
// Morphisms
// ============================================================================

/// Convert geodetic coordinates to ECEF.
///
/// ```text
/// geodetic_to_ecef: GeodeticCoord → EcefPoint
/// ```
///
/// Uses the standard WGS-84 ellipsoid parametric equations.
/// N(φ) = a / √(1 − e²sin²φ) is the prime vertical radius of curvature.
pub fn geodetic_to_ecef(coord: &GeodeticCoord) -> EcefPoint {
    let sin_lat = coord.lat_rad.sin();
    let cos_lat = coord.lat_rad.cos();
    let sin_lon = coord.lon_rad.sin();
    let cos_lon = coord.lon_rad.cos();

    let n = Wgs84::A / (1.0 - Wgs84::E2 * sin_lat * sin_lat).sqrt();

    EcefPoint {
        x: (n + coord.height_m) * cos_lat * cos_lon,
        y: (n + coord.height_m) * cos_lat * sin_lon,
        z: (n * (1.0 - Wgs84::E2) + coord.height_m) * sin_lat,
    }
}

/// Convert ECEF back to geodetic coordinates (Bowring iterative method).
///
/// ```text
/// ecef_to_geodetic: EcefPoint → GeodeticCoord
/// ```
pub fn ecef_to_geodetic(p: &EcefPoint) -> GeodeticCoord {
    let lon = p.y.atan2(p.x);
    let rho = (p.x * p.x + p.y * p.y).sqrt();

    // Initial estimate using parametric latitude
    let beta = (p.z / ((1.0 - Wgs84::F) * rho + 1e-30)).atan();
    let lat = (0..5).fold(beta, |_prev, _| {
        let sin_b = beta.sin();
        let cos_b = beta.cos();
        let num = p.z + Wgs84::E2 * Wgs84::A * Wgs84::A / Wgs84::B * sin_b * sin_b * sin_b;
        let den = rho - Wgs84::E2 * Wgs84::A * cos_b * cos_b * cos_b;
        num.atan2(den)
    });

    let sin_lat = lat.sin();
    let n = Wgs84::A / (1.0 - Wgs84::E2 * sin_lat * sin_lat).sqrt();
    let cos_lat = lat.cos();
    let height = match cos_lat.abs() > 1e-10 {
        true => rho / cos_lat - n,
        false => p.z.abs() / sin_lat.abs() - n * (1.0 - Wgs84::E2),
    };

    GeodeticCoord {
        lat_rad: lat,
        lon_rad: lon,
        height_m: height,
    }
}

/// Vincenty inverse geodesic: compute distance and azimuths between two points.
///
/// ```text
/// vincenty_geodesic: (&GeodeticCoord, &GeodeticCoord) → GeodesicArc
/// ```
///
/// Iteratively solves the inverse geodesic problem on the WGS-84 ellipsoid.
/// Convergence typically within 3-5 iterations for non-antipodal points.
pub fn vincenty_geodesic(p1: &GeodeticCoord, p2: &GeodeticCoord) -> GeodesicArc {
    let u1 = ((1.0 - Wgs84::F) * p1.lat_rad.tan()).atan();
    let u2 = ((1.0 - Wgs84::F) * p2.lat_rad.tan()).atan();
    let l = p2.lon_rad - p1.lon_rad;

    let sin_u1 = u1.sin();
    let cos_u1 = u1.cos();
    let sin_u2 = u2.sin();
    let cos_u2 = u2.cos();

    let max_iter = 200;

    // Iterative solution using fold over a range
    let (lambda, sin_sigma, cos_sigma, sigma, sin_alpha, cos2_alpha, cos_2sigma_m, iters) =
        (0..max_iter).fold(
            (
                l, 0.0_f64, 0.0_f64, 0.0_f64, 0.0_f64, 0.0_f64, 0.0_f64, 0_usize,
            ),
            |(lam, _ss, _cs, _sig, _sa, _ca, _c2m, it), _| {
                let sin_lam = lam.sin();
                let cos_lam = lam.cos();

                let ss = ((cos_u2 * sin_lam).powi(2)
                    + (cos_u1 * sin_u2 - sin_u1 * cos_u2 * cos_lam).powi(2))
                .sqrt();

                let cs = sin_u1 * sin_u2 + cos_u1 * cos_u2 * cos_lam;
                let sig = ss.atan2(cs);

                let sa = match ss.abs() > 1e-15 {
                    true => cos_u1 * cos_u2 * sin_lam / ss,
                    false => 0.0,
                };
                let ca = 1.0 - sa * sa;

                let c2m = match ca.abs() > 1e-15 {
                    true => cs - 2.0 * sin_u1 * sin_u2 / ca,
                    false => 0.0,
                };

                let c = Wgs84::F / 16.0 * ca * (4.0 + Wgs84::F * (4.0 - 3.0 * ca));
                let lam_new = l
                    + (1.0 - c)
                        * Wgs84::F
                        * sa
                        * (sig + c * ss * (c2m + c * cs * (-1.0 + 2.0 * c2m * c2m)));

                match (lam_new - lam).abs() < 1e-12 {
                    true => (lam_new, ss, cs, sig, sa, ca, c2m, it + 1),
                    false => (lam_new, ss, cs, sig, sa, ca, c2m, it + 1),
                }
            },
        );

    let u_sq = cos2_alpha * (Wgs84::A * Wgs84::A - Wgs84::B * Wgs84::B) / (Wgs84::B * Wgs84::B);
    let big_a = 1.0 + u_sq / 16384.0 * (4096.0 + u_sq * (-768.0 + u_sq * (320.0 - 175.0 * u_sq)));
    let big_b = u_sq / 1024.0 * (256.0 + u_sq * (-128.0 + u_sq * (74.0 - 47.0 * u_sq)));

    let delta_sigma = big_b
        * sin_sigma
        * (cos_2sigma_m
            + big_b / 4.0
                * (cos_sigma * (-1.0 + 2.0 * cos_2sigma_m * cos_2sigma_m)
                    - big_b / 6.0
                        * cos_2sigma_m
                        * (-3.0 + 4.0 * sin_sigma * sin_sigma)
                        * (-3.0 + 4.0 * cos_2sigma_m * cos_2sigma_m)));

    let distance = Wgs84::B * big_a * (sigma - delta_sigma);

    let sin_lam = lambda.sin();
    let cos_lam = lambda.cos();

    let az1 = (cos_u2 * sin_lam).atan2(cos_u1 * sin_u2 - sin_u1 * cos_u2 * cos_lam);
    let az2 = (cos_u1 * sin_lam).atan2(-sin_u1 * cos_u2 + cos_u1 * sin_u2 * cos_lam);

    GeodesicArc {
        distance_m: distance,
        azimuth_start_rad: az1,
        azimuth_end_rad: az2,
        iterations: iters,
    }
}

/// Apply a 7-parameter Helmert datum transformation to an ECEF point.
///
/// ```text
/// datum_transform: (&EcefPoint, &HelmertParams) → EcefPoint
/// ```
///
/// The Helmert transform is a similarity transformation (rotation + translation + scale):
/// p' = T + (1 + s) · R · p
/// where R is the small-angle rotation matrix.
pub fn datum_transform(p: &EcefPoint, params: &HelmertParams) -> EcefPoint {
    let s = params.scale;
    EcefPoint {
        x: params.tx + s * (p.x - params.rz * p.y + params.ry * p.z),
        y: params.ty + s * (params.rz * p.x + p.y - params.rx * p.z),
        z: params.tz + s * (-params.ry * p.x + params.rx * p.y + p.z),
    }
}

/// Compute the datum transform residual (H¹ obstruction).
///
/// ```text
/// datum_residual: (&EcefPoint, &EcefPoint) → DatumResidual
/// ```
///
/// A nonzero residual above tolerance indicates the 7-parameter model
/// cannot capture local geoid variations — a section tear in the datum sheaf.
pub fn datum_residual(
    transformed: &EcefPoint,
    expected: &EcefPoint,
    tolerance_m: f64,
) -> DatumResidual {
    let dx = transformed.x - expected.x;
    let dy = transformed.y - expected.y;
    let dz = transformed.z - expected.z;
    let residual = (dx * dx + dy * dy + dz * dz).sqrt();
    DatumResidual {
        residual_m: residual,
        is_obstructed: residual > tolerance_m,
    }
}

/// Compute the Tissot indicatrix at a point for the Mercator projection.
///
/// ```text
/// tissot_indicatrix_mercator: &GeodeticCoord → TissotIndicatrix
/// ```
///
/// For the standard Mercator projection, h = k = sec(φ), ω = 0 (conformal).
/// The areal scale is sec²(φ) — diverges at the poles (H¹ tear at ±90°).
pub fn tissot_indicatrix_mercator(coord: &GeodeticCoord) -> TissotIndicatrix {
    let sec_lat = 1.0 / coord.lat_rad.cos();
    let h = sec_lat.abs();
    let k = sec_lat.abs();
    TissotIndicatrix {
        a: h,
        b: k,
        omega: 0.0, // Mercator is conformal
        areal_scale: h * k,
    }
}

/// Degrees to radians helper.
pub fn deg_to_rad(deg: f64) -> f64 {
    deg * PI / 180.0
}

/// Radians to degrees helper.
pub fn rad_to_deg(rad: f64) -> f64 {
    rad * 180.0 / PI
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn london() -> GeodeticCoord {
        GeodeticCoord {
            lat_rad: deg_to_rad(51.5074),
            lon_rad: deg_to_rad(-0.1278),
            height_m: 11.0,
        }
    }

    fn new_york() -> GeodeticCoord {
        GeodeticCoord {
            lat_rad: deg_to_rad(40.7128),
            lon_rad: deg_to_rad(-74.0060),
            height_m: 10.0,
        }
    }

    #[test]
    fn test_geodetic_to_ecef_equator() {
        let origin = GeodeticCoord {
            lat_rad: 0.0,
            lon_rad: 0.0,
            height_m: 0.0,
        };
        let ecef = geodetic_to_ecef(&origin);
        // At equator/prime meridian, x ≈ a, y ≈ 0, z ≈ 0
        assert!((ecef.x - Wgs84::A).abs() < 1.0);
        assert!(ecef.y.abs() < 1.0);
        assert!(ecef.z.abs() < 1.0);
    }

    #[test]
    fn test_geodetic_ecef_roundtrip() {
        let original = london();
        let ecef = geodetic_to_ecef(&original);
        let recovered = ecef_to_geodetic(&ecef);
        assert!((recovered.lat_rad - original.lat_rad).abs() < 1e-6);
        assert!((recovered.lon_rad - original.lon_rad).abs() < 1e-6);
        assert!((recovered.height_m - original.height_m).abs() < 10.0);
    }

    #[test]
    fn test_vincenty_london_new_york() {
        let arc = vincenty_geodesic(&london(), &new_york());
        // Great-circle distance London-NYC ≈ 5,570 km
        let dist_km = arc.distance_m / 1000.0;
        assert!(
            dist_km > 5400.0 && dist_km < 5700.0,
            "distance = {} km",
            dist_km
        );
    }

    #[test]
    fn test_vincenty_zero_distance() {
        let p = london();
        let arc = vincenty_geodesic(&p, &p);
        assert!(arc.distance_m.abs() < 1.0);
    }

    #[test]
    fn test_datum_transform_identity() {
        let identity = HelmertParams {
            tx: 0.0,
            ty: 0.0,
            tz: 0.0,
            rx: 0.0,
            ry: 0.0,
            rz: 0.0,
            scale: 1.0,
        };
        let p = geodetic_to_ecef(&london());
        let q = datum_transform(&p, &identity);
        assert!((q.x - p.x).abs() < 1e-6);
        assert!((q.y - p.y).abs() < 1e-6);
        assert!((q.z - p.z).abs() < 1e-6);
    }

    #[test]
    fn test_datum_residual_zero() {
        let p = EcefPoint {
            x: 100.0,
            y: 200.0,
            z: 300.0,
        };
        let r = datum_residual(&p, &p, 1.0);
        assert!(r.residual_m < 1e-10);
        assert!(!r.is_obstructed);
    }

    #[test]
    fn test_datum_residual_obstructed() {
        let p = EcefPoint {
            x: 100.0,
            y: 200.0,
            z: 300.0,
        };
        let q = EcefPoint {
            x: 110.0,
            y: 200.0,
            z: 300.0,
        };
        let r = datum_residual(&p, &q, 5.0);
        assert!(r.is_obstructed);
        assert!((r.residual_m - 10.0).abs() < 1e-10);
    }

    #[test]
    fn test_tissot_mercator_equator() {
        let equator = GeodeticCoord {
            lat_rad: 0.0,
            lon_rad: 0.0,
            height_m: 0.0,
        };
        let t = tissot_indicatrix_mercator(&equator);
        assert!((t.a - 1.0).abs() < 1e-10);
        assert!((t.b - 1.0).abs() < 1e-10);
        assert!(t.omega.abs() < 1e-10);
    }

    #[test]
    fn test_tissot_mercator_high_latitude() {
        let arctic = GeodeticCoord {
            lat_rad: deg_to_rad(80.0),
            lon_rad: 0.0,
            height_m: 0.0,
        };
        let t = tissot_indicatrix_mercator(&arctic);
        // At 80°, sec(80°) ≈ 5.76
        assert!(t.a > 5.0);
        assert!(t.areal_scale > 25.0);
    }

    #[test]
    fn test_deg_rad_roundtrip() {
        let deg = 45.0;
        assert!((rad_to_deg(deg_to_rad(deg)) - deg).abs() < 1e-12);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l444_geographic_coordinate_manifold__coordinate_manifold.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__coordinate_manifold.rs bytes=10695 sha256=874c9e2220cc11c6f49d8177df12ea53d4d4fea7afbe1d18f33e604f4e576dcb

use std::f64::consts::PI;

pub struct Wgs84;

impl Wgs84 {
    pub const A: f64 = 6_378_137.0;
    pub const F: f64 = 1.0 / 298.257_223_563;
    pub const B: f64 = Self::A * (1.0 - Self::F);
    pub const E2: f64 = 2.0 * Self::F - Self::F * Self::F;
}

#[derive(Debug, Clone, PartialEq)]
pub struct GeodeticCoord {
    pub lat_rad: f64,
    pub lon_rad: f64,
    pub height_m: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct EcefPoint {
    pub x: f64,
    pub y: f64,
    pub z: f64,
}

#[derive(Debug, Clone)]
pub struct GeodesicArc {
    pub distance_m: f64,
    pub azimuth_start_rad: f64,
    pub azimuth_end_rad: f64,
    pub iterations: usize,
}

#[derive(Debug, Clone)]
pub struct HelmertParams {
    pub tx: f64,
    pub ty: f64,
    pub tz: f64,
    pub rx: f64,
    pub ry: f64,
    pub rz: f64,
    pub scale: f64,
}

#[derive(Debug, Clone)]
pub struct TissotIndicatrix {
    pub a: f64,
    pub b: f64,
    pub omega: f64,
    pub areal_scale: f64,
}

#[derive(Debug, Clone)]
pub struct DatumResidual {
    pub residual_m: f64,
    pub is_obstructed: bool,
}

pub fn geodetic_to_ecef(coord: &GeodeticCoord) -> EcefPoint {
    let sin_lat = coord.lat_rad.sin();
    let cos_lat = coord.lat_rad.cos();
    let sin_lon = coord.lon_rad.sin();
    let cos_lon = coord.lon_rad.cos();

    let n = Wgs84::A / (1.0 - Wgs84::E2 * sin_lat * sin_lat).sqrt();

    EcefPoint {
        x: (n + coord.height_m) * cos_lat * cos_lon,
        y: (n + coord.height_m) * cos_lat * sin_lon,
        z: (n * (1.0 - Wgs84::E2) + coord.height_m) * sin_lat,
    }
}

pub fn ecef_to_geodetic(p: &EcefPoint) -> GeodeticCoord {
    let lon = p.y.atan2(p.x);
    let rho = (p.x * p.x + p.y * p.y).sqrt();

    let beta = (p.z / ((1.0 - Wgs84::F) * rho + 1e-30)).atan();
    let lat = (0..5).fold(beta, |_prev, _| {
        let sin_b = beta.sin();
        let cos_b = beta.cos();
        let num = p.z + Wgs84::E2 * Wgs84::A * Wgs84::A / Wgs84::B * sin_b * sin_b * sin_b;
        let den = rho - Wgs84::E2 * Wgs84::A * cos_b * cos_b * cos_b;
        num.atan2(den)
    });

    let sin_lat = lat.sin();
    let n = Wgs84::A / (1.0 - Wgs84::E2 * sin_lat * sin_lat).sqrt();
    let cos_lat = lat.cos();
    let height = match cos_lat.abs() > 1e-10 {
        true => rho / cos_lat - n,
        false => p.z.abs() / sin_lat.abs() - n * (1.0 - Wgs84::E2),
    };

    GeodeticCoord {
        lat_rad: lat,
        lon_rad: lon,
        height_m: height,
    }
}

pub fn vincenty_geodesic(p1: &GeodeticCoord, p2: &GeodeticCoord) -> GeodesicArc {
    let u1 = ((1.0 - Wgs84::F) * p1.lat_rad.tan()).atan();
    let u2 = ((1.0 - Wgs84::F) * p2.lat_rad.tan()).atan();
    let l = p2.lon_rad - p1.lon_rad;

    let sin_u1 = u1.sin();
    let cos_u1 = u1.cos();
    let sin_u2 = u2.sin();
    let cos_u2 = u2.cos();

    let max_iter = 200;

    let (lambda, sin_sigma, cos_sigma, sigma, sin_alpha, cos2_alpha, cos_2sigma_m, iters) =
        (0..max_iter).fold(
            (
                l, 0.0_f64, 0.0_f64, 0.0_f64, 0.0_f64, 0.0_f64, 0.0_f64, 0_usize,
            ),
            |(lam, _ss, _cs, _sig, _sa, _ca, _c2m, it), _| {
                let sin_lam = lam.sin();
                let cos_lam = lam.cos();

                let ss = ((cos_u2 * sin_lam).powi(2)
                    + (cos_u1 * sin_u2 - sin_u1 * cos_u2 * cos_lam).powi(2))
                .sqrt();

                let cs = sin_u1 * sin_u2 + cos_u1 * cos_u2 * cos_lam;
                let sig = ss.atan2(cs);

                let sa = match ss.abs() > 1e-15 {
                    true => cos_u1 * cos_u2 * sin_lam / ss,
                    false => 0.0,
                };
                let ca = 1.0 - sa * sa;

                let c2m = match ca.abs() > 1e-15 {
                    true => cs - 2.0 * sin_u1 * sin_u2 / ca,
                    false => 0.0,
                };

                let c = Wgs84::F / 16.0 * ca * (4.0 + Wgs84::F * (4.0 - 3.0 * ca));
                let lam_new = l
                    + (1.0 - c)
                        * Wgs84::F
                        * sa
                        * (sig + c * ss * (c2m + c * cs * (-1.0 + 2.0 * c2m * c2m)));

                match (lam_new - lam).abs() < 1e-12 {
                    true => (lam_new, ss, cs, sig, sa, ca, c2m, it + 1),
                    false => (lam_new, ss, cs, sig, sa, ca, c2m, it + 1),
                }
            },
        );

    let u_sq = cos2_alpha * (Wgs84::A * Wgs84::A - Wgs84::B * Wgs84::B) / (Wgs84::B * Wgs84::B);
    let big_a = 1.0 + u_sq / 16384.0 * (4096.0 + u_sq * (-768.0 + u_sq * (320.0 - 175.0 * u_sq)));
    let big_b = u_sq / 1024.0 * (256.0 + u_sq * (-128.0 + u_sq * (74.0 - 47.0 * u_sq)));

    let delta_sigma = big_b
        * sin_sigma
        * (cos_2sigma_m
            + big_b / 4.0
                * (cos_sigma * (-1.0 + 2.0 * cos_2sigma_m * cos_2sigma_m)
                    - big_b / 6.0
                        * cos_2sigma_m
                        * (-3.0 + 4.0 * sin_sigma * sin_sigma)
                        * (-3.0 + 4.0 * cos_2sigma_m * cos_2sigma_m)));

    let distance = Wgs84::B * big_a * (sigma - delta_sigma);

    let sin_lam = lambda.sin();
    let cos_lam = lambda.cos();

    let az1 = (cos_u2 * sin_lam).atan2(cos_u1 * sin_u2 - sin_u1 * cos_u2 * cos_lam);
    let az2 = (cos_u1 * sin_lam).atan2(-sin_u1 * cos_u2 + cos_u1 * sin_u2 * cos_lam);

    GeodesicArc {
        distance_m: distance,
        azimuth_start_rad: az1,
        azimuth_end_rad: az2,
        iterations: iters,
    }
}

pub fn datum_transform(p: &EcefPoint, params: &HelmertParams) -> EcefPoint {
    let s = params.scale;
    EcefPoint {
        x: params.tx + s * (p.x - params.rz * p.y + params.ry * p.z),
        y: params.ty + s * (params.rz * p.x + p.y - params.rx * p.z),
        z: params.tz + s * (-params.ry * p.x + params.rx * p.y + p.z),
    }
}

pub fn datum_residual(
    transformed: &EcefPoint,
    expected: &EcefPoint,
    tolerance_m: f64,
) -> DatumResidual {
    let dx = transformed.x - expected.x;
    let dy = transformed.y - expected.y;
    let dz = transformed.z - expected.z;
    let residual = (dx * dx + dy * dy + dz * dz).sqrt();
    DatumResidual {
        residual_m: residual,
        is_obstructed: residual > tolerance_m,
    }
}

pub fn tissot_indicatrix_mercator(coord: &GeodeticCoord) -> TissotIndicatrix {
    let sec_lat = 1.0 / coord.lat_rad.cos();
    let h = sec_lat.abs();
    let k = sec_lat.abs();
    TissotIndicatrix {
        a: h,
        b: k,
        omega: 0.0, // Mercator is conformal
        areal_scale: h * k,
    }
}

pub fn deg_to_rad(deg: f64) -> f64 {
    deg * PI / 180.0
}

pub fn rad_to_deg(rad: f64) -> f64 {
    rad * 180.0 / PI
}

#[cfg(test)]
mod tests {
    use super::*;

    fn london() -> GeodeticCoord {
        GeodeticCoord {
            lat_rad: deg_to_rad(51.5074),
            lon_rad: deg_to_rad(-0.1278),
            height_m: 11.0,
        }
    }

    fn new_york() -> GeodeticCoord {
        GeodeticCoord {
            lat_rad: deg_to_rad(40.7128),
            lon_rad: deg_to_rad(-74.0060),
            height_m: 10.0,
        }
    }

    #[test]
    fn test_geodetic_to_ecef_equator() {
        let origin = GeodeticCoord {
            lat_rad: 0.0,
            lon_rad: 0.0,
            height_m: 0.0,
        };
        let ecef = geodetic_to_ecef(&origin);
        assert!((ecef.x - Wgs84::A).abs() < 1.0);
        assert!(ecef.y.abs() < 1.0);
        assert!(ecef.z.abs() < 1.0);
    }

    #[test]
    fn test_geodetic_ecef_roundtrip() {
        let original = london();
        let ecef = geodetic_to_ecef(&original);
        let recovered = ecef_to_geodetic(&ecef);
        assert!((recovered.lat_rad - original.lat_rad).abs() < 1e-6);
        assert!((recovered.lon_rad - original.lon_rad).abs() < 1e-6);
        assert!((recovered.height_m - original.height_m).abs() < 10.0);
    }

    #[test]
    fn test_vincenty_london_new_york() {
        let arc = vincenty_geodesic(&london(), &new_york());
        let dist_km = arc.distance_m / 1000.0;
        assert!(
            dist_km > 5400.0 && dist_km < 5700.0,
            "distance = {} km",
            dist_km
        );
    }

    #[test]
    fn test_vincenty_zero_distance() {
        let p = london();
        let arc = vincenty_geodesic(&p, &p);
        assert!(arc.distance_m.abs() < 1.0);
    }

    #[test]
    fn test_datum_transform_identity() {
        let identity = HelmertParams {
            tx: 0.0,
            ty: 0.0,
            tz: 0.0,
            rx: 0.0,
            ry: 0.0,
            rz: 0.0,
            scale: 1.0,
        };
        let p = geodetic_to_ecef(&london());
        let q = datum_transform(&p, &identity);
        assert!((q.x - p.x).abs() < 1e-6);
        assert!((q.y - p.y).abs() < 1e-6);
        assert!((q.z - p.z).abs() < 1e-6);
    }

    #[test]
    fn test_datum_residual_zero() {
        let p = EcefPoint {
            x: 100.0,
            y: 200.0,
            z: 300.0,
        };
        let r = datum_residual(&p, &p, 1.0);
        assert!(r.residual_m < 1e-10);
        assert!(!r.is_obstructed);
    }

    #[test]
    fn test_datum_residual_obstructed() {
        let p = EcefPoint {
            x: 100.0,
            y: 200.0,
            z: 300.0,
        };
        let q = EcefPoint {
            x: 110.0,
            y: 200.0,
            z: 300.0,
        };
        let r = datum_residual(&p, &q, 5.0);
        assert!(r.is_obstructed);
        assert!((r.residual_m - 10.0).abs() < 1e-10);
    }

    #[test]
    fn test_tissot_mercator_equator() {
        let equator = GeodeticCoord {
            lat_rad: 0.0,
            lon_rad: 0.0,
            height_m: 0.0,
        };
        let t = tissot_indicatrix_mercator(&equator);
        assert!((t.a - 1.0).abs() < 1e-10);
        assert!((t.b - 1.0).abs() < 1e-10);
        assert!(t.omega.abs() < 1e-10);
    }

    #[test]
    fn test_tissot_mercator_high_latitude() {
        let arctic = GeodeticCoord {
            lat_rad: deg_to_rad(80.0),
            lon_rad: 0.0,
            height_m: 0.0,
        };
        let t = tissot_indicatrix_mercator(&arctic);
        assert!(t.a > 5.0);
        assert!(t.areal_scale > 25.0);
    }

    #[test]
    fn test_deg_rad_roundtrip() {
        let deg = 45.0;
        assert!((rad_to_deg(deg_to_rad(deg)) - deg).abs() < 1e-12);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__coordinate_manifold.rs
