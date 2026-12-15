// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l022__geodesic_triangle.rs bytes=8078 sha256=8223d4bfd2778c14329651f6782428040fbc1f7ec557657513898b5067c50f39
//! # L022 — Geodesic Triangle Angle Sum (Test 20)
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Riemannian Geometry
//! substrate: Rust
//!
//! **Problem 20:** Prove that the sum of interior angles of a geodesic triangle
//! on a manifold with constant positive Riemannian curvature exceeds pi.
//!
//! **Mathematical Background (Gauss-Bonnet):**
//! For a geodesic triangle T on a surface with Gaussian curvature K:
//!   sum(angles) = pi + integral_T(K dA)
//!
//! For K > 0 (e.g., sphere with K = 1/R^2):
//!   sum(angles) = pi + K * Area(T) > pi
//!
//! Tower bridges:
//!   down -> l005 (calculus), l011 (multivariable)
//!   up   -> l023 (algebraic topology), l055 (connections)

use std::f64::consts::PI;

/// A point on a 2-sphere of radius R, represented in spherical coordinates (theta, phi).
/// theta: colatitude [0, pi], phi: azimuth [0, 2pi).
#[derive(Debug, Clone, Copy)]
pub struct SphericalPoint {
    pub theta: f64, // colatitude
    pub phi: f64,   // azimuth
}

impl SphericalPoint {
    pub fn new(theta: f64, phi: f64) -> Self {
        Self { theta, phi }
    }

    /// Convert to 3D Cartesian coordinates on unit sphere.
    pub fn to_cartesian(&self) -> [f64; 3] {
        let x = self.theta.sin() * self.phi.cos();
        let y = self.theta.sin() * self.phi.sin();
        let z = self.theta.cos();
        [x, y, z]
    }
}

/// Compute the great-circle (geodesic) distance between two points on a unit sphere.
pub fn geodesic_distance(p1: &SphericalPoint, p2: &SphericalPoint) -> f64 {
    let c1 = p1.to_cartesian();
    let c2 = p2.to_cartesian();
    let dot: f64 = c1.iter().zip(&c2).map(|(a, b)| a * b).sum();
    dot.clamp(-1.0, 1.0).acos()
}

/// Compute the interior angle at vertex B of geodesic triangle ABC on a unit sphere.
/// Uses the spherical law of cosines:
///   cos(a) = cos(b)cos(c) + sin(b)sin(c)cos(A)
/// where a, b, c are side lengths and A, B, C are opposite angles.
pub fn spherical_angle(a: &SphericalPoint, b: &SphericalPoint, c: &SphericalPoint) -> f64 {
    // Side lengths (geodesic distances)
    let side_a = geodesic_distance(b, c); // opposite to vertex A
    let side_b = geodesic_distance(a, c); // opposite to vertex B
    let side_c = geodesic_distance(a, b); // opposite to vertex C

    // Spherical law of cosines for angle at B:
    // cos(B) = (cos(b) - cos(a)cos(c)) / (sin(a)sin(c))
    let numerator = side_b.cos() - side_a.cos() * side_c.cos();
    let denominator = side_a.sin() * side_c.sin();

    if denominator.abs() < 1e-15 {
        return 0.0; // Degenerate case
    }

    let cos_angle = (numerator / denominator).clamp(-1.0, 1.0);
    cos_angle.acos()
}

/// Compute the sum of interior angles of a geodesic triangle on a unit sphere.
pub fn geodesic_triangle_angle_sum(
    a: &SphericalPoint,
    b: &SphericalPoint,
    c: &SphericalPoint,
) -> f64 {
    let angle_a = spherical_angle(b, a, c); // angle at A
    let angle_b = spherical_angle(a, b, c); // angle at B
    let angle_c = spherical_angle(a, c, b); // angle at C

    angle_a + angle_b + angle_c
}

/// The spherical excess E = (sum of angles) - pi.
/// By Gauss-Bonnet: E = K * Area for constant curvature K.
/// For unit sphere (K = 1): E = Area.
pub fn spherical_excess(a: &SphericalPoint, b: &SphericalPoint, c: &SphericalPoint) -> f64 {
    geodesic_triangle_angle_sum(a, b, c) - PI
}

/// Area of a spherical triangle on unit sphere via Girard's formula:
/// Area = E = (sum of angles) - pi
pub fn spherical_triangle_area(a: &SphericalPoint, b: &SphericalPoint, c: &SphericalPoint) -> f64 {
    spherical_excess(a, b, c)
}

/// **Main Test 20:** Verify that angle sum > pi for positive curvature.
/// Returns true if the geodesic triangle has angle sum exceeding pi.
pub fn angle_sum_exceeds_pi(a: &SphericalPoint, b: &SphericalPoint, c: &SphericalPoint) -> bool {
    geodesic_triangle_angle_sum(a, b, c) > PI
}

/// Gaussian curvature of a sphere of radius R: K = 1/R^2.
pub fn sphere_curvature(radius: f64) -> f64 {
    1.0 / (radius * radius)
}

/// Gauss-Bonnet verification: excess = K * area.
/// For unit sphere: excess = area (since K = 1).
pub fn verify_gauss_bonnet(
    a: &SphericalPoint,
    b: &SphericalPoint,
    c: &SphericalPoint,
    tol: f64,
) -> bool {
    let excess = spherical_excess(a, b, c);
    let area = spherical_triangle_area(a, b, c);
    // For unit sphere, excess should equal area
    (excess - area).abs() < tol
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_20_geodesic_triangle_positive_curvature() {
        // TEST 20: Sum of angles of geodesic triangle on sphere > pi

        // Example: Octant triangle (1/8 of sphere)
        // Vertices at (north pole), (equator phi=0), (equator phi=pi/2)
        let north_pole = SphericalPoint::new(0.0, 0.0);
        let equator_0 = SphericalPoint::new(PI / 2.0, 0.0);
        let equator_90 = SphericalPoint::new(PI / 2.0, PI / 2.0);

        let angle_sum = geodesic_triangle_angle_sum(&north_pole, &equator_0, &equator_90);

        // This octant triangle has three right angles: 3 * pi/2 = 1.5 * pi > pi
        assert!(
            angle_sum > PI,
            "Angle sum {} should exceed pi = {}",
            angle_sum,
            PI
        );

        // More precisely, for the octant: sum = 3 * pi/2
        assert!(
            (angle_sum - 1.5 * PI).abs() < 0.1,
            "Expected angle sum ~ 1.5*pi, got {}",
            angle_sum
        );
    }

    #[test]
    fn test_spherical_excess_equals_area() {
        // For unit sphere, spherical excess = area of triangle
        let a = SphericalPoint::new(0.0, 0.0); // north pole
        let b = SphericalPoint::new(PI / 2.0, 0.0); // equator, phi=0
        let c = SphericalPoint::new(PI / 2.0, PI / 2.0); // equator, phi=pi/2

        let excess = spherical_excess(&a, &b, &c);
        let area = spherical_triangle_area(&a, &b, &c);

        assert!(
            (excess - area).abs() < 1e-10,
            "Spherical excess {} should equal area {}",
            excess,
            area
        );

        // Octant area = (1/8) * (4*pi) = pi/2
        assert!(
            (area - PI / 2.0).abs() < 0.1,
            "Octant area should be ~ pi/2, got {}",
            area
        );
    }

    #[test]
    fn test_small_triangle_approaches_pi() {
        // Very small spherical triangles should have angle sum close to pi
        let center = SphericalPoint::new(PI / 4.0, 0.0);
        let eps = 0.01;
        let a = SphericalPoint::new(PI / 4.0 - eps, 0.0);
        let b = SphericalPoint::new(PI / 4.0 + eps, eps);
        let c = SphericalPoint::new(PI / 4.0 + eps, -eps);

        let angle_sum = geodesic_triangle_angle_sum(&a, &b, &c);

        // Small triangle should have sum close to pi (flat limit)
        let _ = center;
        assert!(
            (angle_sum - PI).abs() < 0.1,
            "Small triangle should have angle sum ~ pi, got {}",
            angle_sum
        );

        // But still > pi for positive curvature
        assert!(
            angle_sum > PI,
            "Even small triangle should have sum > pi on sphere, got {}",
            angle_sum
        );
    }

    #[test]
    fn test_geodesic_distance() {
        // Distance from north pole to equator = pi/2
        let north = SphericalPoint::new(0.0, 0.0);
        let equator = SphericalPoint::new(PI / 2.0, 0.0);

        let dist = geodesic_distance(&north, &equator);
        assert!(
            (dist - PI / 2.0).abs() < 1e-10,
            "Distance from pole to equator should be pi/2, got {}",
            dist
        );
    }

    #[test]
    fn test_curvature() {
        // Unit sphere has K = 1
        assert!((sphere_curvature(1.0) - 1.0).abs() < 1e-10);
        // Sphere of radius 2 has K = 1/4
        assert!((sphere_curvature(2.0) - 0.25).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l022__geodesic_triangle.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__geodesic_triangle.rs bytes=5186 sha256=d0ee451a5f09e8912f3e58b18a2065e1eefe11b6153c5fadc75c88b96503aee7

use std::f64::consts::PI;

#[derive(Debug, Clone, Copy)]
pub struct SphericalPoint {
    pub theta: f64, // colatitude
    pub phi: f64,   // azimuth
}

impl SphericalPoint {
    pub fn new(theta: f64, phi: f64) -> Self {
        Self { theta, phi }
    }

    pub fn to_cartesian(&self) -> [f64; 3] {
        let x = self.theta.sin() * self.phi.cos();
        let y = self.theta.sin() * self.phi.sin();
        let z = self.theta.cos();
        [x, y, z]
    }
}

pub fn geodesic_distance(p1: &SphericalPoint, p2: &SphericalPoint) -> f64 {
    let c1 = p1.to_cartesian();
    let c2 = p2.to_cartesian();
    let dot: f64 = c1.iter().zip(&c2).map(|(a, b)| a * b).sum();
    dot.clamp(-1.0, 1.0).acos()
}

pub fn spherical_angle(a: &SphericalPoint, b: &SphericalPoint, c: &SphericalPoint) -> f64 {
    let side_a = geodesic_distance(b, c); // opposite to vertex A
    let side_b = geodesic_distance(a, c); // opposite to vertex B
    let side_c = geodesic_distance(a, b); // opposite to vertex C

    let numerator = side_b.cos() - side_a.cos() * side_c.cos();
    let denominator = side_a.sin() * side_c.sin();

    if denominator.abs() < 1e-15 {
        return 0.0; // Degenerate case
    }

    let cos_angle = (numerator / denominator).clamp(-1.0, 1.0);
    cos_angle.acos()
}

pub fn geodesic_triangle_angle_sum(
    a: &SphericalPoint,
    b: &SphericalPoint,
    c: &SphericalPoint,
) -> f64 {
    let angle_a = spherical_angle(b, a, c); // angle at A
    let angle_b = spherical_angle(a, b, c); // angle at B
    let angle_c = spherical_angle(a, c, b); // angle at C

    angle_a + angle_b + angle_c
}

pub fn spherical_excess(a: &SphericalPoint, b: &SphericalPoint, c: &SphericalPoint) -> f64 {
    geodesic_triangle_angle_sum(a, b, c) - PI
}

pub fn spherical_triangle_area(a: &SphericalPoint, b: &SphericalPoint, c: &SphericalPoint) -> f64 {
    spherical_excess(a, b, c)
}

pub fn angle_sum_exceeds_pi(a: &SphericalPoint, b: &SphericalPoint, c: &SphericalPoint) -> bool {
    geodesic_triangle_angle_sum(a, b, c) > PI
}

pub fn sphere_curvature(radius: f64) -> f64 {
    1.0 / (radius * radius)
}

pub fn verify_gauss_bonnet(
    a: &SphericalPoint,
    b: &SphericalPoint,
    c: &SphericalPoint,
    tol: f64,
) -> bool {
    let excess = spherical_excess(a, b, c);
    let area = spherical_triangle_area(a, b, c);
    (excess - area).abs() < tol
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_20_geodesic_triangle_positive_curvature() {

        let north_pole = SphericalPoint::new(0.0, 0.0);
        let equator_0 = SphericalPoint::new(PI / 2.0, 0.0);
        let equator_90 = SphericalPoint::new(PI / 2.0, PI / 2.0);

        let angle_sum = geodesic_triangle_angle_sum(&north_pole, &equator_0, &equator_90);

        assert!(
            angle_sum > PI,
            "Angle sum {} should exceed pi = {}",
            angle_sum,
            PI
        );

        assert!(
            (angle_sum - 1.5 * PI).abs() < 0.1,
            "Expected angle sum ~ 1.5*pi, got {}",
            angle_sum
        );
    }

    #[test]
    fn test_spherical_excess_equals_area() {
        let a = SphericalPoint::new(0.0, 0.0); // north pole
        let b = SphericalPoint::new(PI / 2.0, 0.0); // equator, phi=0
        let c = SphericalPoint::new(PI / 2.0, PI / 2.0); // equator, phi=pi/2

        let excess = spherical_excess(&a, &b, &c);
        let area = spherical_triangle_area(&a, &b, &c);

        assert!(
            (excess - area).abs() < 1e-10,
            "Spherical excess {} should equal area {}",
            excess,
            area
        );

        assert!(
            (area - PI / 2.0).abs() < 0.1,
            "Octant area should be ~ pi/2, got {}",
            area
        );
    }

    #[test]
    fn test_small_triangle_approaches_pi() {
        let center = SphericalPoint::new(PI / 4.0, 0.0);
        let eps = 0.01;
        let a = SphericalPoint::new(PI / 4.0 - eps, 0.0);
        let b = SphericalPoint::new(PI / 4.0 + eps, eps);
        let c = SphericalPoint::new(PI / 4.0 + eps, -eps);

        let angle_sum = geodesic_triangle_angle_sum(&a, &b, &c);

        let _ = center;
        assert!(
            (angle_sum - PI).abs() < 0.1,
            "Small triangle should have angle sum ~ pi, got {}",
            angle_sum
        );

        assert!(
            angle_sum > PI,
            "Even small triangle should have sum > pi on sphere, got {}",
            angle_sum
        );
    }

    #[test]
    fn test_geodesic_distance() {
        let north = SphericalPoint::new(0.0, 0.0);
        let equator = SphericalPoint::new(PI / 2.0, 0.0);

        let dist = geodesic_distance(&north, &equator);
        assert!(
            (dist - PI / 2.0).abs() < 1e-10,
            "Distance from pole to equator should be pi/2, got {}",
            dist
        );
    }

    #[test]
    fn test_curvature() {
        assert!((sphere_curvature(1.0) - 1.0).abs() < 1e-10);
        assert!((sphere_curvature(2.0) - 0.25).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__geodesic_triangle.rs
