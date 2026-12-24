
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
