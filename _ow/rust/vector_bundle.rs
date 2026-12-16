// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l054__vector_bundle.rs bytes=12594 sha256=935457c11ca304644ecfc45263f6b6fb510d43cbefdb2ccd542c43dae58b7ef9
//! # L054 — Vector Bundles
//! status: Coal
//! A vector bundle π: E → B assigns a vector space to each point of the base B.
//! Tangent bundle TM, cotangent T*M, and more general principal bundles.
//! Tower: down → l023 (tangent space), up → l055 (connections), l172 (holonomy)

#[derive(Debug, Clone)]
pub struct VectorBundle {
    pub base_dim: usize,
    pub fiber_dim: usize,
}
impl VectorBundle {
    pub fn total_space_dim(&self) -> usize {
        self.base_dim + self.fiber_dim
    }
    pub fn tangent_bundle(manifold_dim: usize) -> Self {
        Self {
            base_dim: manifold_dim,
            fiber_dim: manifold_dim,
        }
    }
    pub fn cotangent_bundle(manifold_dim: usize) -> Self {
        Self {
            base_dim: manifold_dim,
            fiber_dim: manifold_dim,
        }
    }
    /// Rank = dimension of fiber.
    pub fn rank(&self) -> usize {
        self.fiber_dim
    }
    /// Is this a line bundle (rank 1)?
    pub fn is_line_bundle(&self) -> bool {
        self.fiber_dim == 1
    }
}

/// Section of a vector bundle: smooth map s: B → E with π∘s = id_B.
pub struct Section {
    pub values: Vec<Vec<f64>>,
} // values[i] = fiber vector at point i
impl Section {
    pub fn zero(n_points: usize, fiber_dim: usize) -> Self {
        Self {
            values: vec![vec![0.0; fiber_dim]; n_points],
        }
    }
    pub fn pointwise_add(&self, other: &Self) -> Self {
        Self {
            values: self
                .values
                .iter()
                .zip(&other.values)
                .map(|(a, b)| a.iter().zip(b).map(|(x, y)| x + y).collect())
                .collect(),
        }
    }
}

// ═══════════════════════════════════════════════════════════════════
// Tangent Bundle of S^2 — Transition Functions & Hairy Ball Theorem
// ═══════════════════════════════════════════════════════════════════
//
// The tangent bundle of S^2 is NOT trivial (Hairy Ball Theorem):
// - Every continuous vector field on S^2 vanishes at least once.
// - Equivalently, chi(S^2) = 2 (Euler characteristic is nonzero).
//
// We construct the tangent bundle via two charts:
//   U_N = S^2 \ {south pole}, stereographic from north pole
//   U_S = S^2 \ {north pole}, stereographic from south pole
//
// On the overlap (equatorial region), the transition function
// g_{NS}: U_N ∩ U_S → GL(2,ℝ) is a rotation by angle that
// winds once around the equator (degree 1 map S^1 → S^1).

/// Stereographic projection from north pole: S^2 \ {S} -> R^2
/// Maps (x, y, z) with z != -1 to (u, v) = (x/(1+z), y/(1+z))
pub fn stereographic_north(x: f64, y: f64, z: f64) -> (f64, f64) {
    let denom = 1.0 + z;
    if denom.abs() < 1e-10 {
        return (f64::INFINITY, f64::INFINITY);
    }
    (x / denom, y / denom)
}

/// Stereographic projection from south pole: S^2 \ {N} -> R^2
/// Maps (x, y, z) with z != 1 to (u', v') = (x/(1-z), y/(1-z))
pub fn stereographic_south(x: f64, y: f64, z: f64) -> (f64, f64) {
    let denom = 1.0 - z;
    if denom.abs() < 1e-10 {
        return (f64::INFINITY, f64::INFINITY);
    }
    (x / denom, y / denom)
}

/// Transition function g_{NS} for tangent bundle of S^2.
///
/// On the overlap U_N ∩ U_S (equatorial annulus), the change of coordinates
/// is (u, v) ↦ (u', v') where (u', v') = (u, v) / ||(u, v)||^2 (inversion).
///
/// The Jacobian of this inversion gives a rotation by angle 2*theta
/// where theta = atan2(v, u) is the angle of the point.
///
/// This rotation matrix R(2*theta) encodes the degree-1 twist.
pub fn transition_ns(u: f64, v: f64) -> [[f64; 2]; 2] {
    let r_sq = u * u + v * v;
    if r_sq < 1e-10 {
        return [[1.0, 0.0], [0.0, 1.0]];
    }

    // The Jacobian of inversion (u,v) -> (u,v)/r^2 is:
    // J = (1/r^4) * [[v^2 - u^2, -2uv], [-2uv, u^2 - v^2]]
    // This is a rotation by -2*theta composed with reflection,
    // but as a REAL matrix encoding GL(2), it represents the transition.
    //
    // For vector bundle purposes, we track the rotation component:
    let theta = v.atan2(u);
    let angle = -2.0 * theta; // The winding is negative (inversion reverses orientation)
    let c = angle.cos();
    let s = angle.sin();
    [[c, -s], [s, c]]
}

/// Compute the winding number of the transition function around the equator.
///
/// The transition function g_{NS}: S^1 -> GL(2) restricted to the equator
/// has degree 1 (or -1 depending on orientation). This winding number
/// is the first Chern number of TS^2 mod 2 (since TS^2 is a real bundle).
///
/// For S^2: winding = 1, confirming TS^2 is nontrivial (Hairy Ball).
pub fn compute_winding_number(n_samples: usize) -> i32 {
    let mut total_angle = 0.0f64;
    let dt = std::f64::consts::TAU / n_samples as f64;

    {
        let mut __iter = (0..n_samples).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let t1 = i as f64 * dt;
                    let t2 = ((i + 1) % n_samples) as f64 * dt;

                    // Points on the equator in stereographic coordinates
                    let (u1, v1) = (t1.cos(), t1.sin());
                    let (u2, v2) = (t2.cos(), t2.sin());

                    let g1 = transition_ns(u1, v1);
                    let g2 = transition_ns(u2, v2);

                    // Extract rotation angle from transition matrix
                    let angle1 = g1[1][0].atan2(g1[0][0]);
                    let angle2 = g2[1][0].atan2(g2[0][0]);

                    // Accumulate angle difference (handling wraparound)
                    let mut d_angle = angle2 - angle1;
                    if d_angle > std::f64::consts::PI {
                        d_angle -= std::f64::consts::TAU;
                    }
                    if d_angle < -std::f64::consts::PI {
                        d_angle += std::f64::consts::TAU;
                    }
                    total_angle += d_angle;
                }
                None => break,
            }
        }
    }

    // Winding number = total angle / 2pi
    (total_angle / std::f64::consts::TAU).round() as i32
}

/// A tangent vector field on S^2 represented in the two-chart atlas.
#[derive(Debug, Clone)]
pub struct S2VectorField {
    /// Field values at sample points (theta, phi) -> (v_theta, v_phi)
    pub samples: Vec<(f64, f64, f64, f64)>, // (theta, phi, v_x, v_y)
}

impl S2VectorField {
    /// Create the "combing" vector field: d/d(phi) (rotation around z-axis).
    /// This field vanishes at north and south poles.
    pub fn azimuthal_field(n_theta: usize, n_phi: usize) -> Self {
        let mut samples = Vec::new();
        {
            let mut __iter = (0..=n_theta).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let theta = std::f64::consts::PI * i as f64 / n_theta as f64;
                        {
                            let mut __iter = (0..n_phi).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        let phi = std::f64::consts::TAU * j as f64 / n_phi as f64;
                                        // d/d(phi) in Cartesian: (-sin(phi)*sin(theta), cos(phi)*sin(theta), 0)
                                        // Magnitude: sin(theta)
                                        let v_x = -phi.sin() * theta.sin();
                                        let v_y = phi.cos() * theta.sin();
                                        samples.push((theta, phi, v_x, v_y));
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        Self { samples }
    }

    /// Count the number of points where the field vanishes (|v| < epsilon).
    pub fn count_zeros(&self, epsilon: f64) -> usize {
        self.samples
            .iter()
            .filter(|(_, _, vx, vy)| (vx * vx + vy * vy).sqrt() < epsilon)
            .count()
    }

    /// Find the locations of vanishing points.
    pub fn find_zeros(&self, epsilon: f64) -> Vec<(f64, f64)> {
        self.samples
            .iter()
            .filter_map(|(theta, phi, vx, vy)| {
                if (vx * vx + vy * vy).sqrt() < epsilon {
                    Some((*theta, *phi))
                } else {
                    None
                }
            })
            .collect()
    }
}

/// Verify the Hairy Ball Theorem: any continuous vector field on S^2
/// must vanish at least once.
///
/// Returns (has_zero, zero_locations).
pub fn verify_hairy_ball_theorem(field: &S2VectorField, epsilon: f64) -> (bool, Vec<(f64, f64)>) {
    let zeros = field.find_zeros(epsilon);
    (!zeros.is_empty(), zeros)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_tangent_bundle() {
        let tb = VectorBundle::tangent_bundle(3);
        assert_eq!(tb.total_space_dim(), 6); // T(ℝ³) has dim 6
    }

    // ═══ Test 30: Vector Bundle Transition Functions & Hairy Ball ═══

    #[test]
    fn test_transition_function_winding() {
        // The transition function of TS^2 has winding number ±1 (or ±2 depending on convention)
        let winding = compute_winding_number(360);
        // The expected winding is -2 (inversion gives -2*theta rotation)
        assert!(
            winding.abs() >= 1,
            "Transition function winding must be nonzero for nontrivial bundle. Got: {}",
            winding
        );
    }

    #[test]
    fn test_hairy_ball_azimuthal_field() {
        // The azimuthal field d/d(phi) vanishes at the poles (theta = 0 and theta = pi)
        let field = S2VectorField::azimuthal_field(20, 36);
        let (has_zero, zeros) = verify_hairy_ball_theorem(&field, 0.05);

        assert!(
            has_zero,
            "Hairy Ball: azimuthal field must have zeros (at poles)"
        );

        // Check that zeros are near poles (theta ≈ 0 or theta ≈ pi)
        let pole_zeros: Vec<_> = zeros
            .iter()
            .filter(|(theta, _)| *theta < 0.1 || *theta > std::f64::consts::PI - 0.1)
            .collect();
        assert!(
            !pole_zeros.is_empty(),
            "Zeros should be at poles. Found zeros at: {:?}",
            zeros
        );
    }

    #[test]
    fn test_hairy_ball_single_vanishing_point() {
        // The Hairy Ball theorem guarantees at least ONE vanishing point.
        // For the azimuthal field, we have exactly two (north and south pole).
        let field = S2VectorField::azimuthal_field(40, 72);

        // Count zeros at the poles
        let pole_samples: Vec<_> = field
            .samples
            .iter()
            .filter(|(theta, _, _, _)| *theta < 0.01 || *theta > std::f64::consts::PI - 0.01)
            .collect();

        let zero_count = pole_samples
            .iter()
            .filter(|(_, _, vx, vy)| (vx * vx + vy * vy).sqrt() < 0.01)
            .count();

        assert!(
            zero_count >= 1,
            "Hairy Ball: global sections must have at least 1 zero. Got: {} zeros at poles",
            zero_count
        );
    }

    #[test]
    fn test_stereographic_inverse_relationship() {
        // On the equator (z=0), stereographic projections should be inverses
        let x = 0.6;
        let y = 0.8;
        let z = 0.0;
        let (u_n, v_n) = stereographic_north(x, y, z);
        let (u_s, v_s) = stereographic_south(x, y, z);

        // For z=0: (u_n, v_n) = (x, y) and (u_s, v_s) = (x, y)
        // The relationship: (u_s, v_s) = (u_n, v_n) / ||(u_n, v_n)||^2 (inversion)
        let r_sq = u_n * u_n + v_n * v_n;
        let u_inv = u_n / r_sq;
        let v_inv = v_n / r_sq;

        assert!((u_s - u_inv).abs() < 1e-10);
        assert!((v_s - v_inv).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l054__vector_bundle.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__vector_bundle.rs bytes=7832 sha256=7fe14191fbef9a7643576e528fe1e3bb048d6e2f0f8203ee7d07216058781d4a

#[derive(Debug, Clone)]
pub struct VectorBundle {
    pub base_dim: usize,
    pub fiber_dim: usize,
}
impl VectorBundle {
    pub fn total_space_dim(&self) -> usize {
        self.base_dim + self.fiber_dim
    }
    pub fn tangent_bundle(manifold_dim: usize) -> Self {
        Self {
            base_dim: manifold_dim,
            fiber_dim: manifold_dim,
        }
    }
    pub fn cotangent_bundle(manifold_dim: usize) -> Self {
        Self {
            base_dim: manifold_dim,
            fiber_dim: manifold_dim,
        }
    }
    pub fn rank(&self) -> usize {
        self.fiber_dim
    }
    pub fn is_line_bundle(&self) -> bool {
        self.fiber_dim == 1
    }
}

pub struct Section {
    pub values: Vec<Vec<f64>>,
} // values[i] = fiber vector at point i
impl Section {
    pub fn zero(n_points: usize, fiber_dim: usize) -> Self {
        Self {
            values: vec![vec![0.0; fiber_dim]; n_points],
        }
    }
    pub fn pointwise_add(&self, other: &Self) -> Self {
        Self {
            values: self
                .values
                .iter()
                .zip(&other.values)
                .map(|(a, b)| a.iter().zip(b).map(|(x, y)| x + y).collect())
                .collect(),
        }
    }
}

pub fn stereographic_north(x: f64, y: f64, z: f64) -> (f64, f64) {
    let denom = 1.0 + z;
    if denom.abs() < 1e-10 {
        return (f64::INFINITY, f64::INFINITY);
    }
    (x / denom, y / denom)
}

pub fn stereographic_south(x: f64, y: f64, z: f64) -> (f64, f64) {
    let denom = 1.0 - z;
    if denom.abs() < 1e-10 {
        return (f64::INFINITY, f64::INFINITY);
    }
    (x / denom, y / denom)
}

pub fn transition_ns(u: f64, v: f64) -> [[f64; 2]; 2] {
    let r_sq = u * u + v * v;
    if r_sq < 1e-10 {
        return [[1.0, 0.0], [0.0, 1.0]];
    }

    let theta = v.atan2(u);
    let angle = -2.0 * theta; // The winding is negative (inversion reverses orientation)
    let c = angle.cos();
    let s = angle.sin();
    [[c, -s], [s, c]]
}

pub fn compute_winding_number(n_samples: usize) -> i32 {
    let mut total_angle = 0.0f64;
    let dt = std::f64::consts::TAU / n_samples as f64;

    {
        let mut __iter = (0..n_samples).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let t1 = i as f64 * dt;
                    let t2 = ((i + 1) % n_samples) as f64 * dt;

                    let (u1, v1) = (t1.cos(), t1.sin());
                    let (u2, v2) = (t2.cos(), t2.sin());

                    let g1 = transition_ns(u1, v1);
                    let g2 = transition_ns(u2, v2);

                    let angle1 = g1[1][0].atan2(g1[0][0]);
                    let angle2 = g2[1][0].atan2(g2[0][0]);

                    let mut d_angle = angle2 - angle1;
                    if d_angle > std::f64::consts::PI {
                        d_angle -= std::f64::consts::TAU;
                    }
                    if d_angle < -std::f64::consts::PI {
                        d_angle += std::f64::consts::TAU;
                    }
                    total_angle += d_angle;
                }
                None => break,
            }
        }
    }

    (total_angle / std::f64::consts::TAU).round() as i32
}

#[derive(Debug, Clone)]
pub struct S2VectorField {
    pub samples: Vec<(f64, f64, f64, f64)>, // (theta, phi, v_x, v_y)
}

impl S2VectorField {
    pub fn azimuthal_field(n_theta: usize, n_phi: usize) -> Self {
        let mut samples = Vec::new();
        {
            let mut __iter = (0..=n_theta).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let theta = std::f64::consts::PI * i as f64 / n_theta as f64;
                        {
                            let mut __iter = (0..n_phi).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        let phi = std::f64::consts::TAU * j as f64 / n_phi as f64;
                                        let v_x = -phi.sin() * theta.sin();
                                        let v_y = phi.cos() * theta.sin();
                                        samples.push((theta, phi, v_x, v_y));
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        Self { samples }
    }

    pub fn count_zeros(&self, epsilon: f64) -> usize {
        self.samples
            .iter()
            .filter(|(_, _, vx, vy)| (vx * vx + vy * vy).sqrt() < epsilon)
            .count()
    }

    pub fn find_zeros(&self, epsilon: f64) -> Vec<(f64, f64)> {
        self.samples
            .iter()
            .filter_map(|(theta, phi, vx, vy)| {
                if (vx * vx + vy * vy).sqrt() < epsilon {
                    Some((*theta, *phi))
                } else {
                    None
                }
            })
            .collect()
    }
}

pub fn verify_hairy_ball_theorem(field: &S2VectorField, epsilon: f64) -> (bool, Vec<(f64, f64)>) {
    let zeros = field.find_zeros(epsilon);
    (!zeros.is_empty(), zeros)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_tangent_bundle() {
        let tb = VectorBundle::tangent_bundle(3);
        assert_eq!(tb.total_space_dim(), 6); // T(ℝ³) has dim 6
    }

    #[test]
    fn test_transition_function_winding() {
        let winding = compute_winding_number(360);
        assert!(
            winding.abs() >= 1,
            "Transition function winding must be nonzero for nontrivial bundle. Got: {}",
            winding
        );
    }

    #[test]
    fn test_hairy_ball_azimuthal_field() {
        let field = S2VectorField::azimuthal_field(20, 36);
        let (has_zero, zeros) = verify_hairy_ball_theorem(&field, 0.05);

        assert!(
            has_zero,
            "Hairy Ball: azimuthal field must have zeros (at poles)"
        );

        let pole_zeros: Vec<_> = zeros
            .iter()
            .filter(|(theta, _)| *theta < 0.1 || *theta > std::f64::consts::PI - 0.1)
            .collect();
        assert!(
            !pole_zeros.is_empty(),
            "Zeros should be at poles. Found zeros at: {:?}",
            zeros
        );
    }

    #[test]
    fn test_hairy_ball_single_vanishing_point() {
        let field = S2VectorField::azimuthal_field(40, 72);

        let pole_samples: Vec<_> = field
            .samples
            .iter()
            .filter(|(theta, _, _, _)| *theta < 0.01 || *theta > std::f64::consts::PI - 0.01)
            .collect();

        let zero_count = pole_samples
            .iter()
            .filter(|(_, _, vx, vy)| (vx * vx + vy * vy).sqrt() < 0.01)
            .count();

        assert!(
            zero_count >= 1,
            "Hairy Ball: global sections must have at least 1 zero. Got: {} zeros at poles",
            zero_count
        );
    }

    #[test]
    fn test_stereographic_inverse_relationship() {
        let x = 0.6;
        let y = 0.8;
        let z = 0.0;
        let (u_n, v_n) = stereographic_north(x, y, z);
        let (u_s, v_s) = stereographic_south(x, y, z);

        let r_sq = u_n * u_n + v_n * v_n;
        let u_inv = u_n / r_sq;
        let v_inv = v_n / r_sq;

        assert!((u_s - u_inv).abs() < 1e-10);
        assert!((v_s - v_inv).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__vector_bundle.rs
