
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
