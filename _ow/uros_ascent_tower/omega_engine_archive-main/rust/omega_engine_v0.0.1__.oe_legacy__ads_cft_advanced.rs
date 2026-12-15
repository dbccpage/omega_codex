
use std::f64::consts::PI;

pub fn bulk_to_boundary_propagator(z: f64, x_dist_sq: f64, delta: f64, _d: u32) -> f64 {
    if z <= 0.0 {
        return 0.0;
    }
    let denominator = z * z + x_dist_sq;
    if denominator <= 0.0 {
        return f64::INFINITY;
    }
    z.powf(delta) / denominator.powf(delta)
}

pub fn is_normalizable(delta: f64, d: u32) -> bool {
    delta > d as f64 / 2.0
}

pub fn two_point_function(x_dist_sq: f64, delta: f64) -> f64 {
    if x_dist_sq <= 0.0 {
        return f64::INFINITY;
    }
    1.0 / x_dist_sq.powf(delta)
}

pub fn two_point_covariance_check(delta: f64, lambda: f64, x_dist_sq: f64) -> f64 {
    let original = two_point_function(x_dist_sq, delta);
    let scaled = two_point_function(lambda * lambda * x_dist_sq, delta);
    let expected = lambda.powf(-2.0 * delta) * original;
    (scaled - expected).abs()
}

pub fn three_point_exponents(delta_1: f64, delta_2: f64, delta_3: f64) -> (f64, f64, f64) {
    let a = delta_1 + delta_2 - delta_3;
    let b = delta_2 + delta_3 - delta_1;
    let c = delta_1 + delta_3 - delta_2;
    (a, b, c)
}

pub fn thooft_coupling(g_squared: f64, n: u32) -> f64 {
    g_squared * n as f64
}

pub fn genus_suppression(n: u32, genus: u32) -> f64 {
    let n = n as f64;
    n.powf(2.0 - 2.0 * genus as f64)
}

pub fn planar_dominance_ratio(n: u32) -> f64 {
    genus_suppression(n, 0) / genus_suppression(n, 1)
}

pub fn free_energy_leading(n: u32, f0: f64) -> f64 {
    (n as f64).powi(2) * f0
}

pub fn conformal_dimension_from_mass(m_squared_l_squared: f64, d: u32) -> f64 {
    let d = d as f64;
    d / 2.0 + (d * d / 4.0 + m_squared_l_squared).sqrt()
}

pub fn holographic_c_theorem_satisfied(c_uv: f64, c_ir: f64) -> bool {
    c_uv >= c_ir - 1e-14
}

pub fn h1_rg_flow(c_uv: f64, c_ir: f64) -> f64 {
    (c_uv - c_ir).abs()
}

#[derive(Debug, Clone)]
pub struct HawkingPage {
    pub d: u32,
    pub ads_radius: f64,
}

impl HawkingPage {
    pub fn critical_temperature(&self) -> f64 {
        (self.d as f64 - 1.0) / (2.0 * PI * self.ads_radius)
    }

    pub fn is_deconfined(&self, temperature: f64) -> bool {
        temperature > self.critical_temperature()
    }

    pub fn free_energy_difference(&self, temperature: f64) -> f64 {
        -(temperature - self.critical_temperature())
    }
}

pub fn black_hole_entropy_scaling(n: u32, temperature: f64, d: u32) -> f64 {
    let n = n as f64;
    n.powi(2) * temperature.powi(d as i32 - 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bulk_to_boundary_normalizability() {
        assert!(is_normalizable(3.0, 4));
        assert!(!is_normalizable(1.5, 4));
    }

    #[test]
    fn test_two_point_conformal_covariance() {
        let delta = 2.0;
        let lambda = 3.0;
        let x_sq = 1.0;
        let residual = two_point_covariance_check(delta, lambda, x_sq);
        assert!(
            residual < 1e-12,
            "Two-point function must be conformally covariant, residual = {}",
            residual
        );
    }

    #[test]
    fn test_thooft_large_n_limit() {
        let g_sq = 0.01;
        let n = 100;
        let lambda = thooft_coupling(g_sq, n);
        assert!((lambda - 1.0).abs() < 1e-10);

        let g_s = lambda / n as f64;
        assert!(g_s < 0.1, "String coupling should be small at large N");
    }

    #[test]
    fn test_planar_dominance() {
        let ratio = planar_dominance_ratio(100);
        assert_eq!(ratio, 10000.0);

        let ratio_large = planar_dominance_ratio(1000);
        assert!(
            ratio_large > ratio,
            "Planar dominance should increase with N"
        );
    }

    #[test]
    fn test_holographic_c_theorem() {
        assert!(holographic_c_theorem_satisfied(1.0, 0.5));
        assert!(!holographic_c_theorem_satisfied(0.5, 1.0));
    }

    #[test]
    fn test_hawking_page_positive_temperature() {
        let hp = HawkingPage {
            d: 4,
            ads_radius: 1.0,
        };
        let t_hp = hp.critical_temperature();
        assert!(t_hp > 0.0, "Hawking-Page temperature must be positive");
        assert!((t_hp - 3.0 / (2.0 * PI)).abs() < 1e-14);
    }

    #[test]
    fn test_entropy_scales_n_squared() {
        let s_n10 = black_hole_entropy_scaling(10, 1.0, 4);
        let s_n20 = black_hole_entropy_scaling(20, 1.0, 4);

        let ratio = s_n20 / s_n10;
        assert!(
            (ratio - 4.0).abs() < 1e-10,
            "Entropy should scale as N^2, ratio = {}",
            ratio
        );
    }

    #[test]
    fn test_entropy_scales_t_cubed_in_4d() {
        let s_t1 = black_hole_entropy_scaling(10, 1.0, 4);
        let s_t2 = black_hole_entropy_scaling(10, 2.0, 4);

        let ratio = s_t2 / s_t1;
        assert!(
            (ratio - 8.0).abs() < 1e-10,
            "Entropy should scale as T^3 in d=4, ratio = {}",
            ratio
        );
    }

    #[test]
    fn test_h1_rg_flow_obstruction() {
        assert!(h1_rg_flow(1.0, 1.0) < 1e-14);
        assert!(h1_rg_flow(1.0, 0.5) > 0.0);
    }

    #[test]
    fn test_conformal_dimension_from_mass() {
        let delta = conformal_dimension_from_mass(0.0, 4);
        assert!(
            (delta - 4.0).abs() < 1e-14,
            "Massless scalar should have Delta=d={}, got {}",
            4,
            delta
        );

        let delta_bf = conformal_dimension_from_mass(-4.0, 4);
        assert!(
            (delta_bf - 2.0).abs() < 1e-14,
            "At BF bound Delta should be d/2=2, got {}",
            delta_bf
        );
    }
}
