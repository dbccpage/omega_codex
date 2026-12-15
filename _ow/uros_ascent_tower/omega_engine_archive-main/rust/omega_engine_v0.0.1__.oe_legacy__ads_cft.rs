
pub fn ads_radius(g_ym_sq: f64, n: f64, alpha_prime: f64) -> f64 {
    (g_ym_sq * n * alpha_prime * alpha_prime).sqrt()
}

pub fn holographic_dimension(d: f64, mass_sq: f64, ads_r_sq: f64) -> f64 {
    d / 2.0 + (d * d / 4.0 + mass_sq * ads_r_sq).sqrt()
}

pub fn ryu_takayanagi(minimal_area: f64, newton_g: f64) -> f64 {
    minimal_area / (4.0 * newton_g)
}

pub fn holographic_c_function(r: f64, h_prime: f64) -> f64 {
    if h_prime.abs() < 1e-15 {
        f64::INFINITY
    } else {
        1.0 / (r * h_prime)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_massless_dimension() {
        let delta = holographic_dimension(4.0, 0.0, 1.0);
        assert!((delta - 4.0).abs() < 1e-10);
    }
}
