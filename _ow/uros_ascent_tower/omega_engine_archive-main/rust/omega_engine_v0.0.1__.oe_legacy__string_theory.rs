
pub fn nambu_goto_action(tension: f64, area: f64) -> f64 {
    -tension * area
}

pub fn critical_dimension_bosonic() -> usize {
    26
}
pub fn critical_dimension_superstring() -> usize {
    10
}

pub fn string_mass_squared(n: u32, normal_order_const: f64, alpha_prime: f64) -> f64 {
    (n as f64 - normal_order_const) / alpha_prime
}

pub fn t_dual_radius(r: f64, alpha_prime: f64) -> f64 {
    alpha_prime / r
}

pub fn normal_ordering_constant(d: usize) -> f64 {
    (d as f64 - 2.0) / 24.0
}

pub fn weyl_anomaly_central_charge(d: usize) -> i32 {
    let c_matter = d as i32;
    let c_ghost = -26i32;
    c_matter + c_ghost
}

pub fn is_critical_dimension(d: usize) -> bool {
    weyl_anomaly_central_charge(d) == 0
}

pub fn conformal_weight(n: u32, d: usize) -> f64 {
    let a = normal_ordering_constant(d);
    n as f64 - a
}

pub fn tachyon_mass_squared(alpha_prime: f64, d: usize) -> f64 {
    let a = normal_ordering_constant(d);
    -a / alpha_prime
}

pub fn is_tachyon_present(d: usize) -> bool {
    let a = normal_ordering_constant(d);
    a > 0.0
}

#[derive(Debug, Clone)]
pub struct StringState {
    pub oscillator_number: u32,
    pub mass_squared: f64,
    pub conformal_weight: f64,
    pub is_tachyonic: bool,
}

impl StringState {
    pub fn new(n: u32, alpha_prime: f64, d: usize) -> Self {
        let m2 = string_mass_squared(n, normal_ordering_constant(d), alpha_prime);
        Self {
            oscillator_number: n,
            mass_squared: m2,
            conformal_weight: conformal_weight(n, d),
            is_tachyonic: m2 < 0.0,
        }
    }
}

pub fn string_spectrum(alpha_prime: f64, d: usize, max_level: u32) -> Vec<StringState> {
    (0..=max_level)
        .map(|n| StringState::new(n, alpha_prime, d))
        .collect()
}

pub fn verify_d26_tachyon() -> (bool, f64) {
    let d = 26usize;
    let alpha_prime = 1.0;

    let m2_tachyon = tachyon_mass_squared(alpha_prime, d);
    let is_tachyonic = m2_tachyon < 0.0;

    (is_tachyonic, m2_tachyon)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_critical_dim() {
        assert_eq!(critical_dimension_bosonic(), 26);
    }
    #[test]
    fn test_t_dual_involution() {
        let r = 2.0;
        let ap = 1.0;
        assert!((t_dual_radius(t_dual_radius(r, ap), ap) - r).abs() < 1e-10);
    }

    #[test]
    fn test_normal_ordering_d26() {
        let a = normal_ordering_constant(26);
        assert!(
            (a - 1.0).abs() < 1e-10,
            "Normal ordering constant for D=26 should be 1"
        );
    }

    #[test]
    fn test_weyl_anomaly_cancellation() {
        assert_eq!(
            weyl_anomaly_central_charge(26),
            0,
            "Weyl anomaly should vanish at D=26"
        );

        assert!(weyl_anomaly_central_charge(25) != 0);
        assert!(weyl_anomaly_central_charge(27) != 0);
    }

    #[test]
    fn test_critical_dimension_check() {
        assert!(is_critical_dimension(26), "D=26 should be critical");
        assert!(
            !is_critical_dimension(10),
            "D=10 is NOT critical for bosonic string"
        );
        assert!(!is_critical_dimension(4), "D=4 is NOT critical");
    }

    #[test]
    fn test_tachyon_negative_mass_squared() {
        let (is_tachyonic, m2) = verify_d26_tachyon();

        assert!(is_tachyonic, "Ground state at D=26 must be tachyonic");
        assert!(m2 < 0.0, "Tachyon m² must be negative. Got: {}", m2);
        assert!(
            (m2 - (-1.0)).abs() < 1e-10,
            "For α'=1, tachyon m² = -1. Got: {}",
            m2
        );
    }

    #[test]
    fn test_conformal_weight_d26() {

        let h0 = conformal_weight(0, 26);
        let h1 = conformal_weight(1, 26);
        let h2 = conformal_weight(2, 26);

        assert!((h0 - (-1.0)).abs() < 1e-10, "h(N=0) = -1");
        assert!((h1 - 0.0).abs() < 1e-10, "h(N=1) = 0");
        assert!((h2 - 1.0).abs() < 1e-10, "h(N=2) = 1");
    }

    #[test]
    fn test_string_spectrum_levels() {
        let spectrum = string_spectrum(1.0, 26, 3);

        assert!(spectrum[0].is_tachyonic);
        assert!((spectrum[0].mass_squared - (-1.0)).abs() < 1e-10);

        assert!(!spectrum[1].is_tachyonic);
        assert!((spectrum[1].mass_squared - 0.0).abs() < 1e-10);

        assert!(!spectrum[2].is_tachyonic);
        assert!((spectrum[2].mass_squared - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_tachyon_absent_below_d2() {
        assert!(!is_tachyon_present(2), "D=2 has no tachyon (a=0)");
        assert!(!is_tachyon_present(1), "D=1 has no tachyon (a<0)");
    }

    #[test]
    fn test_critical_dimension_derives_from_anomaly() {
        let mut critical_d = None;
        {
            let mut __iter = (1..100).into_iter();
            loop {
                match __iter.next() {
                    Some(d) => {
                        if is_critical_dimension(d) {
                            critical_d = Some(d);
                            break;
                        }
                    }
                    None => break,
                }
            }
        }
        assert_eq!(
            critical_d,
            Some(26),
            "Critical dimension should be uniquely D=26"
        );
    }
}
