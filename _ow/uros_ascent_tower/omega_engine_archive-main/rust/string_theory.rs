// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l068__string_theory.rs bytes=9598 sha256=0569f2bd047f57a9c03a3b4372a5d537b3d026072cef67f07b0dc9ed5e4cd820
//! # L068 — String Theory (Basics)
//! status: Coal
//! Strings: 1D extended objects replacing point particles. Vibration modes = particles.
//! The critical dimension d=26 (bosonic) or d=10 (superstring) where anomalies cancel.
//! Tower: down → l065 (CFT = worldsheet theory), l025 (symplectic = target space)
//! up → l069 (AdS/CFT = string theory duality)

/// String action: Nambu-Goto S = -T ∫ √(-det γ) dσdτ.
/// where γ = induced metric on worldsheet.
pub fn nambu_goto_action(tension: f64, area: f64) -> f64 {
    -tension * area
}

/// Critical dimension: d = 26 (bosonic string) from Weyl anomaly cancellation.
/// c_ghost + c_matter = 0: c_ghost = -26, c_matter = d·1 = d (free bosons).
pub fn critical_dimension_bosonic() -> usize {
    26
}
pub fn critical_dimension_superstring() -> usize {
    10
}

/// Mass spectrum: m² = (N-a)/α' where N = oscillator number, a = normal ordering const.
/// For bosonic string: zero mass at N=1 (photon), tachyon at N=0 (m²<0).
pub fn string_mass_squared(n: u32, normal_order_const: f64, alpha_prime: f64) -> f64 {
    (n as f64 - normal_order_const) / alpha_prime
}

/// T-duality: compact dimension of radius R ↔ R' = α'/R.
/// Maps winding modes ↔ momentum modes.
pub fn t_dual_radius(r: f64, alpha_prime: f64) -> f64 {
    alpha_prime / r
}

// ═══════════════════════════════════════════════════════════════════
// Bosonic String Spectrum and Tachyon
// ═══════════════════════════════════════════════════════════════════
//
// The mass spectrum of the open bosonic string is:
//   m² = (N - a) / α'
// where:
//   N = oscillator number (sum of mode excitations)
//   a = normal ordering constant (intercept)
//   α' = Regge slope
//
// For the bosonic string in critical dimension D=26:
//   a = 1 (from zeta-function regularization: a = (D-2)/24 = 24/24 = 1)
//
// Ground state (N=0): m² = (0 - 1)/α' = -1/α' < 0 → TACHYON
// First excited state (N=1): m² = 0 → massless (photon/graviton)
//
// The tachyon is unstable (negative mass squared) and indicates
// that the bosonic string vacuum is not the true vacuum.

/// Normal ordering constant for the bosonic string.
///
/// From zeta-function regularization:
///   a = (D - 2) / 24
///
/// In D = 26: a = 24/24 = 1
pub fn normal_ordering_constant(d: usize) -> f64 {
    (d as f64 - 2.0) / 24.0
}

/// Verify the critical dimension via Weyl anomaly cancellation.
///
/// The Weyl (conformal) anomaly is proportional to the total central charge:
///   c_total = c_matter + c_ghost
///
/// For free bosons in D dimensions: c_matter = D
/// For the ghost system (bc ghosts): c_ghost = -26
///
/// Anomaly cancellation requires: c_total = 0
/// Therefore: D - 26 = 0, giving D = 26.
pub fn weyl_anomaly_central_charge(d: usize) -> i32 {
    let c_matter = d as i32;
    let c_ghost = -26i32;
    c_matter + c_ghost
}

/// Check if a dimension is critical (Weyl anomaly-free).
pub fn is_critical_dimension(d: usize) -> bool {
    weyl_anomaly_central_charge(d) == 0
}

/// Conformal weight for a string state with oscillator number N.
///
/// For the open string: h = α' * m² / 4 + (oscillator contribution)
/// At the level of primary fields: h = N - a
pub fn conformal_weight(n: u32, d: usize) -> f64 {
    let a = normal_ordering_constant(d);
    n as f64 - a
}

/// Ground state tachyon mass squared (in units where α' = 1).
///
/// For N = 0: m² = -a/α' = -1/α'
/// With α' = 1: m² = -1
pub fn tachyon_mass_squared(alpha_prime: f64, d: usize) -> f64 {
    let a = normal_ordering_constant(d);
    // m² = (N - a) / α' for N = 0
    -a / alpha_prime
}

/// Check if the ground state is a tachyon (m² < 0).
pub fn is_tachyon_present(d: usize) -> bool {
    let a = normal_ordering_constant(d);
    // Ground state (N=0) has m² = -a/α' < 0 iff a > 0 iff D > 2
    a > 0.0
}

/// The string spectrum at level N.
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

/// Generate the low-lying string spectrum (first few levels).
pub fn string_spectrum(alpha_prime: f64, d: usize, max_level: u32) -> Vec<StringState> {
    (0..=max_level)
        .map(|n| StringState::new(n, alpha_prime, d))
        .collect()
}

/// Verify the bosonic string tachyon exists at D=26.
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
        // T-duality is an involution: R'' = R
        let r = 2.0;
        let ap = 1.0;
        assert!((t_dual_radius(t_dual_radius(r, ap), ap) - r).abs() < 1e-10);
    }

    // ═══ Test 34: Bosonic String Tachyon and D=26 Critical Dimension ═══

    #[test]
    fn test_normal_ordering_d26() {
        // a = (D - 2) / 24 = 24/24 = 1 for D = 26
        let a = normal_ordering_constant(26);
        assert!(
            (a - 1.0).abs() < 1e-10,
            "Normal ordering constant for D=26 should be 1"
        );
    }

    #[test]
    fn test_weyl_anomaly_cancellation() {
        // c_total = c_matter + c_ghost = D - 26
        // At D = 26: c_total = 0 (anomaly-free)
        assert_eq!(
            weyl_anomaly_central_charge(26),
            0,
            "Weyl anomaly should vanish at D=26"
        );

        // At D ≠ 26: c_total ≠ 0 (anomalous)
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
        // For D = 26, the tachyon has m² = -1/α'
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
        // At D = 26: h = N - 1
        // N = 0: h = -1 (tachyon)
        // N = 1: h = 0 (massless)
        // N = 2: h = 1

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

        // Level 0: tachyon, m² = -1
        assert!(spectrum[0].is_tachyonic);
        assert!((spectrum[0].mass_squared - (-1.0)).abs() < 1e-10);

        // Level 1: massless, m² = 0
        assert!(!spectrum[1].is_tachyonic);
        assert!((spectrum[1].mass_squared - 0.0).abs() < 1e-10);

        // Level 2: massive, m² = 1
        assert!(!spectrum[2].is_tachyonic);
        assert!((spectrum[2].mass_squared - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_tachyon_absent_below_d2() {
        // For D ≤ 2: a = (D-2)/24 ≤ 0, so m²(N=0) = -a/α' ≥ 0
        // No tachyon in D = 2 or below (but these are unphysical)
        assert!(!is_tachyon_present(2), "D=2 has no tachyon (a=0)");
        assert!(!is_tachyon_present(1), "D=1 has no tachyon (a<0)");
    }

    #[test]
    fn test_critical_dimension_derives_from_anomaly() {
        // The critical dimension D=26 is the UNIQUE dimension where
        // the Weyl anomaly vanishes for the bosonic string.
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l068__string_theory.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__string_theory.rs bytes=5442 sha256=e38e5d47088cce98a325b80190a088655c6ece47697a0218969f332605c20c15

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__string_theory.rs
