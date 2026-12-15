// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l068_2__superstrings.rs bytes=11723 sha256=9abf835865a7df1ad33a6b5089698204f93bcc4de53783cf2b6fb8698f141599
//! # Superstring Types: Five Consistent Theories
//! status: Coal
//! invariance_level: Tier 8
//!
//! Implements the five consistent superstring theories in 10D,
//! their properties (SUSY, gauge groups, chirality), and the
//! dualities (S, T) connecting them. Green-Schwarz anomaly
//! cancellation uniquely fixes the gauge groups.
//!
//! ## Mathematical Content
//!
//! **Five Superstring Theories (all in D=10):**
//!   Type IIA: N=2 non-chiral, no gauge group
//!   Type IIB: N=2 chiral, self-dual RR 5-form, no gauge group
//!   Heterotic E8xE8: N=1, gauge group E8 x E8
//!   Heterotic SO(32): N=1, gauge group SO(32)
//!   Type I: N=1 unoriented open+closed, gauge group SO(32)
//!
//! **Anomaly Cancellation (Green-Schwarz):**
//!   Gravitational + gauge anomalies cancel only for:
//!   SO(32) and E8 x E8 (dim = 496 = 2 * 248 or 32*31/2).
//!
//! **Dualities:**
//!   S-duality: g_s <-> 1/g_s (involution)
//!   T-duality: R <-> alpha'/R, IIA <-> IIB (involution)
//!
//! ## Composition from Tower
//!
//! - L068: String theory basics (bosonic string, Nambu-Goto, critical dim)
//! - L068_1: M-theory (unification of all 5)

// ============================================================================
// Superstring Theory Catalog
// ============================================================================

/// Critical dimension for superstrings.
pub const SUPERSTRING_DIMENSION: u32 = 10;

/// Critical central charge for the matter sector of superstrings.
/// c_matter = 3*D/2 = 15 for D=10 (with worldsheet SUSY).
pub const SUPERSTRING_CRITICAL_CENTRAL_CHARGE: f64 = 15.0;

/// Number of consistent superstring theories.
pub const NUM_SUPERSTRING_THEORIES: u32 = 5;

/// The five consistent superstring theories.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SuperstringType {
    /// Type IIA: N=(1,1) non-chiral, massless RR: C_1, C_3
    TypeIIA,
    /// Type IIB: N=(2,0) chiral, massless RR: C_0, C_2, C_4 (self-dual)
    TypeIIB,
    /// Heterotic with E8 x E8 gauge group
    HeteroticE8E8,
    /// Heterotic with SO(32) gauge group
    HeteroticSO32,
    /// Type I: unoriented open + closed strings, SO(32) gauge group
    TypeI,
}

impl SuperstringType {
    /// Spacetime dimension (always 10 for superstrings).
    pub fn dimension(self) -> u32 {
        SUPERSTRING_DIMENSION
    }

    /// Number of spacetime supersymmetries (N).
    pub fn susy_count(self) -> u32 {
        match self {
            SuperstringType::TypeIIA | SuperstringType::TypeIIB => 2,
            SuperstringType::HeteroticE8E8
            | SuperstringType::HeteroticSO32
            | SuperstringType::TypeI => 1,
        }
    }

    /// Is the theory chiral (parity-violating)?
    pub fn is_chiral(self) -> bool {
        match self {
            SuperstringType::TypeIIB => true,
            SuperstringType::HeteroticE8E8
            | SuperstringType::HeteroticSO32
            | SuperstringType::TypeI => true,
            SuperstringType::TypeIIA => false,
        }
    }

    /// Gauge group dimension (0 for Type II which have no gauge group).
    pub fn gauge_dimension(self) -> u32 {
        match self {
            SuperstringType::TypeIIA | SuperstringType::TypeIIB => 0,
            SuperstringType::HeteroticE8E8 => 496, // 2 * 248
            SuperstringType::HeteroticSO32 | SuperstringType::TypeI => 496, // 32*31/2
        }
    }

    /// Gauge group name.
    pub fn gauge_group(self) -> &'static str {
        match self {
            SuperstringType::TypeIIA | SuperstringType::TypeIIB => "none",
            SuperstringType::HeteroticE8E8 => "E8 x E8",
            SuperstringType::HeteroticSO32 => "SO(32)",
            SuperstringType::TypeI => "SO(32)",
        }
    }

    /// Does this theory contain open strings?
    pub fn has_open_strings(self) -> bool {
        matches!(self, SuperstringType::TypeI)
    }

    /// Is this theory oriented?
    pub fn is_oriented(self) -> bool {
        !matches!(self, SuperstringType::TypeI)
    }

    /// Does this theory have a tachyon in its spectrum?
    /// All superstring theories are tachyon-free (unlike the bosonic string).
    pub fn has_tachyon(self) -> bool {
        false
    }

    /// Does Type IIB have a self-dual RR form?
    pub fn has_self_dual_form(self) -> bool {
        matches!(self, SuperstringType::TypeIIB)
    }
}

// ============================================================================
// Anomaly Cancellation
// ============================================================================

/// Green-Schwarz anomaly cancellation requirement.
///
/// In 10D with N=1 SUSY, gravitational + gauge anomalies cancel iff
/// the gauge group has dimension 496.
///
/// Only two groups satisfy this:
///   SO(32): dim = 32*31/2 = 496
///   E8 x E8: dim = 2*248 = 496
pub const ANOMALY_FREE_GAUGE_DIM: u32 = 496;

/// Check if a gauge group dimension satisfies anomaly cancellation.
pub fn anomaly_cancellation_satisfied(gauge_dim: u32) -> bool {
    gauge_dim == ANOMALY_FREE_GAUGE_DIM
}

/// Verify anomaly cancellation for SO(N).
/// dim SO(N) = N(N-1)/2 = 496 when N = 32.
pub fn so_n_dimension(n: u32) -> u32 {
    n * (n - 1) / 2
}

/// Verify anomaly cancellation for E8 x E8.
/// dim E8 = 248, so dim(E8 x E8) = 496.
pub fn e8_x_e8_dimension() -> u32 {
    2 * 248
}

// ============================================================================
// Dualities
// ============================================================================

/// S-duality: maps g_s -> 1/g_s (strong-weak duality).
///
/// S-duality is an involution: applying it twice returns to the original.
pub fn s_duality(g_s: f64) -> f64 {
    if g_s == 0.0 {
        return f64::INFINITY;
    }
    1.0 / g_s
}

/// T-duality: maps R -> alpha'/R (large-small radius duality).
///
/// T-duality is an involution: applying it twice returns to the original.
/// Under T-duality: Type IIA <-> Type IIB.
pub fn t_duality(r: f64, alpha_prime: f64) -> f64 {
    if r == 0.0 {
        return f64::INFINITY;
    }
    alpha_prime / r
}

/// S-duality pairs.
pub fn s_dual_pair(theory: SuperstringType) -> Option<SuperstringType> {
    match theory {
        // Type IIB is self-dual under S-duality
        SuperstringType::TypeIIB => Some(SuperstringType::TypeIIB),
        // Type I <-> Heterotic SO(32) under S-duality
        SuperstringType::TypeI => Some(SuperstringType::HeteroticSO32),
        SuperstringType::HeteroticSO32 => Some(SuperstringType::TypeI),
        // No simple S-duality for these
        _ => None,
    }
}

/// T-duality pairs.
pub fn t_dual_pair(theory: SuperstringType) -> Option<SuperstringType> {
    match theory {
        // IIA <-> IIB under T-duality
        SuperstringType::TypeIIA => Some(SuperstringType::TypeIIB),
        SuperstringType::TypeIIB => Some(SuperstringType::TypeIIA),
        // Het E8xE8 <-> Het SO(32) under T-duality
        SuperstringType::HeteroticE8E8 => Some(SuperstringType::HeteroticSO32),
        SuperstringType::HeteroticSO32 => Some(SuperstringType::HeteroticE8E8),
        // Type I: T-duality gives Type I' (T-dual Type I), not in our basic catalog
        SuperstringType::TypeI => None,
    }
}

// ============================================================================
// Central Charge and Consistency
// ============================================================================

/// Compute matter central charge for D-dimensional superstring.
/// c_matter = 3*D/2 (with worldsheet SUSY, each dimension contributes 3/2).
pub fn matter_central_charge(d: u32) -> f64 {
    1.5 * d as f64
}

/// H1 obstruction: deviation from critical central charge.
/// H1 = |c_matter - 15| — must be zero for consistent superstrings.
pub fn h1_central_charge(d: u32) -> f64 {
    (matter_central_charge(d) - SUPERSTRING_CRITICAL_CENTRAL_CHARGE).abs()
}

/// Massless spectrum: all superstrings are tachyon-free.
/// The bosonic string has M^2 < 0 ground state; GSO projection removes it.
pub fn is_tachyon_free(theory: SuperstringType) -> bool {
    !theory.has_tachyon()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_five_in_10d() {
        let theories = [
            SuperstringType::TypeIIA,
            SuperstringType::TypeIIB,
            SuperstringType::HeteroticE8E8,
            SuperstringType::HeteroticSO32,
            SuperstringType::TypeI,
        ];
        for t in &theories {
            assert_eq!(t.dimension(), 10, "{:?} should be in 10D", t);
        }
        assert_eq!(theories.len(), NUM_SUPERSTRING_THEORIES as usize);
    }

    #[test]
    fn test_s_duality_involution() {
        let g = 0.3;
        let g_dual = s_duality(g);
        let g_back = s_duality(g_dual);
        assert!(
            (g - g_back).abs() < 1e-14,
            "S-duality must be involution: {} -> {} -> {}",
            g,
            g_dual,
            g_back
        );
    }

    #[test]
    fn test_t_duality_involution() {
        let r = 2.0;
        let alpha_prime = 1.0;
        let r_dual = t_duality(r, alpha_prime);
        let r_back = t_duality(r_dual, alpha_prime);
        assert!(
            (r - r_back).abs() < 1e-14,
            "T-duality must be involution: {} -> {} -> {}",
            r,
            r_dual,
            r_back
        );
    }

    #[test]
    fn test_anomaly_cancellation_so32_e8e8() {
        // SO(32): dim = 32*31/2 = 496
        assert_eq!(so_n_dimension(32), 496);
        assert!(anomaly_cancellation_satisfied(so_n_dimension(32)));

        // E8 x E8: dim = 496
        assert_eq!(e8_x_e8_dimension(), 496);
        assert!(anomaly_cancellation_satisfied(e8_x_e8_dimension()));

        // Wrong gauge group: SO(16) has dim 120, not anomaly-free
        assert!(!anomaly_cancellation_satisfied(so_n_dimension(16)));
    }

    #[test]
    fn test_no_tachyon_in_superstrings() {
        let theories = [
            SuperstringType::TypeIIA,
            SuperstringType::TypeIIB,
            SuperstringType::HeteroticE8E8,
            SuperstringType::HeteroticSO32,
            SuperstringType::TypeI,
        ];
        for t in &theories {
            assert!(is_tachyon_free(*t), "{:?} must be tachyon-free", t);
        }
    }

    #[test]
    fn test_type_iib_self_dual() {
        assert!(SuperstringType::TypeIIB.has_self_dual_form());
        assert_eq!(
            s_dual_pair(SuperstringType::TypeIIB),
            Some(SuperstringType::TypeIIB)
        );
    }

    #[test]
    fn test_exactly_five_theories() {
        assert_eq!(NUM_SUPERSTRING_THEORIES, 5);
    }

    #[test]
    fn test_h1_central_charge_at_d10() {
        let h1 = h1_central_charge(10);
        assert!(h1 < 1e-14, "H1 should be 0 at D=10, got {}", h1);
    }

    #[test]
    fn test_h1_central_charge_away_from_d10() {
        let h1 = h1_central_charge(4);
        assert!(h1 > 0.0, "H1 should be positive away from D=10");
    }

    #[test]
    fn test_t_duality_iia_iib() {
        assert_eq!(
            t_dual_pair(SuperstringType::TypeIIA),
            Some(SuperstringType::TypeIIB)
        );
        assert_eq!(
            t_dual_pair(SuperstringType::TypeIIB),
            Some(SuperstringType::TypeIIA)
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l068_2__superstrings.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__superstrings.rs bytes=6760 sha256=99e352afff5297c21e18be0ba8b851b201b8ad01af820f6318b57d395cfb2479


pub const SUPERSTRING_DIMENSION: u32 = 10;

pub const SUPERSTRING_CRITICAL_CENTRAL_CHARGE: f64 = 15.0;

pub const NUM_SUPERSTRING_THEORIES: u32 = 5;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SuperstringType {
    TypeIIA,
    TypeIIB,
    HeteroticE8E8,
    HeteroticSO32,
    TypeI,
}

impl SuperstringType {
    pub fn dimension(self) -> u32 {
        SUPERSTRING_DIMENSION
    }

    pub fn susy_count(self) -> u32 {
        match self {
            SuperstringType::TypeIIA | SuperstringType::TypeIIB => 2,
            SuperstringType::HeteroticE8E8
            | SuperstringType::HeteroticSO32
            | SuperstringType::TypeI => 1,
        }
    }

    pub fn is_chiral(self) -> bool {
        match self {
            SuperstringType::TypeIIB => true,
            SuperstringType::HeteroticE8E8
            | SuperstringType::HeteroticSO32
            | SuperstringType::TypeI => true,
            SuperstringType::TypeIIA => false,
        }
    }

    pub fn gauge_dimension(self) -> u32 {
        match self {
            SuperstringType::TypeIIA | SuperstringType::TypeIIB => 0,
            SuperstringType::HeteroticE8E8 => 496, // 2 * 248
            SuperstringType::HeteroticSO32 | SuperstringType::TypeI => 496, // 32*31/2
        }
    }

    pub fn gauge_group(self) -> &'static str {
        match self {
            SuperstringType::TypeIIA | SuperstringType::TypeIIB => "none",
            SuperstringType::HeteroticE8E8 => "E8 x E8",
            SuperstringType::HeteroticSO32 => "SO(32)",
            SuperstringType::TypeI => "SO(32)",
        }
    }

    pub fn has_open_strings(self) -> bool {
        matches!(self, SuperstringType::TypeI)
    }

    pub fn is_oriented(self) -> bool {
        !matches!(self, SuperstringType::TypeI)
    }

    pub fn has_tachyon(self) -> bool {
        false
    }

    pub fn has_self_dual_form(self) -> bool {
        matches!(self, SuperstringType::TypeIIB)
    }
}

pub const ANOMALY_FREE_GAUGE_DIM: u32 = 496;

pub fn anomaly_cancellation_satisfied(gauge_dim: u32) -> bool {
    gauge_dim == ANOMALY_FREE_GAUGE_DIM
}

pub fn so_n_dimension(n: u32) -> u32 {
    n * (n - 1) / 2
}

pub fn e8_x_e8_dimension() -> u32 {
    2 * 248
}

pub fn s_duality(g_s: f64) -> f64 {
    if g_s == 0.0 {
        return f64::INFINITY;
    }
    1.0 / g_s
}

pub fn t_duality(r: f64, alpha_prime: f64) -> f64 {
    if r == 0.0 {
        return f64::INFINITY;
    }
    alpha_prime / r
}

pub fn s_dual_pair(theory: SuperstringType) -> Option<SuperstringType> {
    match theory {
        SuperstringType::TypeIIB => Some(SuperstringType::TypeIIB),
        SuperstringType::TypeI => Some(SuperstringType::HeteroticSO32),
        SuperstringType::HeteroticSO32 => Some(SuperstringType::TypeI),
        _ => None,
    }
}

pub fn t_dual_pair(theory: SuperstringType) -> Option<SuperstringType> {
    match theory {
        SuperstringType::TypeIIA => Some(SuperstringType::TypeIIB),
        SuperstringType::TypeIIB => Some(SuperstringType::TypeIIA),
        SuperstringType::HeteroticE8E8 => Some(SuperstringType::HeteroticSO32),
        SuperstringType::HeteroticSO32 => Some(SuperstringType::HeteroticE8E8),
        SuperstringType::TypeI => None,
    }
}

pub fn matter_central_charge(d: u32) -> f64 {
    1.5 * d as f64
}

pub fn h1_central_charge(d: u32) -> f64 {
    (matter_central_charge(d) - SUPERSTRING_CRITICAL_CENTRAL_CHARGE).abs()
}

pub fn is_tachyon_free(theory: SuperstringType) -> bool {
    !theory.has_tachyon()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_five_in_10d() {
        let theories = [
            SuperstringType::TypeIIA,
            SuperstringType::TypeIIB,
            SuperstringType::HeteroticE8E8,
            SuperstringType::HeteroticSO32,
            SuperstringType::TypeI,
        ];
        for t in &theories {
            assert_eq!(t.dimension(), 10, "{:?} should be in 10D", t);
        }
        assert_eq!(theories.len(), NUM_SUPERSTRING_THEORIES as usize);
    }

    #[test]
    fn test_s_duality_involution() {
        let g = 0.3;
        let g_dual = s_duality(g);
        let g_back = s_duality(g_dual);
        assert!(
            (g - g_back).abs() < 1e-14,
            "S-duality must be involution: {} -> {} -> {}",
            g,
            g_dual,
            g_back
        );
    }

    #[test]
    fn test_t_duality_involution() {
        let r = 2.0;
        let alpha_prime = 1.0;
        let r_dual = t_duality(r, alpha_prime);
        let r_back = t_duality(r_dual, alpha_prime);
        assert!(
            (r - r_back).abs() < 1e-14,
            "T-duality must be involution: {} -> {} -> {}",
            r,
            r_dual,
            r_back
        );
    }

    #[test]
    fn test_anomaly_cancellation_so32_e8e8() {
        assert_eq!(so_n_dimension(32), 496);
        assert!(anomaly_cancellation_satisfied(so_n_dimension(32)));

        assert_eq!(e8_x_e8_dimension(), 496);
        assert!(anomaly_cancellation_satisfied(e8_x_e8_dimension()));

        assert!(!anomaly_cancellation_satisfied(so_n_dimension(16)));
    }

    #[test]
    fn test_no_tachyon_in_superstrings() {
        let theories = [
            SuperstringType::TypeIIA,
            SuperstringType::TypeIIB,
            SuperstringType::HeteroticE8E8,
            SuperstringType::HeteroticSO32,
            SuperstringType::TypeI,
        ];
        for t in &theories {
            assert!(is_tachyon_free(*t), "{:?} must be tachyon-free", t);
        }
    }

    #[test]
    fn test_type_iib_self_dual() {
        assert!(SuperstringType::TypeIIB.has_self_dual_form());
        assert_eq!(
            s_dual_pair(SuperstringType::TypeIIB),
            Some(SuperstringType::TypeIIB)
        );
    }

    #[test]
    fn test_exactly_five_theories() {
        assert_eq!(NUM_SUPERSTRING_THEORIES, 5);
    }

    #[test]
    fn test_h1_central_charge_at_d10() {
        let h1 = h1_central_charge(10);
        assert!(h1 < 1e-14, "H1 should be 0 at D=10, got {}", h1);
    }

    #[test]
    fn test_h1_central_charge_away_from_d10() {
        let h1 = h1_central_charge(4);
        assert!(h1 > 0.0, "H1 should be positive away from D=10");
    }

    #[test]
    fn test_t_duality_iia_iib() {
        assert_eq!(
            t_dual_pair(SuperstringType::TypeIIA),
            Some(SuperstringType::TypeIIB)
        );
        assert_eq!(
            t_dual_pair(SuperstringType::TypeIIB),
            Some(SuperstringType::TypeIIA)
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__superstrings.rs
