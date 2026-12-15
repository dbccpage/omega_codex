// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l068_1__m_theory.rs bytes=13240 sha256=eefc28c7d5ad339c7989ae3ec9f66e5c46edf96ccfb2262c25be8921b65a5fcc
//! # M-Theory: 11D Supergravity and M-Branes
//! status: Coal
//! invariance_level: Tier 8
//!
//! Models M-theory as the unique maximally supersymmetric theory in 11
//! dimensions, with M2 and M5 branes related by electromagnetic duality,
//! compactification to Type IIA and Heterotic E8xE8, and Calabi-Yau
//! phenomenology for particle physics.
//!
//! ## Mathematical Content
//!
//! **11D Uniqueness:**
//!   Maximal SUSY in d=11 (d=12 would require spin > 2 = no gravity).
//!   32 supercharges, unique theory.
//!
//! **M-Branes:**
//!   M2-brane: 2+1 dimensional, tension T_2 ~ 1/l_P^3
//!   M5-brane: 5+1 dimensional, tension T_5 ~ 1/l_P^6
//!   Electromagnetic duality: d*F_4 = F_7 relates M2 and M5.
//!
//! **Compactification:**
//!   M-theory on S^1 -> Type IIA: g_s = (R/l_P)^{3/2}, l_s = l_P^{3/2}/R^{1/2}
//!   M-theory on S^1/Z_2 -> Heterotic E8xE8 (Horava-Witten)
//!
//! **SUSY Balance:**
//!   Graviton (44) + 3-form (84) = 128 bosonic dof
//!   Gravitino = 128 fermionic dof
//!   SUSY: 128 = 128
//!
//! ## Composition from Tower
//!
//! - L068: String theory (Nambu-Goto, critical dimensions, T-duality)
//! - L068_2: Five superstring types (all limits of M-theory)

// ============================================================================
// 11D Supergravity
// ============================================================================

/// The unique dimension for maximal supergravity.
/// d = 11: highest dimension allowing a consistent supergravity
/// with spins <= 2 (no higher-spin fields needed).
pub const M_THEORY_DIMENSION: u32 = 11;

/// Number of supercharges in 11D SUGRA.
pub const SUPERCHARGES: u32 = 32;

/// Bosonic degrees of freedom in 11D SUGRA.
///
/// Graviton g_{MN}: symmetric traceless = D(D-3)/2 = 11*8/2 = 44
/// 3-form A_{MNP}: D(D-1)(D-2)/6 - gauge = C(D-2,3) = C(9,3) = 84
/// Total = 44 + 84 = 128
pub const BOSONIC_DOF: u32 = 128;

/// Fermionic degrees of freedom in 11D SUGRA.
///
/// Gravitino psi_M: (D-3) * 2^{[D/2]-1} = 8 * 16 = 128
pub const FERMIONIC_DOF: u32 = 128;

/// Check SUSY balance: bosonic dof = fermionic dof.
pub fn susy_balanced() -> bool {
    BOSONIC_DOF == FERMIONIC_DOF
}

/// H1 obstruction: SUSY breaking measure.
/// H1 = |bosonic_dof - fermionic_dof| = 0 in exact SUSY.
pub fn h1_susy_breaking(bosonic: u32, fermionic: u32) -> f64 {
    (bosonic as f64 - fermionic as f64).abs()
}

/// Decomposition of 11D graviton into representations.
#[derive(Debug, Clone)]
pub struct SUGRASpectrum {
    /// Graviton dof.
    pub graviton: u32,
    /// 3-form dof.
    pub three_form: u32,
    /// Gravitino dof.
    pub gravitino: u32,
}

impl SUGRASpectrum {
    /// The unique 11D SUGRA spectrum.
    pub fn eleven_d() -> Self {
        Self {
            graviton: 44,
            three_form: 84,
            gravitino: FERMIONIC_DOF,
        }
    }

    pub fn total_bosonic(&self) -> u32 {
        self.graviton + self.three_form
    }

    pub fn total_fermionic(&self) -> u32 {
        self.gravitino
    }

    pub fn is_susy(&self) -> bool {
        self.total_bosonic() == self.total_fermionic()
    }
}

// ============================================================================
// M-Branes
// ============================================================================

/// M-brane types in M-theory.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MBrane {
    /// M2-brane: 2+1 dimensional membrane.
    /// Couples electrically to the 3-form C_3.
    M2,
    /// M5-brane: 5+1 dimensional fivebrane.
    /// Couples magnetically to the 3-form (via dual 6-form C_6).
    M5,
}

impl MBrane {
    /// Spatial dimension of the brane (p in "Mp-brane").
    pub fn spatial_dimension(self) -> u32 {
        match self {
            MBrane::M2 => 2,
            MBrane::M5 => 5,
        }
    }

    /// Worldvolume dimension = p + 1.
    pub fn worldvolume_dimension(self) -> u32 {
        self.spatial_dimension() + 1
    }

    /// The form degree that this brane couples to.
    /// M2 couples to C_3 (electrically), M5 couples to C_6 (magnetically).
    pub fn coupling_form_degree(self) -> u32 {
        self.spatial_dimension() + 1
    }

    /// Electromagnetic dual: M2 <-> M5.
    ///
    /// In 11D: dF_4 = *F_7, where F_4 = dC_3 and F_7 = dC_6.
    /// The 4-form and 7-form are Hodge duals in 11D: 4 + 7 = 11.
    pub fn em_dual(self) -> Self {
        match self {
            MBrane::M2 => MBrane::M5,
            MBrane::M5 => MBrane::M2,
        }
    }
}

/// Check electromagnetic duality: form degrees sum to spacetime dimension.
/// p+1 + (D-p-3) + 2 = D  =>  (p+1) + dual_degree = D
/// For M2: 3 + 6 = 9... but in terms of field strengths: 4 + 7 = 11.
pub fn em_duality_check(brane: MBrane) -> bool {
    let f_degree = brane.coupling_form_degree() + 1; // field strength
    let dual_f_degree = brane.em_dual().coupling_form_degree() + 1;
    f_degree + dual_f_degree == M_THEORY_DIMENSION
}

/// Tension scaling: T_p ~ 1/l_P^{p+1}
/// The ratio T_5/T_2 = l_P^3/l_P^6 = 1/l_P^3 encodes the duality.
pub fn brane_tension_power(brane: MBrane) -> u32 {
    brane.spatial_dimension() + 1
}

// ============================================================================
// Compactification
// ============================================================================

/// M-theory compactified on S^1 gives Type IIA string theory.
///
/// Relations (l_P = 11D Planck length, R = S^1 radius):
///   g_s = (R/l_P)^{3/2}     (string coupling)
///   l_s = l_P^{3/2} / R^{1/2}  (string length)
///   M2 wrapped on S^1 -> fundamental string
///   M2 unwrapped -> D2 brane
///   M5 wrapped on S^1 -> D4 brane
///   M5 unwrapped -> NS5 brane
#[derive(Debug, Clone)]
pub struct TypeIIAFromM {
    pub string_coupling: f64,
    pub string_length: f64,
}

impl TypeIIAFromM {
    /// Compute Type IIA parameters from M-theory compactification radius.
    /// g_s = (R/l_P)^{3/2}, l_s = l_P * (l_P/R)^{1/2}
    pub fn from_m_theory(r_over_lp: f64) -> Self {
        Self {
            string_coupling: r_over_lp.powf(1.5),
            string_length: r_over_lp.powf(-0.5),
        }
    }
}

/// Horava-Witten: M-theory on S^1/Z_2 gives Heterotic E8xE8.
///
/// The two boundaries each carry an E8 gauge group.
/// This provides a top-down derivation of the E8xE8 gauge group.
pub struct HoravaWitten;

impl HoravaWitten {
    /// Rank of each boundary gauge group.
    pub fn boundary_gauge_rank() -> u32 {
        8 // E8 has rank 8
    }

    /// Dimension of each E8 gauge group.
    pub fn e8_dimension() -> u32 {
        248
    }

    /// Total gauge group dimension = dim(E8) + dim(E8).
    pub fn total_gauge_dimension() -> u32 {
        2 * Self::e8_dimension()
    }
}

// ============================================================================
// Calabi-Yau Compactification
// ============================================================================

/// Calabi-Yau compactification for realistic particle physics.
///
/// M-theory on CY3 x R^{4,1} or CY3 x S^1 x R^{3,1} -> 4D physics.
/// Number of generations = |chi(CY3)| / 2 where chi = Euler characteristic.
///
/// For the Standard Model: need 3 generations -> |chi| = 6.
#[derive(Debug, Clone)]
pub struct CalabiYau {
    /// Hodge number h^{1,1} (Kahler moduli).
    pub h11: u32,
    /// Hodge number h^{2,1} (complex structure moduli).
    pub h21: u32,
}

impl CalabiYau {
    /// Euler characteristic chi = 2*(h^{1,1} - h^{2,1}).
    pub fn euler_characteristic(&self) -> i32 {
        2 * (self.h11 as i32 - self.h21 as i32)
    }

    /// Number of generations = |chi| / 2 = |h^{1,1} - h^{2,1}|.
    pub fn generations(&self) -> u32 {
        (self.h11 as i32 - self.h21 as i32).unsigned_abs()
    }

    /// Total number of moduli = h^{1,1} + h^{2,1}.
    pub fn moduli_count(&self) -> u32 {
        self.h11 + self.h21
    }

    /// Hodge diamond relation: chi = 2 + 2*h^{1,1} - 2*h^{2,1}... wait,
    /// for CY3: chi = 2*(h^{1,1} - h^{2,1}).
    /// This is because h^{0,0} = h^{3,3} = 1, h^{3,0} = h^{0,3} = 1,
    /// and chi = sum (-1)^{p+q} h^{p,q}.
    pub fn euler_from_hodge(&self) -> i32 {
        2 * (self.h11 as i32 - self.h21 as i32)
    }
}

// ============================================================================
// Duality Web
// ============================================================================

/// The 5 superstring theories + M-theory connected by dualities.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StringTheory {
    TypeIIA,
    TypeIIB,
    HeteroticE8E8,
    HeteroticSO32,
    TypeI,
    MTheory,
}

/// A duality connecting two theories.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Duality {
    /// S-duality: g_s <-> 1/g_s
    S,
    /// T-duality: R <-> alpha'/R
    T,
    /// Compactification on a circle
    Compactification,
    /// Orbifold S^1/Z_2 (Horava-Witten)
    Orbifold,
}

/// Duality connections in the web.
pub fn duality_web() -> Vec<(StringTheory, StringTheory, Duality)> {
    vec![
        // M-theory compactifications
        (
            StringTheory::MTheory,
            StringTheory::TypeIIA,
            Duality::Compactification,
        ),
        (
            StringTheory::MTheory,
            StringTheory::HeteroticE8E8,
            Duality::Orbifold,
        ),
        // T-dualities
        (StringTheory::TypeIIA, StringTheory::TypeIIB, Duality::T),
        (
            StringTheory::HeteroticE8E8,
            StringTheory::HeteroticSO32,
            Duality::T,
        ),
        // S-dualities
        (StringTheory::TypeIIB, StringTheory::TypeIIB, Duality::S), // self-dual
        (StringTheory::TypeI, StringTheory::HeteroticSO32, Duality::S),
    ]
}

/// Check that the duality web connects all 5 string theories + M-theory.
pub fn duality_web_complete() -> bool {
    let web = duality_web();
    let mut reachable = std::collections::HashSet::new();
    let mut frontier = vec![StringTheory::MTheory];
    reachable.insert(StringTheory::MTheory);

    while let Some(current) = frontier.pop() {
        for (a, b, _) in &web {
            if *a == current && !reachable.contains(b) {
                reachable.insert(*b);
                frontier.push(*b);
            }
            if *b == current && !reachable.contains(a) {
                reachable.insert(*a);
                frontier.push(*a);
            }
        }
    }

    reachable.len() == 6 // 5 string theories + M-theory
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dimension_is_11() {
        assert_eq!(M_THEORY_DIMENSION, 11);
    }

    #[test]
    fn test_susy_balance_128_equals_128() {
        assert!(susy_balanced());
        assert_eq!(BOSONIC_DOF, 128);
        assert_eq!(FERMIONIC_DOF, 128);

        let spectrum = SUGRASpectrum::eleven_d();
        assert!(spectrum.is_susy());
        assert_eq!(spectrum.graviton + spectrum.three_form, 128);
        assert_eq!(spectrum.gravitino, 128);
    }

    #[test]
    fn test_h1_susy_zero_in_exact_susy() {
        let h1 = h1_susy_breaking(BOSONIC_DOF, FERMIONIC_DOF);
        assert!(h1 < 1e-10, "H1 should be 0 for exact SUSY, got {}", h1);
    }

    #[test]
    fn test_calabi_yau_3_generations() {
        // Standard example: chi = 6 -> 3 generations
        let cy = CalabiYau { h11: 19, h21: 16 };
        assert_eq!(cy.generations(), 3);
        assert_eq!(cy.euler_characteristic(), 6);
    }

    #[test]
    fn test_euler_hodge_relation() {
        let cy = CalabiYau { h11: 10, h21: 7 };
        assert_eq!(cy.euler_characteristic(), cy.euler_from_hodge());
    }

    #[test]
    fn test_m2_m5_em_duality() {
        // M2 and M5 are electromagnetic duals
        assert_eq!(MBrane::M2.em_dual(), MBrane::M5);
        assert_eq!(MBrane::M5.em_dual(), MBrane::M2);

        // Field strength degrees sum to 11
        assert!(em_duality_check(MBrane::M2));
        assert!(em_duality_check(MBrane::M5));
    }

    #[test]
    fn test_duality_web_completeness() {
        assert!(
            duality_web_complete(),
            "Duality web should connect all 6 theories"
        );
    }

    #[test]
    fn test_type_iia_from_m_theory() {
        // Weak coupling: R >> l_P -> g_s >> 1 (strong IIA)
        let iia = TypeIIAFromM::from_m_theory(2.0);
        assert!(iia.string_coupling > 1.0);

        // Small radius: R << l_P -> g_s << 1 (weak IIA)
        let iia_weak = TypeIIAFromM::from_m_theory(0.1);
        assert!(iia_weak.string_coupling < 1.0);
    }

    #[test]
    fn test_horava_witten_e8() {
        assert_eq!(HoravaWitten::e8_dimension(), 248);
        assert_eq!(HoravaWitten::total_gauge_dimension(), 496);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l068_1__m_theory.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__m_theory.rs bytes=6736 sha256=a132da17d5ffab7b1b92a78093314e4367b5d17bcd0f9c39ed1b9824bdf9195c


pub const M_THEORY_DIMENSION: u32 = 11;

pub const SUPERCHARGES: u32 = 32;

pub const BOSONIC_DOF: u32 = 128;

pub const FERMIONIC_DOF: u32 = 128;

pub fn susy_balanced() -> bool {
    BOSONIC_DOF == FERMIONIC_DOF
}

pub fn h1_susy_breaking(bosonic: u32, fermionic: u32) -> f64 {
    (bosonic as f64 - fermionic as f64).abs()
}

#[derive(Debug, Clone)]
pub struct SUGRASpectrum {
    pub graviton: u32,
    pub three_form: u32,
    pub gravitino: u32,
}

impl SUGRASpectrum {
    pub fn eleven_d() -> Self {
        Self {
            graviton: 44,
            three_form: 84,
            gravitino: FERMIONIC_DOF,
        }
    }

    pub fn total_bosonic(&self) -> u32 {
        self.graviton + self.three_form
    }

    pub fn total_fermionic(&self) -> u32 {
        self.gravitino
    }

    pub fn is_susy(&self) -> bool {
        self.total_bosonic() == self.total_fermionic()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MBrane {
    M2,
    M5,
}

impl MBrane {
    pub fn spatial_dimension(self) -> u32 {
        match self {
            MBrane::M2 => 2,
            MBrane::M5 => 5,
        }
    }

    pub fn worldvolume_dimension(self) -> u32 {
        self.spatial_dimension() + 1
    }

    pub fn coupling_form_degree(self) -> u32 {
        self.spatial_dimension() + 1
    }

    pub fn em_dual(self) -> Self {
        match self {
            MBrane::M2 => MBrane::M5,
            MBrane::M5 => MBrane::M2,
        }
    }
}

pub fn em_duality_check(brane: MBrane) -> bool {
    let f_degree = brane.coupling_form_degree() + 1; // field strength
    let dual_f_degree = brane.em_dual().coupling_form_degree() + 1;
    f_degree + dual_f_degree == M_THEORY_DIMENSION
}

pub fn brane_tension_power(brane: MBrane) -> u32 {
    brane.spatial_dimension() + 1
}

#[derive(Debug, Clone)]
pub struct TypeIIAFromM {
    pub string_coupling: f64,
    pub string_length: f64,
}

impl TypeIIAFromM {
    pub fn from_m_theory(r_over_lp: f64) -> Self {
        Self {
            string_coupling: r_over_lp.powf(1.5),
            string_length: r_over_lp.powf(-0.5),
        }
    }
}

pub struct HoravaWitten;

impl HoravaWitten {
    pub fn boundary_gauge_rank() -> u32 {
        8 // E8 has rank 8
    }

    pub fn e8_dimension() -> u32 {
        248
    }

    pub fn total_gauge_dimension() -> u32 {
        2 * Self::e8_dimension()
    }
}

#[derive(Debug, Clone)]
pub struct CalabiYau {
    pub h11: u32,
    pub h21: u32,
}

impl CalabiYau {
    pub fn euler_characteristic(&self) -> i32 {
        2 * (self.h11 as i32 - self.h21 as i32)
    }

    pub fn generations(&self) -> u32 {
        (self.h11 as i32 - self.h21 as i32).unsigned_abs()
    }

    pub fn moduli_count(&self) -> u32 {
        self.h11 + self.h21
    }

    pub fn euler_from_hodge(&self) -> i32 {
        2 * (self.h11 as i32 - self.h21 as i32)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StringTheory {
    TypeIIA,
    TypeIIB,
    HeteroticE8E8,
    HeteroticSO32,
    TypeI,
    MTheory,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Duality {
    S,
    T,
    Compactification,
    Orbifold,
}

pub fn duality_web() -> Vec<(StringTheory, StringTheory, Duality)> {
    vec![
        (
            StringTheory::MTheory,
            StringTheory::TypeIIA,
            Duality::Compactification,
        ),
        (
            StringTheory::MTheory,
            StringTheory::HeteroticE8E8,
            Duality::Orbifold,
        ),
        (StringTheory::TypeIIA, StringTheory::TypeIIB, Duality::T),
        (
            StringTheory::HeteroticE8E8,
            StringTheory::HeteroticSO32,
            Duality::T,
        ),
        (StringTheory::TypeIIB, StringTheory::TypeIIB, Duality::S), // self-dual
        (StringTheory::TypeI, StringTheory::HeteroticSO32, Duality::S),
    ]
}

pub fn duality_web_complete() -> bool {
    let web = duality_web();
    let mut reachable = std::collections::HashSet::new();
    let mut frontier = vec![StringTheory::MTheory];
    reachable.insert(StringTheory::MTheory);

    while let Some(current) = frontier.pop() {
        for (a, b, _) in &web {
            if *a == current && !reachable.contains(b) {
                reachable.insert(*b);
                frontier.push(*b);
            }
            if *b == current && !reachable.contains(a) {
                reachable.insert(*a);
                frontier.push(*a);
            }
        }
    }

    reachable.len() == 6 // 5 string theories + M-theory
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dimension_is_11() {
        assert_eq!(M_THEORY_DIMENSION, 11);
    }

    #[test]
    fn test_susy_balance_128_equals_128() {
        assert!(susy_balanced());
        assert_eq!(BOSONIC_DOF, 128);
        assert_eq!(FERMIONIC_DOF, 128);

        let spectrum = SUGRASpectrum::eleven_d();
        assert!(spectrum.is_susy());
        assert_eq!(spectrum.graviton + spectrum.three_form, 128);
        assert_eq!(spectrum.gravitino, 128);
    }

    #[test]
    fn test_h1_susy_zero_in_exact_susy() {
        let h1 = h1_susy_breaking(BOSONIC_DOF, FERMIONIC_DOF);
        assert!(h1 < 1e-10, "H1 should be 0 for exact SUSY, got {}", h1);
    }

    #[test]
    fn test_calabi_yau_3_generations() {
        let cy = CalabiYau { h11: 19, h21: 16 };
        assert_eq!(cy.generations(), 3);
        assert_eq!(cy.euler_characteristic(), 6);
    }

    #[test]
    fn test_euler_hodge_relation() {
        let cy = CalabiYau { h11: 10, h21: 7 };
        assert_eq!(cy.euler_characteristic(), cy.euler_from_hodge());
    }

    #[test]
    fn test_m2_m5_em_duality() {
        assert_eq!(MBrane::M2.em_dual(), MBrane::M5);
        assert_eq!(MBrane::M5.em_dual(), MBrane::M2);

        assert!(em_duality_check(MBrane::M2));
        assert!(em_duality_check(MBrane::M5));
    }

    #[test]
    fn test_duality_web_completeness() {
        assert!(
            duality_web_complete(),
            "Duality web should connect all 6 theories"
        );
    }

    #[test]
    fn test_type_iia_from_m_theory() {
        let iia = TypeIIAFromM::from_m_theory(2.0);
        assert!(iia.string_coupling > 1.0);

        let iia_weak = TypeIIAFromM::from_m_theory(0.1);
        assert!(iia_weak.string_coupling < 1.0);
    }

    #[test]
    fn test_horava_witten_e8() {
        assert_eq!(HoravaWitten::e8_dimension(), 248);
        assert_eq!(HoravaWitten::total_gauge_dimension(), 496);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__m_theory.rs
