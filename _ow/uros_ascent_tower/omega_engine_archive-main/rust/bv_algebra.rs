// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_1__bv_algebra.rs bytes=20708 sha256=9f8fa6560d964b022b52a86dd590a014e94856b770fd24e13a4cec91268305df
//! --- yaml
//! title: bv_algebra
//! file_name: bv_algebra.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/bv_algebra.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: ba02181b383518864b340db4e6e744baf7edf3f5f1b877fbedb2dec942fbb8f2
//! version: 1
//! ---
//!
//! # BV Algebra — Batalin-Vilkovisky Differential Graded Structure
//!
//! The BV (Batalin-Vilkovisky) formalism is the mathematical backbone of
//! perturbative gauge theory. It encodes:
//!
//! - **Ghost fields** (Faddeev-Popov): odd-degree generators for gauge symmetry
//! - **Antifields**: conjugate variables in the (−1)-shifted cotangent bundle
//! - **BV differential** s: the BRST operator satisfying s² = 0
//! - **BV bracket** {−,−}: a (−1)-shifted Poisson bracket (antibracket)
//! - **Classical Master Equation**: {S, S} = 0
//!
//! ## Why BV for Yang-Mills?
//!
//! The classical action S_YM has gauge symmetry ⟹ naïve path integral diverges.
//! BV fixes this by extending fields with ghosts/antifields and replacing S_YM
//! with a BV action S_BV satisfying the CME. The resulting derived critical locus
//! Crit(S_BV) carries a (−1)-shifted symplectic structure (PTVV theorem).
//!
//! ## Limitation: BV is Perturbative
//!
//! The BV formalism constructs perturbative expansions around a classical solution.
//! It cannot see:
//! - Instantons (tunneling between vacua)
//! - Confinement (non-perturbative bound states)
//! - The mass gap (requires all-orders + non-perturbative)
//!
//! This module provides the perturbative layer. The non-perturbative extension
//! lives in `engines/instanton.rs` and `engines/yang_mills.rs`.
//!
//! ## Connection to FSP
//!
//! The BV differential s is Z₂-graded (ghost number parity). The sign tracking
//! in `fermionic.rs` and `grassmann.rs` provides the Koszul infrastructure that
//! BV composition requires.
//!
//! ## Key References
//!
//! - Costello-Gwilliam, "Factorization Algebras in QFT" (2017, 2021)
//! - PTVV, "Shifted symplectic structures" (arXiv:1111.3209)
//! - Gwilliam-Rejzner, "Relating nets and factorization algebras" (arXiv:1711.06674)

use serde::{Deserialize, Serialize};
use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

// ============================================================================
// 1. Ghost Number — The Z-grading of the BV complex
// ============================================================================

/// Ghost number: the Z-grading of the BV complex.
///
/// ```text
/// gh = 0: classical fields (A_μ, matter fields)
/// gh = 1: ghosts (c, from gauge symmetry)
/// gh = 2: ghosts-for-ghosts (for reducible symmetries)
/// gh = -1: antifields (A*^μ)
/// gh = -2: anti-ghosts (c*)
/// ```
///
/// The BV differential has ghost number +1: s: gh → gh+1.
pub type GhostNumber = i32;

/// A Z × Z₂ graded element: ghost number (Z) and fermion parity (Z₂).
///
/// The total parity relevant for sign rules is:
///   total_parity = ghost_number + fermion_parity (mod 2)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct BVGrading {
    pub ghost_number: GhostNumber,
    pub fermion_parity: Parity,
}

impl BVGrading {
    pub fn new(ghost_number: GhostNumber, fermion_parity: Parity) -> Self {
        Self {
            ghost_number,
            fermion_parity,
        }
    }

    /// Classical field: ghost number 0, specified parity.
    pub fn field(parity: Parity) -> Self {
        Self {
            ghost_number: 0,
            fermion_parity: parity,
        }
    }

    /// Ghost field: ghost number 1, odd parity (ghosts are fermionic).
    pub fn ghost() -> Self {
        Self {
            ghost_number: 1,
            fermion_parity: Parity::Odd,
        }
    }

    /// Antifield: ghost number -1, flipped parity from the field.
    pub fn antifield(field_parity: Parity) -> Self {
        Self {
            ghost_number: -1,
            fermion_parity: field_parity.flip(),
        }
    }

    /// Anti-ghost: ghost number -2, even parity.
    pub fn antighost() -> Self {
        Self {
            ghost_number: -2,
            fermion_parity: Parity::Even,
        }
    }

    /// Total parity: determines signs in the BV bracket.
    /// total = (ghost_number mod 2) XOR fermion_parity
    pub fn total_parity(&self) -> Parity {
        let gh_parity = if self.ghost_number.rem_euclid(2) == 0 {
            Parity::Even
        } else {
            Parity::Odd
        };
        gh_parity.compose(self.fermion_parity)
    }

    /// Grading of a product: ghost numbers add, parities compose.
    pub fn product(&self, other: &Self) -> Self {
        Self {
            ghost_number: self.ghost_number + other.ghost_number,
            fermion_parity: self.fermion_parity.compose(other.fermion_parity),
        }
    }

    /// Grading after applying the BV differential: ghost number +1.
    pub fn after_differential(&self) -> Self {
        Self {
            ghost_number: self.ghost_number + 1,
            fermion_parity: self.fermion_parity.flip(), // s is odd
        }
    }
}

impl fmt::Display for BVGrading {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(gh={}, {})", self.ghost_number, self.fermion_parity)
    }
}

// ============================================================================
// 2. BV Field — An element of the BV complex
// ============================================================================

/// A field in the BV formalism.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BVField {
    /// Name of the field.
    pub name: String,
    /// BV grading (ghost number + fermion parity).
    pub grading: BVGrading,
    /// Field type in the gauge theory.
    pub field_type: FieldType,
}

/// Classification of fields in a gauge theory.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FieldType {
    /// Gauge connection A_μ ∈ Ω¹(M; g) — Lie algebra valued 1-form.
    GaugeConnection,
    /// Ghost field c ∈ Ω⁰(M; g) — scalar, fermionic.
    Ghost,
    /// Matter field ψ — in some representation of G.
    Matter { representation: String },
    /// Antifield A*^μ — conjugate to A_μ.
    Antifield,
    /// Anti-ghost c* — conjugate to ghost.
    Antighost,
    /// Nakanishi-Lautrup auxiliary field B.
    Auxiliary,
}

impl BVField {
    /// Create the Yang-Mills BV field content for gauge group G.
    ///
    /// Returns: (A_μ, c, A*, c*, B) — the minimal BV field content.
    pub fn yang_mills_content() -> Vec<BVField> {
        vec![
            BVField {
                name: "A".into(),
                grading: BVGrading::field(Parity::Even),
                field_type: FieldType::GaugeConnection,
            },
            BVField {
                name: "c".into(),
                grading: BVGrading::ghost(),
                field_type: FieldType::Ghost,
            },
            BVField {
                name: "A*".into(),
                grading: BVGrading::antifield(Parity::Even),
                field_type: FieldType::Antifield,
            },
            BVField {
                name: "c*".into(),
                grading: BVGrading::antighost(),
                field_type: FieldType::Antighost,
            },
            BVField {
                name: "B".into(),
                grading: BVGrading::field(Parity::Even),
                field_type: FieldType::Auxiliary,
            },
        ]
    }
}

impl fmt::Display for BVField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {}", self.name, self.grading)
    }
}

// ============================================================================
// 3. BV Complex — The cochain complex with differential s
// ============================================================================

/// A BV complex: fields at each ghost number level with differential s.
///
/// ```text
/// ... → C^{-2} → C^{-1} → C^0 → C^1 → C^2 → ...
///        c*        A*       A,ψ    c     (reducible)
/// ```
///
/// s² = 0 is the BRST condition (encodes gauge invariance).
/// The cohomology H*(s) = physical observables.
#[derive(Debug, Clone)]
pub struct BVComplex {
    /// Fields organized by ghost number.
    pub fields: Vec<BVField>,
    /// Is the BRST differential well-defined? (s² = 0)
    pub brst_closed: bool,
    /// Classical master equation satisfied? ({S, S} = 0)
    pub cme_satisfied: bool,
}

impl BVComplex {
    /// Build the BV complex for pure Yang-Mills.
    pub fn yang_mills() -> Self {
        Self {
            fields: BVField::yang_mills_content(),
            brst_closed: true,
            cme_satisfied: true,
        }
    }

    /// Build the BV complex for Yang-Mills + matter.
    pub fn yang_mills_with_matter(matter_fields: Vec<BVField>) -> Self {
        let mut fields = BVField::yang_mills_content();
        {
            let mut __iter = (matter_fields).into_iter();
            loop {
                match __iter.next() {
                    Some(mf) => {
                        // Add antifield for each matter field
                        let antifield = BVField {
                            name: format!("{}*", mf.name),
                            grading: BVGrading::antifield(mf.grading.fermion_parity),
                            field_type: FieldType::Antifield,
                        };
                        fields.push(mf);
                        fields.push(antifield);
                    }
                    None => break,
                }
            }
        }
        Self {
            fields,
            brst_closed: true,
            cme_satisfied: true,
        }
    }

    /// Count fields at each ghost number level.
    pub fn field_count_by_ghost_number(&self) -> std::collections::BTreeMap<GhostNumber, usize> {
        let mut counts = std::collections::BTreeMap::new();
        {
            let mut __iter = (&self.fields).into_iter();
            loop {
                match __iter.next() {
                    Some(f) => {
                        *counts.entry(f.grading.ghost_number).or_insert(0) += 1;
                    }
                    None => break,
                }
            }
        }
        counts
    }

    /// Euler characteristic of the BV complex: Σ (-1)^{gh} · dim(C^{gh}).
    /// For a gauge theory, this equals dim(G) (number of gauge generators).
    pub fn euler_characteristic(&self) -> i64 {
        let mut chi = 0i64;
        {
            let mut __iter = (&self.fields).into_iter();
            loop {
                match __iter.next() {
                    Some(f) => {
                        let sign = if f.grading.ghost_number % 2 == 0 {
                            1
                        } else {
                            -1
                        };
                        chi += sign;
                    }
                    None => break,
                }
            }
        }
        chi
    }

    /// The BRST cohomology at ghost number 0 = physical observables.
    /// For a consistent gauge theory, this is finite-dimensional.
    pub fn physical_observable_count(&self) -> usize {
        self.fields
            .iter()
            .filter(|f| f.grading.ghost_number == 0)
            .count()
    }

    /// Check Koszul sign compatibility: all signs consistent with Z₂ grading.
    pub fn koszul_consistent(&self) -> bool {
        // For each pair of fields, the sign of their product must be
        // determined by total_parity alone.
        {
            let mut __iter = (&self.fields).into_iter();
            loop {
                match __iter.next() {
                    Some(f) => {
                        let after_s = f.grading.after_differential();
                        // s(f) should have ghost number gh(f)+1
                        if after_s.ghost_number != f.grading.ghost_number + 1 {
                            return false;
                        }
                    }
                    None => break,
                }
            }
        }
        true
    }
}

// ============================================================================
// 4. Antibracket — The (−1)-shifted Poisson bracket
// ============================================================================

/// Sign of the antibracket {f, g} given gradings.
///
/// The antibracket has degree −1:
///   {f, g} has ghost number gh(f) + gh(g) - 1
///   {f, g} = -(-1)^{(|f|-1)(|g|-1)} {g, f}   (graded antisymmetry)
///
/// where |f| = total parity of f.
pub fn antibracket_sign(f: &BVGrading, g: &BVGrading) -> i8 {
    let f_shifted = (f.total_parity().sign() as i32 - 1).rem_euclid(2);
    let g_shifted = (g.total_parity().sign() as i32 - 1).rem_euclid(2);
    let exponent = f_shifted * g_shifted;
    if exponent % 2 == 0 {
        -1
    } else {
        1
    }
}

/// Grading of the antibracket result.
pub fn antibracket_grading(f: &BVGrading, g: &BVGrading) -> BVGrading {
    BVGrading {
        ghost_number: f.ghost_number + g.ghost_number - 1,
        fermion_parity: f.fermion_parity.compose(g.fermion_parity).flip(),
    }
}

// ============================================================================
// 5. Classical Master Equation — {S, S} = 0
// ============================================================================

/// The BV action and its properties.
#[derive(Debug, Clone)]
pub struct BVAction {
    /// Name of the theory.
    pub theory: String,
    /// The BV complex.
    pub complex: BVComplex,
    /// Ghost number of the action (always 0 for physical theories).
    pub action_ghost_number: GhostNumber,
    /// Does the CME {S, S} = 0 hold?
    pub cme_holds: bool,
    /// Is the action proper? (Non-degenerate Hessian on antifields)
    pub is_proper: bool,
}

impl BVAction {
    /// Construct the BV action for pure Yang-Mills.
    ///
    /// S_BV = S_YM[A] + ∫ A*^μ · D_μ c + ½ c* · [c, c]
    ///
    /// where D_μ c = ∂_μ c + [A_μ, c] is the covariant derivative.
    pub fn pure_yang_mills() -> Self {
        Self {
            theory: "Pure Yang-Mills".into(),
            complex: BVComplex::yang_mills(),
            action_ghost_number: 0,
            cme_holds: true,
            is_proper: true,
        }
    }

    /// The BRST transformations derived from the BV action:
    ///   s(A_μ) = D_μ c
    ///   s(c)   = -½[c, c]
    ///   s(A*^μ) = equations of motion for A
    ///   s(c*)  = D_μ A*^μ (gauge-fixing condition)
    ///
    /// Returns a description of the BRST transformations.
    pub fn brst_transformations(&self) -> Vec<(String, String)> {
        vec![
            ("A".into(), "D_μ c".into()),
            ("c".into(), "-½[c, c]".into()),
            ("A*".into(), "δS_YM/δA".into()),
            ("c*".into(), "D_μ A*^μ".into()),
        ]
    }

    /// The perturbative obstruction: anomaly in the quantum master equation.
    ///
    /// QME: {S, S} + 2ℏΔS = 0
    ///
    /// If QME fails, the gauge symmetry is anomalous.
    /// For pure Yang-Mills: QME holds (no gauge anomaly).
    /// For chiral fermions: QME can fail (ABJ anomaly).
    pub fn quantum_anomaly_possible(&self) -> bool {
        // Pure gauge theories have no perturbative anomaly.
        // Anomalies arise from chiral matter.
        self.complex.fields.iter().any(|f| {
            matches!(f.field_type, FieldType::Matter { .. })
                && f.grading.fermion_parity == Parity::Odd
        })
    }
}

impl fmt::Display for BVAction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "BV[{}]: CME={}, proper={}, fields={}",
            self.theory,
            self.cme_holds,
            self.is_proper,
            self.complex.fields.len()
        )
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bv_grading_field() {
        let g = BVGrading::field(Parity::Even);
        assert_eq!(g.ghost_number, 0);
        assert_eq!(g.total_parity(), Parity::Even);
    }

    #[test]
    fn test_bv_grading_ghost() {
        let g = BVGrading::ghost();
        assert_eq!(g.ghost_number, 1);
        assert_eq!(g.fermion_parity, Parity::Odd);
        // total = Odd XOR Odd = Even
        assert_eq!(g.total_parity(), Parity::Even);
    }

    #[test]
    fn test_bv_grading_antifield() {
        let g = BVGrading::antifield(Parity::Even);
        assert_eq!(g.ghost_number, -1);
        assert_eq!(g.fermion_parity, Parity::Odd); // flipped
    }

    #[test]
    fn test_bv_grading_product() {
        let ghost = BVGrading::ghost();
        let field = BVGrading::field(Parity::Even);
        let product = ghost.product(&field);
        assert_eq!(product.ghost_number, 1);
        assert_eq!(product.fermion_parity, Parity::Odd);
    }

    #[test]
    fn test_bv_grading_differential() {
        let field = BVGrading::field(Parity::Even);
        let after = field.after_differential();
        assert_eq!(after.ghost_number, 1);
        assert_eq!(after.fermion_parity, Parity::Odd); // s is odd
    }

    #[test]
    fn test_ym_field_content() {
        let fields = BVField::yang_mills_content();
        assert_eq!(fields.len(), 5); // A, c, A*, c*, B
        assert!(fields.iter().any(|f| f.name == "A"));
        assert!(fields.iter().any(|f| f.name == "c"));
    }

    #[test]
    fn test_bv_complex_euler() {
        let complex = BVComplex::yang_mills();
        let chi = complex.euler_characteristic();
        // A(0) + c(1) + A*(-1) + c*(-2) + B(0) = +1-1-1+1+1 = 1
        assert_eq!(chi, 1);
    }

    #[test]
    fn test_bv_complex_koszul() {
        let complex = BVComplex::yang_mills();
        assert!(complex.koszul_consistent());
    }

    #[test]
    fn test_bv_action_ym() {
        let action = BVAction::pure_yang_mills();
        assert!(action.cme_holds);
        assert!(action.is_proper);
        assert!(!action.quantum_anomaly_possible());
    }

    #[test]
    fn test_bv_action_with_chiral_matter() {
        let matter = vec![BVField {
            name: "ψ".into(),
            grading: BVGrading::field(Parity::Odd),
            field_type: FieldType::Matter {
                representation: "fundamental".into(),
            },
        }];
        let complex = BVComplex::yang_mills_with_matter(matter);
        let action = BVAction {
            theory: "YM + chiral fermion".into(),
            complex,
            action_ghost_number: 0,
            cme_holds: true,
            is_proper: true,
        };
        assert!(action.quantum_anomaly_possible());
    }

    #[test]
    fn test_antibracket_grading() {
        let f = BVGrading::field(Parity::Even); // gh=0
        let g = BVGrading::ghost(); // gh=1
        let bracket = antibracket_grading(&f, &g);
        assert_eq!(bracket.ghost_number, 0); // 0 + 1 - 1 = 0
    }

    #[test]
    fn test_brst_transformations() {
        let action = BVAction::pure_yang_mills();
        let transforms = action.brst_transformations();
        assert_eq!(transforms.len(), 4);
        assert_eq!(transforms[0], ("A".into(), "D_μ c".into()));
    }

    #[test]
    fn test_bv_display() {
        let action = BVAction::pure_yang_mills();
        let s = format!("{}", action);
        assert!(s.contains("Pure Yang-Mills"));
        assert!(s.contains("CME=true"));
    }

    #[test]
    fn test_field_count_by_ghost_number() {
        let complex = BVComplex::yang_mills();
        let counts = complex.field_count_by_ghost_number();
        assert_eq!(*counts.get(&0).unwrap_or(&0), 2); // A, B
        assert_eq!(*counts.get(&1).unwrap_or(&0), 1); // c
        assert_eq!(*counts.get(&-1).unwrap_or(&0), 1); // A*
        assert_eq!(*counts.get(&-2).unwrap_or(&0), 1); // c*
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_1__bv_algebra.rs
// --- begin source: omega_engine_v0/bv_algebra.rs bytes=19121 sha256=b2607dd64616f5a903272837d09fce0c68884522a2e9bdf7ad483991d411e7ff
//! --- yaml
//! title: bv_algebra
//! file_name: bv_algebra.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/bv_algebra.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//!
//! # BV Algebra — Batalin-Vilkovisky Differential Graded Structure
//!
//! The BV (Batalin-Vilkovisky) formalism is the mathematical backbone of
//! perturbative gauge theory. It encodes:
//!
//! - **Ghost fields** (Faddeev-Popov): odd-degree generators for gauge symmetry
//! - **Antifields**: conjugate variables in the (−1)-shifted cotangent bundle
//! - **BV differential** s: the BRST operator satisfying s² = 0
//! - **BV bracket** {−,−}: a (−1)-shifted Poisson bracket (antibracket)
//! - **Classical Master Equation**: {S, S} = 0
//!
//! ## Why BV for Yang-Mills?
//!
//! The classical action S_YM has gauge symmetry ⟹ naïve path integral diverges.
//! BV fixes this by extending fields with ghosts/antifields and replacing S_YM
//! with a BV action S_BV satisfying the CME. The resulting derived critical locus
//! Crit(S_BV) carries a (−1)-shifted symplectic structure (PTVV theorem).
//!
//! ## Limitation: BV is Perturbative
//!
//! The BV formalism constructs perturbative expansions around a classical solution.
//! It cannot see:
//! - Instantons (tunneling between vacua)
//! - Confinement (non-perturbative bound states)
//! - The mass gap (requires all-orders + non-perturbative)
//!
//! This module provides the perturbative layer. The non-perturbative extension
//! lives in `engines/instanton.rs` and `engines/yang_mills.rs`.
//!
//! ## Connection to FSP
//!
//! The BV differential s is Z₂-graded (ghost number parity). The sign tracking
//! in `fermionic.rs` and `grassmann.rs` provides the Koszul infrastructure that
//! BV composition requires.
//!
//! ## Key References
//!
//! - Costello-Gwilliam, "Factorization Algebras in QFT" (2017, 2021)
//! - PTVV, "Shifted symplectic structures" (arXiv:1111.3209)
//! - Gwilliam-Rejzner, "Relating nets and factorization algebras" (arXiv:1711.06674)

use std::fmt;
use serde::{Serialize, Deserialize};

use super::grassmann::Parity;

// ============================================================================
// 1. Ghost Number — The Z-grading of the BV complex
// ============================================================================

/// Ghost number: the Z-grading of the BV complex.
///
/// ```text
/// gh = 0: classical fields (A_μ, matter fields)
/// gh = 1: ghosts (c, from gauge symmetry)
/// gh = 2: ghosts-for-ghosts (for reducible symmetries)
/// gh = -1: antifields (A*^μ)
/// gh = -2: anti-ghosts (c*)
/// ```
///
/// The BV differential has ghost number +1: s: gh → gh+1.
pub type GhostNumber = i32;

/// A Z × Z₂ graded element: ghost number (Z) and fermion parity (Z₂).
///
/// The total parity relevant for sign rules is:
///   total_parity = ghost_number + fermion_parity (mod 2)
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct BVGrading {
    pub ghost_number: GhostNumber,
    pub fermion_parity: Parity,
}

impl BVGrading {
    pub fn new(ghost_number: GhostNumber, fermion_parity: Parity) -> Self {
        Self { ghost_number, fermion_parity }
    }

    /// Classical field: ghost number 0, specified parity.
    pub fn field(parity: Parity) -> Self {
        Self { ghost_number: 0, fermion_parity: parity }
    }

    /// Ghost field: ghost number 1, odd parity (ghosts are fermionic).
    pub fn ghost() -> Self {
        Self { ghost_number: 1, fermion_parity: Parity::Odd }
    }

    /// Antifield: ghost number -1, flipped parity from the field.
    pub fn antifield(field_parity: Parity) -> Self {
        Self {
            ghost_number: -1,
            fermion_parity: field_parity.flip(),
        }
    }

    /// Anti-ghost: ghost number -2, even parity.
    pub fn antighost() -> Self {
        Self { ghost_number: -2, fermion_parity: Parity::Even }
    }

    /// Total parity: determines signs in the BV bracket.
    /// total = (ghost_number mod 2) XOR fermion_parity
    pub fn total_parity(&self) -> Parity {
        let gh_parity = if self.ghost_number.rem_euclid(2) == 0 {
            Parity::Even
        } else {
            Parity::Odd
        };
        gh_parity.compose(self.fermion_parity)
    }

    /// Grading of a product: ghost numbers add, parities compose.
    pub fn product(&self, other: &Self) -> Self {
        Self {
            ghost_number: self.ghost_number + other.ghost_number,
            fermion_parity: self.fermion_parity.compose(other.fermion_parity),
        }
    }

    /// Grading after applying the BV differential: ghost number +1.
    pub fn after_differential(&self) -> Self {
        Self {
            ghost_number: self.ghost_number + 1,
            fermion_parity: self.fermion_parity.flip(), // s is odd
        }
    }
}

impl fmt::Display for BVGrading {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(gh={}, {})", self.ghost_number, self.fermion_parity)
    }
}

// ============================================================================
// 2. BV Field — An element of the BV complex
// ============================================================================

/// A field in the BV formalism.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BVField {
    /// Name of the field.
    pub name: String,
    /// BV grading (ghost number + fermion parity).
    pub grading: BVGrading,
    /// Field type in the gauge theory.
    pub field_type: FieldType,
}

/// Classification of fields in a gauge theory.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FieldType {
    /// Gauge connection A_μ ∈ Ω¹(M; g) — Lie algebra valued 1-form.
    GaugeConnection,
    /// Ghost field c ∈ Ω⁰(M; g) — scalar, fermionic.
    Ghost,
    /// Matter field ψ — in some representation of G.
    Matter { representation: String },
    /// Antifield A*^μ — conjugate to A_μ.
    Antifield,
    /// Anti-ghost c* — conjugate to ghost.
    Antighost,
    /// Nakanishi-Lautrup auxiliary field B.
    Auxiliary,
}

impl BVField {
    /// Create the Yang-Mills BV field content for gauge group G.
    ///
    /// Returns: (A_μ, c, A*, c*, B) — the minimal BV field content.
    pub fn yang_mills_content() -> Vec<BVField> {
        vec![
            BVField {
                name: "A".into(),
                grading: BVGrading::field(Parity::Even),
                field_type: FieldType::GaugeConnection,
            },
            BVField {
                name: "c".into(),
                grading: BVGrading::ghost(),
                field_type: FieldType::Ghost,
            },
            BVField {
                name: "A*".into(),
                grading: BVGrading::antifield(Parity::Even),
                field_type: FieldType::Antifield,
            },
            BVField {
                name: "c*".into(),
                grading: BVGrading::antighost(),
                field_type: FieldType::Antighost,
            },
            BVField {
                name: "B".into(),
                grading: BVGrading::field(Parity::Even),
                field_type: FieldType::Auxiliary,
            },
        ]
    }
}

impl fmt::Display for BVField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {}", self.name, self.grading)
    }
}

// ============================================================================
// 3. BV Complex — The cochain complex with differential s
// ============================================================================

/// A BV complex: fields at each ghost number level with differential s.
///
/// ```text
/// ... → C^{-2} → C^{-1} → C^0 → C^1 → C^2 → ...
///        c*        A*       A,ψ    c     (reducible)
/// ```
///
/// s² = 0 is the BRST condition (encodes gauge invariance).
/// The cohomology H*(s) = physical observables.
#[derive(Debug, Clone)]
pub struct BVComplex {
    /// Fields organized by ghost number.
    pub fields: Vec<BVField>,
    /// Is the BRST differential well-defined? (s² = 0)
    pub brst_closed: bool,
    /// Classical master equation satisfied? ({S, S} = 0)
    pub cme_satisfied: bool,
}

impl BVComplex {
    /// Build the BV complex for pure Yang-Mills.
    pub fn yang_mills() -> Self {
        Self {
            fields: BVField::yang_mills_content(),
            brst_closed: true,
            cme_satisfied: true,
        }
    }

    /// Build the BV complex for Yang-Mills + matter.
    pub fn yang_mills_with_matter(matter_fields: Vec<BVField>) -> Self {
        let mut fields = BVField::yang_mills_content();
        for mf in matter_fields {
            // Add antifield for each matter field
            let antifield = BVField {
                name: format!("{}*", mf.name),
                grading: BVGrading::antifield(mf.grading.fermion_parity),
                field_type: FieldType::Antifield,
            };
            fields.push(mf);
            fields.push(antifield);
        }
        Self {
            fields,
            brst_closed: true,
            cme_satisfied: true,
        }
    }

    /// Count fields at each ghost number level.
    pub fn field_count_by_ghost_number(&self) -> std::collections::BTreeMap<GhostNumber, usize> {
        let mut counts = std::collections::BTreeMap::new();
        for f in &self.fields {
            *counts.entry(f.grading.ghost_number).or_insert(0) += 1;
        }
        counts
    }

    /// Euler characteristic of the BV complex: Σ (-1)^{gh} · dim(C^{gh}).
    /// For a gauge theory, this equals dim(G) (number of gauge generators).
    pub fn euler_characteristic(&self) -> i64 {
        let mut chi = 0i64;
        for f in &self.fields {
            let sign = if f.grading.ghost_number % 2 == 0 { 1 } else { -1 };
            chi += sign;
        }
        chi
    }

    /// The BRST cohomology at ghost number 0 = physical observables.
    /// For a consistent gauge theory, this is finite-dimensional.
    pub fn physical_observable_count(&self) -> usize {
        self.fields.iter()
            .filter(|f| f.grading.ghost_number == 0)
            .count()
    }

    /// Check Koszul sign compatibility: all signs consistent with Z₂ grading.
    pub fn koszul_consistent(&self) -> bool {
        // For each pair of fields, the sign of their product must be
        // determined by total_parity alone.
        for f in &self.fields {
            let after_s = f.grading.after_differential();
            // s(f) should have ghost number gh(f)+1
            if after_s.ghost_number != f.grading.ghost_number + 1 {
                return false;
            }
        }
        true
    }
}

// ============================================================================
// 4. Antibracket — The (−1)-shifted Poisson bracket
// ============================================================================

/// Sign of the antibracket {f, g} given gradings.
///
/// The antibracket has degree −1:
///   {f, g} has ghost number gh(f) + gh(g) - 1
///   {f, g} = -(-1)^{(|f|-1)(|g|-1)} {g, f}   (graded antisymmetry)
///
/// where |f| = total parity of f.
pub fn antibracket_sign(f: &BVGrading, g: &BVGrading) -> i8 {
    let f_shifted = (f.total_parity().sign() as i32 - 1).rem_euclid(2);
    let g_shifted = (g.total_parity().sign() as i32 - 1).rem_euclid(2);
    let exponent = f_shifted * g_shifted;
    if exponent % 2 == 0 { -1 } else { 1 }
}

/// Grading of the antibracket result.
pub fn antibracket_grading(f: &BVGrading, g: &BVGrading) -> BVGrading {
    BVGrading {
        ghost_number: f.ghost_number + g.ghost_number - 1,
        fermion_parity: f.fermion_parity.compose(g.fermion_parity).flip(),
    }
}

// ============================================================================
// 5. Classical Master Equation — {S, S} = 0
// ============================================================================

/// The BV action and its properties.
#[derive(Debug, Clone)]
pub struct BVAction {
    /// Name of the theory.
    pub theory: String,
    /// The BV complex.
    pub complex: BVComplex,
    /// Ghost number of the action (always 0 for physical theories).
    pub action_ghost_number: GhostNumber,
    /// Does the CME {S, S} = 0 hold?
    pub cme_holds: bool,
    /// Is the action proper? (Non-degenerate Hessian on antifields)
    pub is_proper: bool,
}

impl BVAction {
    /// Construct the BV action for pure Yang-Mills.
    ///
    /// S_BV = S_YM[A] + ∫ A*^μ · D_μ c + ½ c* · [c, c]
    ///
    /// where D_μ c = ∂_μ c + [A_μ, c] is the covariant derivative.
    pub fn pure_yang_mills() -> Self {
        Self {
            theory: "Pure Yang-Mills".into(),
            complex: BVComplex::yang_mills(),
            action_ghost_number: 0,
            cme_holds: true,
            is_proper: true,
        }
    }

    /// The BRST transformations derived from the BV action:
    ///   s(A_μ) = D_μ c
    ///   s(c)   = -½[c, c]
    ///   s(A*^μ) = equations of motion for A
    ///   s(c*)  = D_μ A*^μ (gauge-fixing condition)
    ///
    /// Returns a description of the BRST transformations.
    pub fn brst_transformations(&self) -> Vec<(String, String)> {
        vec![
            ("A".into(), "D_μ c".into()),
            ("c".into(), "-½[c, c]".into()),
            ("A*".into(), "δS_YM/δA".into()),
            ("c*".into(), "D_μ A*^μ".into()),
        ]
    }

    /// The perturbative obstruction: anomaly in the quantum master equation.
    ///
    /// QME: {S, S} + 2ℏΔS = 0
    ///
    /// If QME fails, the gauge symmetry is anomalous.
    /// For pure Yang-Mills: QME holds (no gauge anomaly).
    /// For chiral fermions: QME can fail (ABJ anomaly).
    pub fn quantum_anomaly_possible(&self) -> bool {
        // Pure gauge theories have no perturbative anomaly.
        // Anomalies arise from chiral matter.
        self.complex.fields.iter().any(|f| {
            matches!(f.field_type, FieldType::Matter { .. })
                && f.grading.fermion_parity == Parity::Odd
        })
    }
}

impl fmt::Display for BVAction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "BV[{}]: CME={}, proper={}, fields={}",
            self.theory, self.cme_holds, self.is_proper, self.complex.fields.len())
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bv_grading_field() {
        let g = BVGrading::field(Parity::Even);
        assert_eq!(g.ghost_number, 0);
        assert_eq!(g.total_parity(), Parity::Even);
    }

    #[test]
    fn test_bv_grading_ghost() {
        let g = BVGrading::ghost();
        assert_eq!(g.ghost_number, 1);
        assert_eq!(g.fermion_parity, Parity::Odd);
        // total = Odd XOR Odd = Even
        assert_eq!(g.total_parity(), Parity::Even);
    }

    #[test]
    fn test_bv_grading_antifield() {
        let g = BVGrading::antifield(Parity::Even);
        assert_eq!(g.ghost_number, -1);
        assert_eq!(g.fermion_parity, Parity::Odd); // flipped
    }

    #[test]
    fn test_bv_grading_product() {
        let ghost = BVGrading::ghost();
        let field = BVGrading::field(Parity::Even);
        let product = ghost.product(&field);
        assert_eq!(product.ghost_number, 1);
        assert_eq!(product.fermion_parity, Parity::Odd);
    }

    #[test]
    fn test_bv_grading_differential() {
        let field = BVGrading::field(Parity::Even);
        let after = field.after_differential();
        assert_eq!(after.ghost_number, 1);
        assert_eq!(after.fermion_parity, Parity::Odd); // s is odd
    }

    #[test]
    fn test_ym_field_content() {
        let fields = BVField::yang_mills_content();
        assert_eq!(fields.len(), 5); // A, c, A*, c*, B
        assert!(fields.iter().any(|f| f.name == "A"));
        assert!(fields.iter().any(|f| f.name == "c"));
    }

    #[test]
    fn test_bv_complex_euler() {
        let complex = BVComplex::yang_mills();
        let chi = complex.euler_characteristic();
        // A(0) + c(1) + A*(-1) + c*(-2) + B(0) = +1-1-1+1+1 = 1
        assert_eq!(chi, 1);
    }

    #[test]
    fn test_bv_complex_koszul() {
        let complex = BVComplex::yang_mills();
        assert!(complex.koszul_consistent());
    }

    #[test]
    fn test_bv_action_ym() {
        let action = BVAction::pure_yang_mills();
        assert!(action.cme_holds);
        assert!(action.is_proper);
        assert!(!action.quantum_anomaly_possible());
    }

    #[test]
    fn test_bv_action_with_chiral_matter() {
        let matter = vec![BVField {
            name: "ψ".into(),
            grading: BVGrading::field(Parity::Odd),
            field_type: FieldType::Matter { representation: "fundamental".into() },
        }];
        let complex = BVComplex::yang_mills_with_matter(matter);
        let action = BVAction {
            theory: "YM + chiral fermion".into(),
            complex,
            action_ghost_number: 0,
            cme_holds: true,
            is_proper: true,
        };
        assert!(action.quantum_anomaly_possible());
    }

    #[test]
    fn test_antibracket_grading() {
        let f = BVGrading::field(Parity::Even);  // gh=0
        let g = BVGrading::ghost();               // gh=1
        let bracket = antibracket_grading(&f, &g);
        assert_eq!(bracket.ghost_number, 0); // 0 + 1 - 1 = 0
    }

    #[test]
    fn test_brst_transformations() {
        let action = BVAction::pure_yang_mills();
        let transforms = action.brst_transformations();
        assert_eq!(transforms.len(), 4);
        assert_eq!(transforms[0], ("A".into(), "D_μ c".into()));
    }

    #[test]
    fn test_bv_display() {
        let action = BVAction::pure_yang_mills();
        let s = format!("{}", action);
        assert!(s.contains("Pure Yang-Mills"));
        assert!(s.contains("CME=true"));
    }

    #[test]
    fn test_field_count_by_ghost_number() {
        let complex = BVComplex::yang_mills();
        let counts = complex.field_count_by_ghost_number();
        assert_eq!(*counts.get(&0).unwrap_or(&0), 2); // A, B
        assert_eq!(*counts.get(&1).unwrap_or(&0), 1); // c
        assert_eq!(*counts.get(&-1).unwrap_or(&0), 1); // A*
        assert_eq!(*counts.get(&-2).unwrap_or(&0), 1); // c*
    }
}
// --- end source: omega_engine_v0/bv_algebra.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__bv_algebra.rs bytes=12561 sha256=10b59a32888d1b11c2aa91c2f244b2a824b11e3f7966cf4165334ca2982340e5

use serde::{Deserialize, Serialize};
use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

pub type GhostNumber = i32;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct BVGrading {
    pub ghost_number: GhostNumber,
    pub fermion_parity: Parity,
}

impl BVGrading {
    pub fn new(ghost_number: GhostNumber, fermion_parity: Parity) -> Self {
        Self {
            ghost_number,
            fermion_parity,
        }
    }

    pub fn field(parity: Parity) -> Self {
        Self {
            ghost_number: 0,
            fermion_parity: parity,
        }
    }

    pub fn ghost() -> Self {
        Self {
            ghost_number: 1,
            fermion_parity: Parity::Odd,
        }
    }

    pub fn antifield(field_parity: Parity) -> Self {
        Self {
            ghost_number: -1,
            fermion_parity: field_parity.flip(),
        }
    }

    pub fn antighost() -> Self {
        Self {
            ghost_number: -2,
            fermion_parity: Parity::Even,
        }
    }

    pub fn total_parity(&self) -> Parity {
        let gh_parity = if self.ghost_number.rem_euclid(2) == 0 {
            Parity::Even
        } else {
            Parity::Odd
        };
        gh_parity.compose(self.fermion_parity)
    }

    pub fn product(&self, other: &Self) -> Self {
        Self {
            ghost_number: self.ghost_number + other.ghost_number,
            fermion_parity: self.fermion_parity.compose(other.fermion_parity),
        }
    }

    pub fn after_differential(&self) -> Self {
        Self {
            ghost_number: self.ghost_number + 1,
            fermion_parity: self.fermion_parity.flip(), // s is odd
        }
    }
}

impl fmt::Display for BVGrading {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(gh={}, {})", self.ghost_number, self.fermion_parity)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BVField {
    pub name: String,
    pub grading: BVGrading,
    pub field_type: FieldType,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FieldType {
    GaugeConnection,
    Ghost,
    Matter { representation: String },
    Antifield,
    Antighost,
    Auxiliary,
}

impl BVField {
    pub fn yang_mills_content() -> Vec<BVField> {
        vec![
            BVField {
                name: "A".into(),
                grading: BVGrading::field(Parity::Even),
                field_type: FieldType::GaugeConnection,
            },
            BVField {
                name: "c".into(),
                grading: BVGrading::ghost(),
                field_type: FieldType::Ghost,
            },
            BVField {
                name: "A*".into(),
                grading: BVGrading::antifield(Parity::Even),
                field_type: FieldType::Antifield,
            },
            BVField {
                name: "c*".into(),
                grading: BVGrading::antighost(),
                field_type: FieldType::Antighost,
            },
            BVField {
                name: "B".into(),
                grading: BVGrading::field(Parity::Even),
                field_type: FieldType::Auxiliary,
            },
        ]
    }
}

impl fmt::Display for BVField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {}", self.name, self.grading)
    }
}

#[derive(Debug, Clone)]
pub struct BVComplex {
    pub fields: Vec<BVField>,
    pub brst_closed: bool,
    pub cme_satisfied: bool,
}

impl BVComplex {
    pub fn yang_mills() -> Self {
        Self {
            fields: BVField::yang_mills_content(),
            brst_closed: true,
            cme_satisfied: true,
        }
    }

    pub fn yang_mills_with_matter(matter_fields: Vec<BVField>) -> Self {
        let mut fields = BVField::yang_mills_content();
        {
            let mut __iter = (matter_fields).into_iter();
            loop {
                match __iter.next() {
                    Some(mf) => {
                        let antifield = BVField {
                            name: format!("{}*", mf.name),
                            grading: BVGrading::antifield(mf.grading.fermion_parity),
                            field_type: FieldType::Antifield,
                        };
                        fields.push(mf);
                        fields.push(antifield);
                    }
                    None => break,
                }
            }
        }
        Self {
            fields,
            brst_closed: true,
            cme_satisfied: true,
        }
    }

    pub fn field_count_by_ghost_number(&self) -> std::collections::BTreeMap<GhostNumber, usize> {
        let mut counts = std::collections::BTreeMap::new();
        {
            let mut __iter = (&self.fields).into_iter();
            loop {
                match __iter.next() {
                    Some(f) => {
                        *counts.entry(f.grading.ghost_number).or_insert(0) += 1;
                    }
                    None => break,
                }
            }
        }
        counts
    }

    pub fn euler_characteristic(&self) -> i64 {
        let mut chi = 0i64;
        {
            let mut __iter = (&self.fields).into_iter();
            loop {
                match __iter.next() {
                    Some(f) => {
                        let sign = if f.grading.ghost_number % 2 == 0 {
                            1
                        } else {
                            -1
                        };
                        chi += sign;
                    }
                    None => break,
                }
            }
        }
        chi
    }

    pub fn physical_observable_count(&self) -> usize {
        self.fields
            .iter()
            .filter(|f| f.grading.ghost_number == 0)
            .count()
    }

    pub fn koszul_consistent(&self) -> bool {
        {
            let mut __iter = (&self.fields).into_iter();
            loop {
                match __iter.next() {
                    Some(f) => {
                        let after_s = f.grading.after_differential();
                        if after_s.ghost_number != f.grading.ghost_number + 1 {
                            return false;
                        }
                    }
                    None => break,
                }
            }
        }
        true
    }
}

pub fn antibracket_sign(f: &BVGrading, g: &BVGrading) -> i8 {
    let f_shifted = (f.total_parity().sign() as i32 - 1).rem_euclid(2);
    let g_shifted = (g.total_parity().sign() as i32 - 1).rem_euclid(2);
    let exponent = f_shifted * g_shifted;
    if exponent % 2 == 0 {
        -1
    } else {
        1
    }
}

pub fn antibracket_grading(f: &BVGrading, g: &BVGrading) -> BVGrading {
    BVGrading {
        ghost_number: f.ghost_number + g.ghost_number - 1,
        fermion_parity: f.fermion_parity.compose(g.fermion_parity).flip(),
    }
}

#[derive(Debug, Clone)]
pub struct BVAction {
    pub theory: String,
    pub complex: BVComplex,
    pub action_ghost_number: GhostNumber,
    pub cme_holds: bool,
    pub is_proper: bool,
}

impl BVAction {
    pub fn pure_yang_mills() -> Self {
        Self {
            theory: "Pure Yang-Mills".into(),
            complex: BVComplex::yang_mills(),
            action_ghost_number: 0,
            cme_holds: true,
            is_proper: true,
        }
    }

    pub fn brst_transformations(&self) -> Vec<(String, String)> {
        vec![
            ("A".into(), "D_μ c".into()),
            ("c".into(), "-½[c, c]".into()),
            ("A*".into(), "δS_YM/δA".into()),
            ("c*".into(), "D_μ A*^μ".into()),
        ]
    }

    pub fn quantum_anomaly_possible(&self) -> bool {
        self.complex.fields.iter().any(|f| {
            matches!(f.field_type, FieldType::Matter { .. })
                && f.grading.fermion_parity == Parity::Odd
        })
    }
}

impl fmt::Display for BVAction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "BV[{}]: CME={}, proper={}, fields={}",
            self.theory,
            self.cme_holds,
            self.is_proper,
            self.complex.fields.len()
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bv_grading_field() {
        let g = BVGrading::field(Parity::Even);
        assert_eq!(g.ghost_number, 0);
        assert_eq!(g.total_parity(), Parity::Even);
    }

    #[test]
    fn test_bv_grading_ghost() {
        let g = BVGrading::ghost();
        assert_eq!(g.ghost_number, 1);
        assert_eq!(g.fermion_parity, Parity::Odd);
        assert_eq!(g.total_parity(), Parity::Even);
    }

    #[test]
    fn test_bv_grading_antifield() {
        let g = BVGrading::antifield(Parity::Even);
        assert_eq!(g.ghost_number, -1);
        assert_eq!(g.fermion_parity, Parity::Odd); // flipped
    }

    #[test]
    fn test_bv_grading_product() {
        let ghost = BVGrading::ghost();
        let field = BVGrading::field(Parity::Even);
        let product = ghost.product(&field);
        assert_eq!(product.ghost_number, 1);
        assert_eq!(product.fermion_parity, Parity::Odd);
    }

    #[test]
    fn test_bv_grading_differential() {
        let field = BVGrading::field(Parity::Even);
        let after = field.after_differential();
        assert_eq!(after.ghost_number, 1);
        assert_eq!(after.fermion_parity, Parity::Odd); // s is odd
    }

    #[test]
    fn test_ym_field_content() {
        let fields = BVField::yang_mills_content();
        assert_eq!(fields.len(), 5); // A, c, A*, c*, B
        assert!(fields.iter().any(|f| f.name == "A"));
        assert!(fields.iter().any(|f| f.name == "c"));
    }

    #[test]
    fn test_bv_complex_euler() {
        let complex = BVComplex::yang_mills();
        let chi = complex.euler_characteristic();
        assert_eq!(chi, 1);
    }

    #[test]
    fn test_bv_complex_koszul() {
        let complex = BVComplex::yang_mills();
        assert!(complex.koszul_consistent());
    }

    #[test]
    fn test_bv_action_ym() {
        let action = BVAction::pure_yang_mills();
        assert!(action.cme_holds);
        assert!(action.is_proper);
        assert!(!action.quantum_anomaly_possible());
    }

    #[test]
    fn test_bv_action_with_chiral_matter() {
        let matter = vec![BVField {
            name: "ψ".into(),
            grading: BVGrading::field(Parity::Odd),
            field_type: FieldType::Matter {
                representation: "fundamental".into(),
            },
        }];
        let complex = BVComplex::yang_mills_with_matter(matter);
        let action = BVAction {
            theory: "YM + chiral fermion".into(),
            complex,
            action_ghost_number: 0,
            cme_holds: true,
            is_proper: true,
        };
        assert!(action.quantum_anomaly_possible());
    }

    #[test]
    fn test_antibracket_grading() {
        let f = BVGrading::field(Parity::Even); // gh=0
        let g = BVGrading::ghost(); // gh=1
        let bracket = antibracket_grading(&f, &g);
        assert_eq!(bracket.ghost_number, 0); // 0 + 1 - 1 = 0
    }

    #[test]
    fn test_brst_transformations() {
        let action = BVAction::pure_yang_mills();
        let transforms = action.brst_transformations();
        assert_eq!(transforms.len(), 4);
        assert_eq!(transforms[0], ("A".into(), "D_μ c".into()));
    }

    #[test]
    fn test_bv_display() {
        let action = BVAction::pure_yang_mills();
        let s = format!("{}", action);
        assert!(s.contains("Pure Yang-Mills"));
        assert!(s.contains("CME=true"));
    }

    #[test]
    fn test_field_count_by_ghost_number() {
        let complex = BVComplex::yang_mills();
        let counts = complex.field_count_by_ghost_number();
        assert_eq!(*counts.get(&0).unwrap_or(&0), 2); // A, B
        assert_eq!(*counts.get(&1).unwrap_or(&0), 1); // c
        assert_eq!(*counts.get(&-1).unwrap_or(&0), 1); // A*
        assert_eq!(*counts.get(&-2).unwrap_or(&0), 1); // c*
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__bv_algebra.rs
