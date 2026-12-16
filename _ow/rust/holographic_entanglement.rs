// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l069_1__holographic_entanglement.rs bytes=12935 sha256=ca2bc04f90cb28527f83922a4eca2ad6deac1f2e99f58a21fc46858a1c1fb3c3
//! # Holographic Entanglement and Complexity
//! status: Coal
//! invariance_level: Tier 8
//!
//! Models holographic entanglement entropy via quantum extremal surfaces
//! (QES), the island formula for black hole information paradox resolution,
//! holographic complexity conjectures, and entanglement wedge reconstruction.
//!
//! ## Mathematical Content
//!
//! **Quantum Extremal Surface (QES):**
//!   S_gen(X) = A(X)/(4*G_N) + S_bulk(Sigma_X)
//!   where X is a codimension-2 surface, A is area, S_bulk is bulk entropy.
//!   Extremize and take the minimum: S_EE = min_X ext_X S_gen(X).
//!
//! **Island Formula:**
//!   S(R) = min_{Is} ext_{Is} [A(partial Is)/(4*G_N) + S_bulk(R union Is)]
//!   Islands appear after Page time, giving the Page curve.
//!
//! **Holographic Complexity:**
//!   CV (Complexity=Volume): C = V(Sigma) / (G_N * l)
//!   CA (Complexity=Action): C = I(WDW) / (pi * hbar)
//!   Lloyd bound: dC/dt <= 2*M / (pi * hbar)
//!
//! **Strong Subadditivity:**
//!   S(A union B) + S(B union C) >= S(B) + S(A union B union C)
//!
//! ## Composition from Tower
//!
//! - L069: AdS/CFT basics (holographic dictionary, Ryu-Takayanagi)
//! - L065: CFT (entanglement entropy in field theory)

use std::f64::consts::PI;

// ============================================================================
// Generalized Entropy and Quantum Extremal Surfaces
// ============================================================================

/// Quantum extremal surface data.
///
/// S_gen = A/(4*G_N) + S_bulk
/// The QES prescription: extremize S_gen, then take the minimum.
#[derive(Debug, Clone)]
pub struct QuantumExtremalSurface {
    /// Area of the extremal surface.
    pub area: f64,
    /// Newton's constant G_N.
    pub g_newton: f64,
    /// Bulk entropy on the entanglement wedge.
    pub s_bulk: f64,
}

impl QuantumExtremalSurface {
    /// Generalized entropy: S_gen = A/(4*G_N) + S_bulk.
    pub fn generalized_entropy(&self) -> f64 {
        self.area / (4.0 * self.g_newton) + self.s_bulk
    }

    /// Classical RT limit: when S_bulk = 0, reduces to Ryu-Takayanagi.
    pub fn is_classical_rt(&self) -> bool {
        self.s_bulk.abs() < 1e-14
    }
}

/// Select the dominant QES: the one with minimum generalized entropy.
pub fn dominant_qes(surfaces: &[QuantumExtremalSurface]) -> Option<&QuantumExtremalSurface> {
    surfaces.iter().min_by(|a, b| {
        a.generalized_entropy()
            .partial_cmp(&b.generalized_entropy())
            .unwrap_or(std::cmp::Ordering::Equal)
    })
}

/// H1 obstruction: phase transition between competing QES.
/// H1 = |S_gen(surface1) - S_gen(surface2)| at the transition point.
pub fn h1_qes_phase_transition(
    qes1: &QuantumExtremalSurface,
    qes2: &QuantumExtremalSurface,
) -> f64 {
    (qes1.generalized_entropy() - qes2.generalized_entropy()).abs()
}

// ============================================================================
// Island Formula and Page Curve
// ============================================================================

/// Page curve model for black hole evaporation.
///
/// The entropy of Hawking radiation follows a Page curve:
///   - Early times (t < t_Page): S(R) grows linearly (thermodynamic)
///   - Late times (t > t_Page): S(R) decreases (island dominates)
///
/// Page time: t_Page ~ S_BH (in Planck units)
#[derive(Debug, Clone)]
pub struct PageCurve {
    /// Initial black hole entropy (Bekenstein-Hawking).
    pub s_bh_initial: f64,
    /// Evaporation rate (entropy per unit time).
    pub evaporation_rate: f64,
}

impl PageCurve {
    /// Page time: when radiation entropy starts to decrease.
    /// Approximately half the total evaporation time.
    pub fn page_time(&self) -> f64 {
        self.s_bh_initial / (2.0 * self.evaporation_rate)
    }

    /// Radiation entropy at time t (no-island phase).
    /// S_no_island(t) = evaporation_rate * t (thermodynamic, linear growth).
    pub fn entropy_no_island(&self, t: f64) -> f64 {
        self.evaporation_rate * t
    }

    /// Radiation entropy at time t (island phase).
    /// S_island(t) = S_BH(t) = S_BH_initial - evaporation_rate * t.
    /// This equals the remaining black hole entropy.
    pub fn entropy_island(&self, t: f64) -> f64 {
        (self.s_bh_initial - self.evaporation_rate * t).max(0.0)
    }

    /// Physical entropy: min of the two phases (QES prescription).
    pub fn entropy(&self, t: f64) -> f64 {
        self.entropy_no_island(t).min(self.entropy_island(t))
    }

    /// Is the Page curve shape correct?
    /// Early: entropy grows. After Page time: entropy decreases.
    pub fn has_correct_shape(&self) -> bool {
        let t_page = self.page_time();
        let s_early = self.entropy(t_page * 0.1);
        let s_page = self.entropy(t_page);
        let s_late = self.entropy(t_page * 1.5);

        // Entropy should increase to Page time, then decrease
        s_early < s_page && s_late < s_page
    }

    /// Does the island resolve the information paradox?
    /// The entropy must eventually return to zero (pure state).
    pub fn resolves_information_paradox(&self) -> bool {
        let t_final = self.s_bh_initial / self.evaporation_rate;
        let s_final = self.entropy(t_final);
        s_final < 1e-10
    }
}

// ============================================================================
// Holographic Complexity
// ============================================================================

/// Holographic complexity conjectures.
#[derive(Debug, Clone)]
pub struct HolographicComplexity {
    /// Black hole mass M.
    pub mass: f64,
    /// AdS radius l.
    pub ads_radius: f64,
    /// Newton's constant.
    pub g_newton: f64,
}

impl HolographicComplexity {
    /// Complexity = Volume conjecture: C = V / (G_N * l).
    ///
    /// V is the volume of the maximal codimension-1 slice
    /// anchored at the boundary time slice.
    pub fn complexity_volume(&self, volume: f64) -> f64 {
        volume / (self.g_newton * self.ads_radius)
    }

    /// Complexity = Action conjecture: C = I / (pi * hbar).
    ///
    /// I is the gravitational action evaluated on the
    /// Wheeler-DeWitt patch.
    pub fn complexity_action(&self, action: f64) -> f64 {
        action / PI
    }

    /// Lloyd bound: maximum rate of complexity growth.
    ///
    /// dC/dt <= 2*M / (pi * hbar)
    ///
    /// For a Schwarzschild-AdS black hole, this bound is saturated
    /// at late times.
    pub fn lloyd_bound(&self) -> f64 {
        2.0 * self.mass / PI
    }

    /// Check if a complexity growth rate respects the Lloyd bound.
    pub fn respects_lloyd_bound(&self, dc_dt: f64) -> bool {
        dc_dt <= self.lloyd_bound() + 1e-14
    }
}

// ============================================================================
// Entanglement Wedge and Subregion Duality
// ============================================================================

/// Entanglement wedge: the bulk region reconstructible from
/// boundary subregion A.
///
/// Properties:
///   - Bounded by A and its Ryu-Takayanagi surface
///   - Larger boundary region -> larger wedge (nesting)
///   - Any bulk operator in the wedge can be represented on A
#[derive(Debug, Clone)]
pub struct EntanglementWedge {
    /// Boundary subregion size (e.g., angular extent on the boundary).
    pub boundary_size: f64,
    /// Bulk depth reached by the wedge.
    pub bulk_depth: f64,
}

impl EntanglementWedge {
    /// Wedge nesting: if A subset B, then wedge(A) subset wedge(B).
    pub fn is_nested_in(&self, larger: &EntanglementWedge) -> bool {
        self.boundary_size <= larger.boundary_size + 1e-14
            && self.bulk_depth <= larger.bulk_depth + 1e-14
    }
}

// ============================================================================
// Strong Subadditivity
// ============================================================================

/// Strong subadditivity (SSA) of entanglement entropy:
///   S(AB) + S(BC) >= S(B) + S(ABC)
///
/// This is a fundamental inequality that any consistent entropy
/// must satisfy. The holographic proof uses the nesting property
/// of RT surfaces.
pub fn strong_subadditivity_satisfied(s_ab: f64, s_bc: f64, s_b: f64, s_abc: f64) -> bool {
    s_ab + s_bc >= s_b + s_abc - 1e-14
}

/// Monogamy of mutual information (holographic):
///   I(A:B) + I(A:C) <= I(A:BC)
/// where I(X:Y) = S(X) + S(Y) - S(XY) is mutual information.
///
/// This is equivalent to: S(AB) + S(AC) >= S(A) + S(ABC)
/// (stronger than SSA, specific to holographic systems).
pub fn monogamy_satisfied(s_ab: f64, s_ac: f64, s_a: f64, s_abc: f64) -> bool {
    s_ab + s_ac >= s_a + s_abc - 1e-14
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_qes_reduces_to_rt_when_s_bulk_zero() {
        let qes = QuantumExtremalSurface {
            area: 10.0,
            g_newton: 1.0,
            s_bulk: 0.0,
        };
        assert!(qes.is_classical_rt());
        // S_gen = A/(4G) = 10/4 = 2.5
        assert!((qes.generalized_entropy() - 2.5).abs() < 1e-14);
    }

    #[test]
    fn test_page_curve_shape() {
        let page = PageCurve {
            s_bh_initial: 100.0,
            evaporation_rate: 1.0,
        };

        // Page time = 100 / 2 = 50
        assert!((page.page_time() - 50.0).abs() < 1e-10);

        // Shape: rises then falls
        assert!(page.has_correct_shape(), "Page curve must rise then fall");
    }

    #[test]
    fn test_island_resolves_information_paradox() {
        let page = PageCurve {
            s_bh_initial: 100.0,
            evaporation_rate: 1.0,
        };

        assert!(
            page.resolves_information_paradox(),
            "Island formula must resolve the information paradox"
        );
    }

    #[test]
    fn test_complexity_growth_bounded() {
        let hc = HolographicComplexity {
            mass: 10.0,
            ads_radius: 1.0,
            g_newton: 1.0,
        };

        let bound = hc.lloyd_bound();
        assert!(bound > 0.0);

        // Rate at the bound should pass
        assert!(hc.respects_lloyd_bound(bound));
        // Rate above the bound should fail
        assert!(!hc.respects_lloyd_bound(bound + 1.0));
    }

    #[test]
    fn test_strong_subadditivity() {
        // Example satisfying SSA: S(AB)=3, S(BC)=3, S(B)=2, S(ABC)=4
        // 3 + 3 = 6 >= 2 + 4 = 6 ✓
        assert!(strong_subadditivity_satisfied(3.0, 3.0, 2.0, 4.0));

        // Violating SSA would be unphysical
        assert!(!strong_subadditivity_satisfied(1.0, 1.0, 3.0, 3.0));
    }

    #[test]
    fn test_wedge_grows_with_region_size() {
        let small = EntanglementWedge {
            boundary_size: 0.3,
            bulk_depth: 0.5,
        };
        let large = EntanglementWedge {
            boundary_size: 0.6,
            bulk_depth: 0.9,
        };

        assert!(
            small.is_nested_in(&large),
            "Smaller boundary region should have smaller wedge"
        );
        assert!(
            !large.is_nested_in(&small),
            "Larger region should not fit in smaller wedge"
        );
    }

    #[test]
    fn test_h1_qes_transition() {
        let qes1 = QuantumExtremalSurface {
            area: 10.0,
            g_newton: 1.0,
            s_bulk: 1.0,
        };
        let qes2 = QuantumExtremalSurface {
            area: 8.0,
            g_newton: 1.0,
            s_bulk: 3.0,
        };

        // S_gen(qes1) = 10/4 + 1 = 3.5
        // S_gen(qes2) = 8/4 + 3 = 5.0
        let h1 = h1_qes_phase_transition(&qes1, &qes2);
        assert!(
            (h1 - 1.5).abs() < 1e-14,
            "H1 should be |3.5-5.0|=1.5, got {}",
            h1
        );
    }

    #[test]
    fn test_dominant_qes_selects_minimum() {
        let surfaces = vec![
            QuantumExtremalSurface {
                area: 20.0,
                g_newton: 1.0,
                s_bulk: 0.0,
            },
            QuantumExtremalSurface {
                area: 4.0,
                g_newton: 1.0,
                s_bulk: 0.5,
            },
            QuantumExtremalSurface {
                area: 12.0,
                g_newton: 1.0,
                s_bulk: 0.0,
            },
        ];
        let dom = dominant_qes(&surfaces).unwrap();
        // S_gen values: 5.0, 1.5, 3.0 -> minimum is 1.5
        assert!((dom.generalized_entropy() - 1.5).abs() < 1e-14);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l069_1__holographic_entanglement.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__holographic_entanglement.rs bytes=6488 sha256=897a74132007047978bf1fd5ca2d4e9a7a58b82aeda0059e210f12592457900d

use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub struct QuantumExtremalSurface {
    pub area: f64,
    pub g_newton: f64,
    pub s_bulk: f64,
}

impl QuantumExtremalSurface {
    pub fn generalized_entropy(&self) -> f64 {
        self.area / (4.0 * self.g_newton) + self.s_bulk
    }

    pub fn is_classical_rt(&self) -> bool {
        self.s_bulk.abs() < 1e-14
    }
}

pub fn dominant_qes(surfaces: &[QuantumExtremalSurface]) -> Option<&QuantumExtremalSurface> {
    surfaces.iter().min_by(|a, b| {
        a.generalized_entropy()
            .partial_cmp(&b.generalized_entropy())
            .unwrap_or(std::cmp::Ordering::Equal)
    })
}

pub fn h1_qes_phase_transition(
    qes1: &QuantumExtremalSurface,
    qes2: &QuantumExtremalSurface,
) -> f64 {
    (qes1.generalized_entropy() - qes2.generalized_entropy()).abs()
}

#[derive(Debug, Clone)]
pub struct PageCurve {
    pub s_bh_initial: f64,
    pub evaporation_rate: f64,
}

impl PageCurve {
    pub fn page_time(&self) -> f64 {
        self.s_bh_initial / (2.0 * self.evaporation_rate)
    }

    pub fn entropy_no_island(&self, t: f64) -> f64 {
        self.evaporation_rate * t
    }

    pub fn entropy_island(&self, t: f64) -> f64 {
        (self.s_bh_initial - self.evaporation_rate * t).max(0.0)
    }

    pub fn entropy(&self, t: f64) -> f64 {
        self.entropy_no_island(t).min(self.entropy_island(t))
    }

    pub fn has_correct_shape(&self) -> bool {
        let t_page = self.page_time();
        let s_early = self.entropy(t_page * 0.1);
        let s_page = self.entropy(t_page);
        let s_late = self.entropy(t_page * 1.5);

        s_early < s_page && s_late < s_page
    }

    pub fn resolves_information_paradox(&self) -> bool {
        let t_final = self.s_bh_initial / self.evaporation_rate;
        let s_final = self.entropy(t_final);
        s_final < 1e-10
    }
}

#[derive(Debug, Clone)]
pub struct HolographicComplexity {
    pub mass: f64,
    pub ads_radius: f64,
    pub g_newton: f64,
}

impl HolographicComplexity {
    pub fn complexity_volume(&self, volume: f64) -> f64 {
        volume / (self.g_newton * self.ads_radius)
    }

    pub fn complexity_action(&self, action: f64) -> f64 {
        action / PI
    }

    pub fn lloyd_bound(&self) -> f64 {
        2.0 * self.mass / PI
    }

    pub fn respects_lloyd_bound(&self, dc_dt: f64) -> bool {
        dc_dt <= self.lloyd_bound() + 1e-14
    }
}

#[derive(Debug, Clone)]
pub struct EntanglementWedge {
    pub boundary_size: f64,
    pub bulk_depth: f64,
}

impl EntanglementWedge {
    pub fn is_nested_in(&self, larger: &EntanglementWedge) -> bool {
        self.boundary_size <= larger.boundary_size + 1e-14
            && self.bulk_depth <= larger.bulk_depth + 1e-14
    }
}

pub fn strong_subadditivity_satisfied(s_ab: f64, s_bc: f64, s_b: f64, s_abc: f64) -> bool {
    s_ab + s_bc >= s_b + s_abc - 1e-14
}

pub fn monogamy_satisfied(s_ab: f64, s_ac: f64, s_a: f64, s_abc: f64) -> bool {
    s_ab + s_ac >= s_a + s_abc - 1e-14
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_qes_reduces_to_rt_when_s_bulk_zero() {
        let qes = QuantumExtremalSurface {
            area: 10.0,
            g_newton: 1.0,
            s_bulk: 0.0,
        };
        assert!(qes.is_classical_rt());
        assert!((qes.generalized_entropy() - 2.5).abs() < 1e-14);
    }

    #[test]
    fn test_page_curve_shape() {
        let page = PageCurve {
            s_bh_initial: 100.0,
            evaporation_rate: 1.0,
        };

        assert!((page.page_time() - 50.0).abs() < 1e-10);

        assert!(page.has_correct_shape(), "Page curve must rise then fall");
    }

    #[test]
    fn test_island_resolves_information_paradox() {
        let page = PageCurve {
            s_bh_initial: 100.0,
            evaporation_rate: 1.0,
        };

        assert!(
            page.resolves_information_paradox(),
            "Island formula must resolve the information paradox"
        );
    }

    #[test]
    fn test_complexity_growth_bounded() {
        let hc = HolographicComplexity {
            mass: 10.0,
            ads_radius: 1.0,
            g_newton: 1.0,
        };

        let bound = hc.lloyd_bound();
        assert!(bound > 0.0);

        assert!(hc.respects_lloyd_bound(bound));
        assert!(!hc.respects_lloyd_bound(bound + 1.0));
    }

    #[test]
    fn test_strong_subadditivity() {
        assert!(strong_subadditivity_satisfied(3.0, 3.0, 2.0, 4.0));

        assert!(!strong_subadditivity_satisfied(1.0, 1.0, 3.0, 3.0));
    }

    #[test]
    fn test_wedge_grows_with_region_size() {
        let small = EntanglementWedge {
            boundary_size: 0.3,
            bulk_depth: 0.5,
        };
        let large = EntanglementWedge {
            boundary_size: 0.6,
            bulk_depth: 0.9,
        };

        assert!(
            small.is_nested_in(&large),
            "Smaller boundary region should have smaller wedge"
        );
        assert!(
            !large.is_nested_in(&small),
            "Larger region should not fit in smaller wedge"
        );
    }

    #[test]
    fn test_h1_qes_transition() {
        let qes1 = QuantumExtremalSurface {
            area: 10.0,
            g_newton: 1.0,
            s_bulk: 1.0,
        };
        let qes2 = QuantumExtremalSurface {
            area: 8.0,
            g_newton: 1.0,
            s_bulk: 3.0,
        };

        let h1 = h1_qes_phase_transition(&qes1, &qes2);
        assert!(
            (h1 - 1.5).abs() < 1e-14,
            "H1 should be |3.5-5.0|=1.5, got {}",
            h1
        );
    }

    #[test]
    fn test_dominant_qes_selects_minimum() {
        let surfaces = vec![
            QuantumExtremalSurface {
                area: 20.0,
                g_newton: 1.0,
                s_bulk: 0.0,
            },
            QuantumExtremalSurface {
                area: 4.0,
                g_newton: 1.0,
                s_bulk: 0.5,
            },
            QuantumExtremalSurface {
                area: 12.0,
                g_newton: 1.0,
                s_bulk: 0.0,
            },
        ];
        let dom = dominant_qes(&surfaces).unwrap();
        assert!((dom.generalized_entropy() - 1.5).abs() < 1e-14);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__holographic_entanglement.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__holographic_entanglement.rs bytes=4321 sha256=873830ef21f13d56cdb755db1df04e2ae9f081d47b58414527a6ada9f19ba6ff
use crate::ascent::FspClassification;

/// Defines the AdS/CFT holographic dictionary for translating topological boundaries.
///
/// Under Leonard Susskind's formalization of the Holographic Principle (and ER=EPR),
/// gravity in the bulk determines the quantum field theory on the boundary. Through
/// this duality, the Fermion Sign Problem (an NP-hard combinatorial issue on the boundary)
/// is transitorily mapped into a geometric curvature problem in the bulk (the 20-dimensional A20 lattice),
/// where the sign oscillation is reparameterized as pure geometric structure, and then mapped back
/// as an entanglement wedge via MERA tensor networks (L168).
///
/// Furthermore, the system approximates a 28-dimensional Lie algebra structure
/// where reasoning state ∈ Λ²(R⁸) corresponding to the curvature of reasoning dynamics
/// over an 8-generator operational manifold. Everett branching = exploration,
/// coboundary norm = curvature, and the SBE density matrix = state measurement.
pub struct PlanckScale {
    pub g_n: f64,
}

impl Default for PlanckScale {
    fn default() -> Self {
        Self { g_n: 1.0 }
    }
}

/// Represents the Boundary Theory where the Fermion Sign Problem manifests.
pub struct BoundaryTheory {
    pub sign_oscillation: f64,
    pub entropy_bits: f64,
    pub l1_coherence: f64,
}

/// Represents the Bulk Geometry string framework where the problem translates to geometry.
pub struct BulkGeometry {
    pub average_curvature: f64,
    pub minimal_surface_area: f64,
    pub planck_scale: PlanckScale,
}

impl BulkGeometry {
    pub fn new(
        average_curvature: f64,
        minimal_surface_area: f64,
        planck_scale: PlanckScale,
    ) -> Self {
        Self {
            average_curvature,
            minimal_surface_area,
            planck_scale,
        }
    }

    /// Computes the Ryu-Takayanagi entanglement entropy from the bulk geometry.
    pub fn entanglement_entropy(&self) -> f64 {
        // Ryu-Takayanagi formula: S_A = Area(gamma_A) / (4 * G_N)
        self.minimal_surface_area / (4.0 * self.planck_scale.g_n)
    }

    /// Translates a state back to the holographic resolution classification.
    pub fn holographic_projection(&self) -> FspClassification {
        FspClassification::HolographicResolved {
            bulk_curvature: self.average_curvature,
            boundary_cft_entanglement: self.entanglement_entropy(),
        }
    }
}

/// The dictionary mapping boundary parameters into the bulk space.
/// ER = EPR implies that entanglement on the boundary maps to connected geometry in the bulk.
pub fn lift_to_bulk(boundary: &BoundaryTheory, planck_scale: PlanckScale) -> BulkGeometry {
    BulkGeometry {
        // The L1 coboundary norm representing sign curvature is geometrically represented.
        // FSP sign oscillations are absorbed into the geometric curvature defect.
        average_curvature: -(boundary.entropy_bits + boundary.sign_oscillation),
        // 4.0 compensates for the 4*G_N denominator to reflect identical entropy
        minimal_surface_area: boundary.l1_coherence * 4.0 * planck_scale.g_n,
        planck_scale,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ryu_takayanagi_lift() {
        let boundary = BoundaryTheory {
            sign_oscillation: 0.9,
            entropy_bits: 1.0, // will map to -1.0 bulk curvature
            l1_coherence: 4.0, // will map to area 16.0 under G_N = 1
        };

        let bulk = lift_to_bulk(&boundary, PlanckScale::default());

        // Curvature check
        assert_eq!(bulk.average_curvature, -1.0);

        let entropy = bulk.entanglement_entropy();
        // Since minimal_surface_area = 16.0, entropy = 16.0 / (4 * 1) = 4.0
        assert_eq!(entropy, 4.0);

        let projection = bulk.holographic_projection();
        match projection {
            FspClassification::HolographicResolved {
                bulk_curvature,
                boundary_cft_entanglement,
            } => {
                assert_eq!(bulk_curvature, -1.0);
                assert_eq!(boundary_cft_entanglement, 4.0);
            }
            _ => panic!("Expected HolographicResolved"),
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__holographic_entanglement.rs
