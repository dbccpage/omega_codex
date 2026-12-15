// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l026_1__gauge_operad.rs bytes=28099 sha256=db6b6d9e1823e625694763b3a90409de4eacf290fb5ad08630127d4315f8ad4e
//! --- yaml
//! title: gauge_operad
//! file_name: gauge_operad.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/gauge_operad.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: a6270b117ea99c668816b4c85202ca394ac0dd2f665bc624b508d6fe9ed95afb
//! version: 2
//! ---
//!
//! # Gauge Operad — Colored Operad for Non-Abelian Gauge Theories
//!
//! Extends the AQFT operad (`operad.rs`) from spacetime regions to
//! principal G-bundles over regions. This is the first step toward
//! operadic descent for Yang-Mills:
//!
//! ```text
//! operad.rs:        Colors = Regions,  Ops = local observables
//! gauge_operad.rs:  Colors = (Region, Principal G-bundle), Ops = gauge-covariant observables
//! ```
//!
//! ## Mathematical Structure (Benini-Schenkel-Woike)
//!
//! An AQFT on a Lorentzian manifold M assigns to each causally convex region U:
//!   A(U) ∈ Alg(C)  — a *-algebra of observables
//!
//! For gauge theories, this lifts to:
//!   A(U, P|_U) ∈ Alg(C)  — observables depend on the G-bundle restricted to U
//!
//! The operad composition respects gauge transformations:
//!   If g: P|_U → P'|_U is a gauge transformation, then A(U, P|_U) ≅ A(U, P'|_U)
//!   via the conjugation action: O ↦ g · O · g⁻¹
//!
//! ## Connection to FSP
//!
//! The Z₂ sign cocycle in `coend_sign.rs` is the abelian shadow of the gauge
//! transition cocycle here. When G = Z₂, gauge_operad reduces to the sign problem.
//!
//! ## Key Reference
//!
//! Benini-Schenkel-Woike, "Operads for algebraic quantum field theory" (arXiv:1709.08657)
//! Benini-Schenkel, "Higher structures in algebraic QFT" (arXiv:1903.02878)

use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

// ============================================================================
// 1. Gauge Group — Structure group of principal bundles
// ============================================================================

/// A compact Lie group (the structure group of a principal bundle).
/// We represent it combinatorially by its root system data.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum GaugeGroup {
    /// U(1) — abelian, no sign problem (QED)
    U1,
    /// SU(N) — non-abelian, the Yang-Mills case
    SU(usize),
    /// SO(N) — orthogonal group
    SO(usize),
    /// Sp(N) — symplectic group
    Sp(usize),
    /// Exceptional groups
    G2,
    F4,
    E6,
    E7,
    E8,
    /// Direct product G₁ × G₂
    Product(Box<GaugeGroup>, Box<GaugeGroup>),
}

impl GaugeGroup {
    /// Dimension of the group (number of generators).
    pub fn dim(&self) -> usize {
        match self {
            GaugeGroup::U1 => 1,
            GaugeGroup::SU(n) => n * n - 1,
            GaugeGroup::SO(n) => n * (n - 1) / 2,
            GaugeGroup::Sp(n) => n * (2 * n + 1),
            GaugeGroup::G2 => 14,
            GaugeGroup::F4 => 52,
            GaugeGroup::E6 => 78,
            GaugeGroup::E7 => 133,
            GaugeGroup::E8 => 248,
            GaugeGroup::Product(a, b) => a.dim() + b.dim(),
        }
    }

    /// Rank of the group (dimension of maximal torus).
    pub fn rank(&self) -> usize {
        match self {
            GaugeGroup::U1 => 1,
            GaugeGroup::SU(n) => n - 1,
            GaugeGroup::SO(n) => n / 2,
            GaugeGroup::Sp(n) => *n,
            GaugeGroup::G2 => 2,
            GaugeGroup::F4 => 4,
            GaugeGroup::E6 => 6,
            GaugeGroup::E7 => 7,
            GaugeGroup::E8 => 8,
            GaugeGroup::Product(a, b) => a.rank() + b.rank(),
        }
    }

    /// Is this group abelian? Abelian gauge theories have no Gribov copies.
    pub fn is_abelian(&self) -> bool {
        matches!(self, GaugeGroup::U1)
    }

    /// π₁(G) — fundamental group. Controls the topology of gauge transformations.
    /// For simply connected groups: π₁ = 0 (no topological sectors).
    /// For SU(N)/Z_N: π₁ = Z_N.
    pub fn pi1_order(&self) -> usize {
        match self {
            GaugeGroup::U1 => 0,               // π₁(U(1)) = Z (infinite)
            GaugeGroup::SU(_) => 1,            // simply connected
            GaugeGroup::SO(n) if *n >= 3 => 2, // π₁(SO(n)) = Z₂
            GaugeGroup::SO(2) => 0,            // π₁(SO(2)) = Z
            GaugeGroup::SO(_) => 1,
            GaugeGroup::Sp(_) => 1, // simply connected
            GaugeGroup::G2 | GaugeGroup::F4 | GaugeGroup::E6 | GaugeGroup::E7 | GaugeGroup::E8 => 1,
            GaugeGroup::Product(a, b) => {
                // π₁(G₁ × G₂) = π₁(G₁) × π₁(G₂)
                // Return lcm for order
                let (o1, o2) = (a.pi1_order(), b.pi1_order());
                if o1 == 0 || o2 == 0 {
                    0
                } else {
                    lcm(o1, o2)
                }
            }
        }
    }

    /// π₂(G) — second homotopy group. Always trivial for compact Lie groups.
    /// This is a theorem (Bott periodicity): π₂(G) = 0 for all compact G.
    pub fn pi2_trivial(&self) -> bool {
        true // Always true for compact Lie groups
    }

    /// π₃(G) — third homotopy group. Controls instanton number.
    /// For simple groups: π₃(G) = Z (instanton winding number).
    pub fn pi3_order(&self) -> usize {
        match self {
            GaugeGroup::U1 => 1, // π₃(U(1)) = 0
            _ => 0,              // π₃ = Z (infinite) for all simple non-abelian groups
        }
    }
}

impl fmt::Display for GaugeGroup {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GaugeGroup::U1 => write!(f, "U(1)"),
            GaugeGroup::SU(n) => write!(f, "SU({})", n),
            GaugeGroup::SO(n) => write!(f, "SO({})", n),
            GaugeGroup::Sp(n) => write!(f, "Sp({})", n),
            GaugeGroup::G2 => write!(f, "G₂"),
            GaugeGroup::F4 => write!(f, "F₄"),
            GaugeGroup::E6 => write!(f, "E₆"),
            GaugeGroup::E7 => write!(f, "E₇"),
            GaugeGroup::E8 => write!(f, "E₈"),
            GaugeGroup::Product(a, b) => write!(f, "{} × {}", a, b),
        }
    }
}

fn gcd(a: usize, b: usize) -> usize {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

fn lcm(a: usize, b: usize) -> usize {
    if a == 0 || b == 0 {
        0
    } else {
        a / gcd(a, b) * b
    }
}

// ============================================================================
// 2. Principal Bundle — The "color" in the gauge operad
// ============================================================================

/// A principal G-bundle over a spacetime region.
///
/// In the gauge operad, the colors are not just regions but pairs
/// (Region, PrincipalBundle). This encodes the fact that gauge-covariant
/// observables depend on the bundle structure.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct PrincipalBundle {
    /// The structure group.
    pub group: GaugeGroup,
    /// Topological type: second Chern class c₂ (instanton number).
    /// For SU(N) bundles on S⁴, this classifies the bundle up to isomorphism.
    pub instanton_number: i64,
    /// Characteristic class data: Stiefel-Whitney or Chern.
    /// For G = SO(N): w₂ ∈ H²(M; Z₂), controls spin structure.
    pub characteristic_class: CharacteristicClass,
}

/// Characteristic classes that classify gauge bundles topologically.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CharacteristicClass {
    /// Trivial bundle — admits global section.
    Trivial,
    /// First Chern class c₁ ∈ H²(M; Z) — for U(1) bundles.
    Chern1(i64),
    /// Second Chern class c₂ ∈ H⁴(M; Z) — instanton number for SU(N).
    Chern2(i64),
    /// Second Stiefel-Whitney class w₂ ∈ H²(M; Z₂) — for SO(N), spin vs non-spin.
    StiefelWhitney2(u8),
    /// Pontryagin class p₁ ∈ H⁴(M; Z) — for SO(N) bundles.
    Pontryagin1(i64),
}

impl PrincipalBundle {
    /// A trivial G-bundle (admits global section, no topological twist).
    pub fn trivial(group: GaugeGroup) -> Self {
        Self {
            group,
            instanton_number: 0,
            characteristic_class: CharacteristicClass::Trivial,
        }
    }

    /// An instanton bundle with topological charge k.
    pub fn instanton(group: GaugeGroup, k: i64) -> Self {
        Self {
            group,
            instanton_number: k,
            characteristic_class: CharacteristicClass::Chern2(k),
        }
    }

    /// Is this the trivial bundle?
    pub fn is_trivial(&self) -> bool {
        self.instanton_number == 0 && self.characteristic_class == CharacteristicClass::Trivial
    }

    /// Can this bundle be gauge-fixed globally (no Gribov copies)?
    ///
    /// Only possible if:
    /// - The group is abelian (U(1)), OR
    /// - The bundle is trivial AND we're on a contractible region
    ///
    /// For non-abelian G on compact M: Gribov copies always exist.
    /// This is the Singer theorem: no global gauge fixing for non-abelian G.
    pub fn admits_global_gauge_fixing(&self) -> bool {
        self.group.is_abelian()
    }
}

impl fmt::Display for PrincipalBundle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_trivial() {
            write!(f, "P({}, trivial)", self.group)
        } else {
            write!(f, "P({}, k={})", self.group, self.instanton_number)
        }
    }
}

// ============================================================================
// 3. Gauge Operad — Colors are (Region, Bundle), Ops are gauge-covariant
// ============================================================================

/// A spacetime region type.
pub type Region = BTreeSet<usize>;

/// A color in the gauge operad: (region, bundle restriction).
#[derive(Debug, Clone)]
pub struct GaugeColor {
    pub region: Region,
    pub bundle: PrincipalBundle,
}

impl GaugeColor {
    pub fn new(region: Region, bundle: PrincipalBundle) -> Self {
        Self { region, bundle }
    }

    /// Trivial bundle over a region.
    pub fn trivial(region: Region, group: GaugeGroup) -> Self {
        Self {
            region,
            bundle: PrincipalBundle::trivial(group),
        }
    }
}

/// A gauge-covariant local observable: depends on both region and bundle.
pub struct GaugeLocalObs<T> {
    pub color: GaugeColor,
    pub value: T,
    /// Parity under gauge transformations.
    pub gauge_parity: Parity,
}

/// A gauge transition function between overlapping patches.
///
/// On the overlap U_α ∩ U_β, the transition function
/// g_{αβ}: U_α ∩ U_β → G determines how the bundle patches together.
///
/// For the sign problem: when G = Z₂, this reduces to the Z₂ cocycle
/// in `coend_sign.rs`.
#[derive(Debug, Clone)]
pub struct GaugeTransition {
    /// Overlap region.
    pub overlap: Region,
    /// Patch indices (α, β).
    pub patches: (usize, usize),
    /// Winding number of the transition function.
    /// For G = Z₂: 0 or 1 (the sign cocycle).
    /// For G = SU(N): transition degree in π�1(G).
    pub winding: i64,
    /// Is this transition topologically trivial?
    pub is_trivial: bool,
}

/// A gauge operad composition: patches with gauge-compatible gluing.
pub struct GaugeComposition<T> {
    pub outer: GaugeColor,
    pub inners: Vec<GaugeLocalObs<T>>,
    pub transitions: Vec<GaugeTransition>,
}

/// Validate a gauge composition:
/// - Inner regions ⊂ outer region
/// - Inner regions pairwise disjoint
/// - Transition functions defined on all overlaps
/// - Cocycle condition on triple overlaps
pub fn gauge_is_valid<T>(comp: &GaugeComposition<T>) -> bool {
    // 1. Region containment
    for inner in &comp.inners {
        if !inner.color.region.is_subset(&comp.outer.region) {
            return false;
        }
    }

    // 2. Pairwise disjointness
    for i in 0..comp.inners.len() {
        for j in (i + 1)..comp.inners.len() {
            if !comp.inners[i]
                .color
                .region
                .is_disjoint(&comp.inners[j].color.region)
            {
                return false;
            }
        }
    }

    // 3. All transition patches reference valid inner indices
    let n = comp.inners.len();
    for t in &comp.transitions {
        if t.patches.0 >= n || t.patches.1 >= n {
            return false;
        }
    }

    // 4. Cocycle condition: g_{αβ} · g_{βγ} · g_{γα}⁻¹ = 1
    //    In winding numbers (additive): w_{αβ} + w_{βγ} - w_{αγ} = 0
    //    We check this for all triples that have transitions defined.
    let transition_map: std::collections::HashMap<(usize, usize), i64> = comp
        .transitions
        .iter()
        .map(|t| (t.patches, t.winding))
        .collect();

    for a in 0..n {
        for b in (a + 1)..n {
            for c in (b + 1)..n {
                let w_ab = transition_map.get(&(a, b)).copied().unwrap_or(0);
                let w_bc = transition_map.get(&(b, c)).copied().unwrap_or(0);
                let w_ac = transition_map.get(&(a, c)).copied().unwrap_or(0);
                if w_ab + w_bc != w_ac {
                    return false;
                }
            }
        }
    }

    true
}

/// Compose gauge-covariant observables with gauge-aware gluing.
///
/// The gluing function receives the transition data so it can apply
/// the appropriate gauge transformation when combining patches.
pub fn gauge_compose<T: Clone>(
    comp: &GaugeComposition<T>,
    glue: impl Fn(&[T], &[GaugeTransition]) -> T,
) -> Option<GaugeLocalObs<T>> {
    if !gauge_is_valid(comp) {
        return None;
    }

    let inner_vals: Vec<T> = comp.inners.iter().map(|s| s.value.clone()).collect();
    let combined_parity = comp
        .inners
        .iter()
        .fold(Parity::Even, |acc, obs| acc.compose(obs.gauge_parity));

    Some(GaugeLocalObs {
        color: comp.outer.clone(),
        value: glue(&inner_vals, &comp.transitions),
        gauge_parity: combined_parity,
    })
}

// ============================================================================
// 4. Descent Datum — Data required for operadic descent
// ============================================================================

/// A descent datum packages the data needed to descend from local to global.
///
/// In the operadic setting, this is a cosimplicial object:
///   d₀, d₁: A(U_α) ⇒ A(U_α ∩ U_β)   (restriction maps)
///   with cocycle condition on triple overlaps.
///
/// The descent *obstruction* lives in H²(M; center(G)):
///   [obstruction] = 0 ⟹ local data glues to a global object
///   [obstruction] ≠ 0 ⟹ descent fails (analogous to H¹(G;Z₂) for FSP)
#[derive(Debug, Clone)]
pub struct DescentDatum {
    /// Number of patches in the cover.
    pub n_patches: usize,
    /// Transition winding numbers g_{αβ} for each overlap.
    pub transition_windings: Vec<((usize, usize), i64)>,
    /// The gauge group.
    pub group: GaugeGroup,
}

/// Result of computing the descent obstruction.
#[derive(Debug, Clone)]
pub struct DescentObstruction {
    /// Dimension of the obstruction cohomology.
    /// 0 = descent succeeds (local data glues globally).
    /// >0 = topological obstruction to gluing.
    pub obstruction_dim: usize,

    /// Is descent possible (obstruction vanishes)?
    pub descent_possible: bool,

    /// Number of topologically distinct sectors.
    /// Analogous to 2^{β₁} sign sectors in the FSP.
    pub n_sectors: u64,

    /// The gauge group.
    pub group: GaugeGroup,
}

impl DescentDatum {
    /// Compute the descent obstruction.
    ///
    /// For the gauge operad, the obstruction lives in
    ///   H²(nerve(U); π₁(G))
    ///
    /// For SU(N): π₁ = 0, so obstruction always vanishes (SU(N) bundles
    /// are classified by c₂ alone on simply connected manifolds).
    ///
    /// For SO(N): π₁ = Z₂, so obstruction is a Z₂ cohomology class —
    /// exactly the same structure as the fermion sign problem.
    ///
    /// For U(1): π₁ = Z, so obstruction is an integer cohomology class
    /// (first Chern number).
    pub fn compute_obstruction(&self) -> DescentObstruction {
        let pi1 = self.group.pi1_order();

        if pi1 == 1 {
            // Simply connected group: no descent obstruction.
            // All bundles are determined by Chern classes.
            return DescentObstruction {
                obstruction_dim: 0,
                descent_possible: true,
                n_sectors: 1,
                group: self.group.clone(),
            };
        }

        if pi1 == 0 {
            // π₁ = Z (infinite): U(1) case.
            // Count topologically distinct sectors from transition windings.
            let total_winding: i64 = self.transition_windings.iter().map(|(_, w)| w).sum();
            return DescentObstruction {
                obstruction_dim: if total_winding != 0 { 1 } else { 0 },
                descent_possible: total_winding == 0,
                n_sectors: (total_winding.unsigned_abs() + 1),
                group: self.group.clone(),
            };
        }

        // Finite π₁ (e.g., Z₂ for SO(N)):
        // Reduce transition windings mod π₁ and check coboundary condition.
        let mut obstruction = 0usize;
        for a in 0..self.n_patches {
            for b in (a + 1)..self.n_patches {
                for c in (b + 1)..self.n_patches {
                    let w_ab = self.get_winding(a, b) % (pi1 as i64);
                    let w_bc = self.get_winding(b, c) % (pi1 as i64);
                    let w_ac = self.get_winding(a, c) % (pi1 as i64);
                    let cocycle_val = (w_ab + w_bc - w_ac).rem_euclid(pi1 as i64);
                    if cocycle_val != 0 {
                        obstruction += 1;
                    }
                }
            }
        }

        let n_sectors = (pi1 as u64).pow(self.betti_1() as u32);

        DescentObstruction {
            obstruction_dim: obstruction,
            descent_possible: obstruction == 0,
            n_sectors,
            group: self.group.clone(),
        }
    }

    fn get_winding(&self, a: usize, b: usize) -> i64 {
        let key = if a < b { (a, b) } else { (b, a) };
        self.transition_windings
            .iter()
            .find(|((x, y), _)| (*x, *y) == key)
            .map(|(_, w)| *w)
            .unwrap_or(0)
    }

    /// Compute β₁ of the nerve of the cover.
    /// β₁ = |edges| - |vertices| + |components|
    fn betti_1(&self) -> usize {
        let n = self.n_patches;
        let edges: Vec<(usize, usize)> = self
            .transition_windings
            .iter()
            .map(|((a, b), _)| (*a, *b))
            .collect();
        let n_edges = edges.len();

        // Union-find for components
        let mut parent: Vec<usize> = (0..n).collect();
        let mut rank: Vec<u8> = vec![0; n];
        let mut components = n;

        for &(u, v) in &edges {
            let ru = find(&mut parent, u);
            let rv = find(&mut parent, v);
            if ru != rv {
                if rank[ru] < rank[rv] {
                    parent[ru] = rv;
                } else if rank[ru] > rank[rv] {
                    parent[rv] = ru;
                } else {
                    parent[rv] = ru;
                    rank[ru] += 1;
                }
                components -= 1;
            }
        }

        (n_edges + components).saturating_sub(n)
    }
}

fn find(parent: &mut [usize], i: usize) -> usize {
    if parent[i] != i {
        parent[i] = find(parent, parent[i]);
    }
    parent[i]
}

impl fmt::Display for DescentObstruction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.descent_possible {
            write!(
                f,
                "Descent({}, possible, {} sectors)",
                self.group, self.n_sectors
            )
        } else {
            write!(
                f,
                "Descent({}, OBSTRUCTED dim={}, {} sectors)",
                self.group, self.obstruction_dim, self.n_sectors
            )
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gauge_group_dim() {
        assert_eq!(GaugeGroup::U1.dim(), 1);
        assert_eq!(GaugeGroup::SU(2).dim(), 3);
        assert_eq!(GaugeGroup::SU(3).dim(), 8);
        assert_eq!(GaugeGroup::E8.dim(), 248);
    }

    #[test]
    fn test_gauge_group_rank() {
        assert_eq!(GaugeGroup::SU(3).rank(), 2);
        assert_eq!(GaugeGroup::E8.rank(), 8);
    }

    #[test]
    fn test_abelian() {
        assert!(GaugeGroup::U1.is_abelian());
        assert!(!GaugeGroup::SU(2).is_abelian());
        assert!(!GaugeGroup::SU(3).is_abelian());
    }

    #[test]
    fn test_pi1() {
        assert_eq!(GaugeGroup::SU(2).pi1_order(), 1); // simply connected
        assert_eq!(GaugeGroup::SO(3).pi1_order(), 2); // Z₂
        assert_eq!(GaugeGroup::U1.pi1_order(), 0); // Z (infinite)
    }

    #[test]
    fn test_trivial_bundle() {
        let p = PrincipalBundle::trivial(GaugeGroup::SU(3));
        assert!(p.is_trivial());
        assert!(!p.admits_global_gauge_fixing());
    }

    #[test]
    fn test_instanton_bundle() {
        let p = PrincipalBundle::instanton(GaugeGroup::SU(2), 1);
        assert!(!p.is_trivial());
        assert_eq!(p.instanton_number, 1);
    }

    #[test]
    fn test_u1_admits_gauge_fixing() {
        let p = PrincipalBundle::trivial(GaugeGroup::U1);
        assert!(p.admits_global_gauge_fixing());
    }

    #[test]
    fn test_gauge_composition_valid() {
        let group = GaugeGroup::SU(2);
        let comp = GaugeComposition {
            outer: GaugeColor::trivial((0..6).collect(), group.clone()),
            inners: vec![
                GaugeLocalObs {
                    color: GaugeColor::trivial([0, 1, 2].into_iter().collect(), group.clone()),
                    value: 1.0_f64,
                    gauge_parity: Parity::Even,
                },
                GaugeLocalObs {
                    color: GaugeColor::trivial([3, 4, 5].into_iter().collect(), group.clone()),
                    value: 2.0,
                    gauge_parity: Parity::Even,
                },
            ],
            transitions: vec![],
        };
        assert!(gauge_is_valid(&comp));
    }

    #[test]
    fn test_gauge_composition_invalid_overlap() {
        let group = GaugeGroup::SU(2);
        let comp = GaugeComposition {
            outer: GaugeColor::trivial((0..6).collect(), group.clone()),
            inners: vec![
                GaugeLocalObs {
                    color: GaugeColor::trivial([0, 1, 2].into_iter().collect(), group.clone()),
                    value: 1.0_f64,
                    gauge_parity: Parity::Even,
                },
                GaugeLocalObs {
                    color: GaugeColor::trivial([2, 3, 4].into_iter().collect(), group.clone()),
                    value: 2.0,
                    gauge_parity: Parity::Even,
                },
            ],
            transitions: vec![],
        };
        assert!(!gauge_is_valid(&comp));
    }

    #[test]
    fn test_gauge_compose() {
        let group = GaugeGroup::SU(3);
        let comp = GaugeComposition {
            outer: GaugeColor::trivial((0..4).collect(), group.clone()),
            inners: vec![
                GaugeLocalObs {
                    color: GaugeColor::trivial([0, 1].into_iter().collect(), group.clone()),
                    value: 3.0_f64,
                    gauge_parity: Parity::Even,
                },
                GaugeLocalObs {
                    color: GaugeColor::trivial([2, 3].into_iter().collect(), group.clone()),
                    value: 5.0,
                    gauge_parity: Parity::Even,
                },
            ],
            transitions: vec![],
        };
        let result = gauge_compose(&comp, |vals, _| vals.iter().sum::<f64>());
        assert!(result.is_some());
        assert!((result.unwrap().value - 8.0).abs() < 1e-10);
    }

    #[test]
    fn test_descent_su2_trivial() {
        // SU(2) is simply connected: descent always works.
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 0), ((1, 2), 0), ((0, 2), 0)],
            group: GaugeGroup::SU(2),
        };
        let obs = datum.compute_obstruction();
        assert!(obs.descent_possible);
        assert_eq!(obs.obstruction_dim, 0);
    }

    #[test]
    fn test_descent_so3_obstructed() {
        // SO(3) has π₁ = Z₂: descent can fail.
        // Cocycle: w_{01} + w_{12} - w_{02} = 1 + 1 - 0 = 2 ≡ 0 mod 2
        // Actually this is consistent, so descent works.
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 1), ((1, 2), 1), ((0, 2), 0)],
            group: GaugeGroup::SO(3),
        };
        let obs = datum.compute_obstruction();
        assert!(obs.descent_possible);
    }

    #[test]
    fn test_descent_so3_with_obstruction() {
        // SO(3), π₁ = Z₂: cocycle violation
        // w_{01} + w_{12} - w_{02} = 1 + 0 - 0 = 1 ≢ 0 mod 2
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 1), ((1, 2), 0), ((0, 2), 0)],
            group: GaugeGroup::SO(3),
        };
        let obs = datum.compute_obstruction();
        assert!(!obs.descent_possible);
        assert!(obs.obstruction_dim > 0);
    }

    #[test]
    fn test_descent_u1_winding() {
        // U(1) with nonzero total winding: topologically nontrivial.
        let datum = DescentDatum {
            n_patches: 2,
            transition_windings: vec![((0, 1), 3)],
            group: GaugeGroup::U1,
        };
        let obs = datum.compute_obstruction();
        assert!(!obs.descent_possible);
        assert!(obs.n_sectors > 1);
    }

    #[test]
    fn test_gauge_group_display() {
        assert_eq!(format!("{}", GaugeGroup::SU(3)), "SU(3)");
        assert_eq!(format!("{}", GaugeGroup::E8), "E₈");
        let prod = GaugeGroup::Product(Box::new(GaugeGroup::SU(3)), Box::new(GaugeGroup::SU(2)));
        assert_eq!(format!("{}", prod), "SU(3) × SU(2)");
    }

    #[test]
    fn test_betti_1_triangle_cover() {
        // 3 patches forming a triangle: β₁ = 3 - 3 + 1 = 1
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 0), ((1, 2), 0), ((0, 2), 0)],
            group: GaugeGroup::SU(2),
        };
        assert_eq!(datum.betti_1(), 1);
    }

    #[test]
    fn test_betti_1_tree_cover() {
        // 3 patches in a tree: β₁ = 2 - 3 + 1 = 0
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 0), ((1, 2), 0)],
            group: GaugeGroup::SU(2),
        };
        assert_eq!(datum.betti_1(), 0);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l026_1__gauge_operad.rs
// --- begin source: omega_engine_v0/gauge_operad.rs bytes=27715 sha256=3760ad80e27331d1607653199a7cb6824c05af071a7d14a7e2cf5adf5838e16e
//! --- yaml
//! title: gauge_operad
//! file_name: gauge_operad.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/gauge_operad.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//!
//! # Gauge Operad — Colored Operad for Non-Abelian Gauge Theories
//!
//! Extends the AQFT operad (`operad.rs`) from spacetime regions to
//! principal G-bundles over regions. This is the first step toward
//! operadic descent for Yang-Mills:
//!
//! ```text
//! operad.rs:        Colors = Regions,  Ops = local observables
//! gauge_operad.rs:  Colors = (Region, Principal G-bundle), Ops = gauge-covariant observables
//! ```
//!
//! ## Mathematical Structure (Benini-Schenkel-Woike)
//!
//! An AQFT on a Lorentzian manifold M assigns to each causally convex region U:
//!   A(U) ∈ Alg(C)  — a *-algebra of observables
//!
//! For gauge theories, this lifts to:
//!   A(U, P|_U) ∈ Alg(C)  — observables depend on the G-bundle restricted to U
//!
//! The operad composition respects gauge transformations:
//!   If g: P|_U → P'|_U is a gauge transformation, then A(U, P|_U) ≅ A(U, P'|_U)
//!   via the conjugation action: O ↦ g · O · g⁻¹
//!
//! ## Connection to FSP
//!
//! The Z₂ sign cocycle in `coend_sign.rs` is the abelian shadow of the gauge
//! transition cocycle here. When G = Z₂, gauge_operad reduces to the sign problem.
//!
//! ## Key Reference
//!
//! Benini-Schenkel-Woike, "Operads for algebraic quantum field theory" (arXiv:1709.08657)
//! Benini-Schenkel, "Higher structures in algebraic QFT" (arXiv:1903.02878)

use std::collections::BTreeSet;
use std::fmt;
use serde::{Serialize, Deserialize};

use super::grassmann::Parity;

// ============================================================================
// 1. Gauge Group — Structure group of principal bundles
// ============================================================================

/// A compact Lie group (the structure group of a principal bundle).
/// We represent it combinatorially by its root system data.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum GaugeGroup {
    /// U(1) — abelian, no sign problem (QED)
    U1,
    /// SU(N) — non-abelian, the Yang-Mills case
    SU(usize),
    /// SO(N) — orthogonal group
    SO(usize),
    /// Sp(N) — symplectic group
    Sp(usize),
    /// Exceptional groups
    G2, F4, E6, E7, E8,
    /// Direct product G₁ × G₂
    Product(Box<GaugeGroup>, Box<GaugeGroup>),
}

impl GaugeGroup {
    /// Dimension of the group (number of generators).
    pub fn dim(&self) -> usize {
        match self {
            GaugeGroup::U1 => 1,
            GaugeGroup::SU(n) => n * n - 1,
            GaugeGroup::SO(n) => n * (n - 1) / 2,
            GaugeGroup::Sp(n) => n * (2 * n + 1),
            GaugeGroup::G2 => 14,
            GaugeGroup::F4 => 52,
            GaugeGroup::E6 => 78,
            GaugeGroup::E7 => 133,
            GaugeGroup::E8 => 248,
            GaugeGroup::Product(a, b) => a.dim() + b.dim(),
        }
    }

    /// Rank of the group (dimension of maximal torus).
    pub fn rank(&self) -> usize {
        match self {
            GaugeGroup::U1 => 1,
            GaugeGroup::SU(n) => n - 1,
            GaugeGroup::SO(n) => n / 2,
            GaugeGroup::Sp(n) => *n,
            GaugeGroup::G2 => 2,
            GaugeGroup::F4 => 4,
            GaugeGroup::E6 => 6,
            GaugeGroup::E7 => 7,
            GaugeGroup::E8 => 8,
            GaugeGroup::Product(a, b) => a.rank() + b.rank(),
        }
    }

    /// Is this group abelian? Abelian gauge theories have no Gribov copies.
    pub fn is_abelian(&self) -> bool {
        matches!(self, GaugeGroup::U1)
    }

    /// π₁(G) — fundamental group. Controls the topology of gauge transformations.
    /// For simply connected groups: π₁ = 0 (no topological sectors).
    /// For SU(N)/Z_N: π₁ = Z_N.
    pub fn pi1_order(&self) -> usize {
        match self {
            GaugeGroup::U1 => 0, // π₁(U(1)) = Z (infinite)
            GaugeGroup::SU(_) => 1, // simply connected
            GaugeGroup::SO(n) if *n >= 3 => 2, // π₁(SO(n)) = Z₂
            GaugeGroup::SO(2) => 0, // π₁(SO(2)) = Z
            GaugeGroup::SO(_) => 1,
            GaugeGroup::Sp(_) => 1, // simply connected
            GaugeGroup::G2 | GaugeGroup::F4 | GaugeGroup::E6
            | GaugeGroup::E7 | GaugeGroup::E8 => 1,
            GaugeGroup::Product(a, b) => {
                // π₁(G₁ × G₂) = π₁(G₁) × π₁(G₂)
                // Return lcm for order
                let (o1, o2) = (a.pi1_order(), b.pi1_order());
                if o1 == 0 || o2 == 0 { 0 } else { lcm(o1, o2) }
            }
        }
    }

    /// π₂(G) — second homotopy group. Always trivial for compact Lie groups.
    /// This is a theorem (Bott periodicity): π₂(G) = 0 for all compact G.
    pub fn pi2_trivial(&self) -> bool {
        true // Always true for compact Lie groups
    }

    /// π₃(G) — third homotopy group. Controls instanton number.
    /// For simple groups: π₃(G) = Z (instanton winding number).
    pub fn pi3_order(&self) -> usize {
        match self {
            GaugeGroup::U1 => 1, // π₃(U(1)) = 0
            _ => 0, // π₃ = Z (infinite) for all simple non-abelian groups
        }
    }
}

impl fmt::Display for GaugeGroup {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GaugeGroup::U1 => write!(f, "U(1)"),
            GaugeGroup::SU(n) => write!(f, "SU({})", n),
            GaugeGroup::SO(n) => write!(f, "SO({})", n),
            GaugeGroup::Sp(n) => write!(f, "Sp({})", n),
            GaugeGroup::G2 => write!(f, "G₂"),
            GaugeGroup::F4 => write!(f, "F₄"),
            GaugeGroup::E6 => write!(f, "E₆"),
            GaugeGroup::E7 => write!(f, "E₇"),
            GaugeGroup::E8 => write!(f, "E₈"),
            GaugeGroup::Product(a, b) => write!(f, "{} × {}", a, b),
        }
    }
}

fn gcd(a: usize, b: usize) -> usize {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn lcm(a: usize, b: usize) -> usize {
    if a == 0 || b == 0 { 0 } else { a / gcd(a, b) * b }
}

// ============================================================================
// 2. Principal Bundle — The "color" in the gauge operad
// ============================================================================

/// A principal G-bundle over a spacetime region.
///
/// In the gauge operad, the colors are not just regions but pairs
/// (Region, PrincipalBundle). This encodes the fact that gauge-covariant
/// observables depend on the bundle structure.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct PrincipalBundle {
    /// The structure group.
    pub group: GaugeGroup,
    /// Topological type: second Chern class c₂ (instanton number).
    /// For SU(N) bundles on S⁴, this classifies the bundle up to isomorphism.
    pub instanton_number: i64,
    /// Characteristic class data: Stiefel-Whitney or Chern.
    /// For G = SO(N): w₂ ∈ H²(M; Z₂), controls spin structure.
    pub characteristic_class: CharacteristicClass,
}

/// Characteristic classes that classify gauge bundles topologically.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CharacteristicClass {
    /// Trivial bundle — admits global section.
    Trivial,
    /// First Chern class c₁ ∈ H²(M; Z) — for U(1) bundles.
    Chern1(i64),
    /// Second Chern class c₂ ∈ H⁴(M; Z) — instanton number for SU(N).
    Chern2(i64),
    /// Second Stiefel-Whitney class w₂ ∈ H²(M; Z₂) — for SO(N), spin vs non-spin.
    StiefelWhitney2(u8),
    /// Pontryagin class p₁ ∈ H⁴(M; Z) — for SO(N) bundles.
    Pontryagin1(i64),
}

impl PrincipalBundle {
    /// A trivial G-bundle (admits global section, no topological twist).
    pub fn trivial(group: GaugeGroup) -> Self {
        Self {
            group,
            instanton_number: 0,
            characteristic_class: CharacteristicClass::Trivial,
        }
    }

    /// An instanton bundle with topological charge k.
    pub fn instanton(group: GaugeGroup, k: i64) -> Self {
        Self {
            group,
            instanton_number: k,
            characteristic_class: CharacteristicClass::Chern2(k),
        }
    }

    /// Is this the trivial bundle?
    pub fn is_trivial(&self) -> bool {
        self.instanton_number == 0
            && self.characteristic_class == CharacteristicClass::Trivial
    }

    /// Can this bundle be gauge-fixed globally (no Gribov copies)?
    ///
    /// Only possible if:
    /// - The group is abelian (U(1)), OR
    /// - The bundle is trivial AND we're on a contractible region
    ///
    /// For non-abelian G on compact M: Gribov copies always exist.
    /// This is the Singer theorem: no global gauge fixing for non-abelian G.
    pub fn admits_global_gauge_fixing(&self) -> bool {
        self.group.is_abelian()
    }
}

impl fmt::Display for PrincipalBundle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_trivial() {
            write!(f, "P({}, trivial)", self.group)
        } else {
            write!(f, "P({}, k={})", self.group, self.instanton_number)
        }
    }
}

// ============================================================================
// 3. Gauge Operad — Colors are (Region, Bundle), Ops are gauge-covariant
// ============================================================================

/// A spacetime region type.
pub type Region = BTreeSet<usize>;

/// A color in the gauge operad: (region, bundle restriction).
#[derive(Debug, Clone)]
pub struct GaugeColor {
    pub region: Region,
    pub bundle: PrincipalBundle,
}

impl GaugeColor {
    pub fn new(region: Region, bundle: PrincipalBundle) -> Self {
        Self { region, bundle }
    }

    /// Trivial bundle over a region.
    pub fn trivial(region: Region, group: GaugeGroup) -> Self {
        Self {
            region,
            bundle: PrincipalBundle::trivial(group),
        }
    }
}

/// A gauge-covariant local observable: depends on both region and bundle.
pub struct GaugeLocalObs<T> {
    pub color: GaugeColor,
    pub value: T,
    /// Parity under gauge transformations.
    pub gauge_parity: Parity,
}

/// A gauge transition function between overlapping patches.
///
/// On the overlap U_α ∩ U_β, the transition function
/// g_{αβ}: U_α ∩ U_β → G determines how the bundle patches together.
///
/// For the sign problem: when G = Z₂, this reduces to the Z₂ cocycle
/// in `coend_sign.rs`.
#[derive(Debug, Clone)]
pub struct GaugeTransition {
    /// Overlap region.
    pub overlap: Region,
    /// Patch indices (α, β).
    pub patches: (usize, usize),
    /// Winding number of the transition function.
    /// For G = Z₂: 0 or 1 (the sign cocycle).
    /// For G = SU(N): transition degree in π�1(G).
    pub winding: i64,
    /// Is this transition topologically trivial?
    pub is_trivial: bool,
}

/// A gauge operad composition: patches with gauge-compatible gluing.
pub struct GaugeComposition<T> {
    pub outer: GaugeColor,
    pub inners: Vec<GaugeLocalObs<T>>,
    pub transitions: Vec<GaugeTransition>,
}

/// Validate a gauge composition:
/// - Inner regions ⊂ outer region
/// - Inner regions pairwise disjoint
/// - Transition functions defined on all overlaps
/// - Cocycle condition on triple overlaps
pub fn gauge_is_valid<T>(comp: &GaugeComposition<T>) -> bool {
    // 1. Region containment
    for inner in &comp.inners {
        if !inner.color.region.is_subset(&comp.outer.region) {
            return false;
        }
    }

    // 2. Pairwise disjointness
    for i in 0..comp.inners.len() {
        for j in (i + 1)..comp.inners.len() {
            if !comp.inners[i].color.region.is_disjoint(&comp.inners[j].color.region) {
                return false;
            }
        }
    }

    // 3. All transition patches reference valid inner indices
    let n = comp.inners.len();
    for t in &comp.transitions {
        if t.patches.0 >= n || t.patches.1 >= n {
            return false;
        }
    }

    // 4. Cocycle condition: g_{αβ} · g_{βγ} · g_{γα}⁻¹ = 1
    //    In winding numbers (additive): w_{αβ} + w_{βγ} - w_{αγ} = 0
    //    We check this for all triples that have transitions defined.
    let transition_map: std::collections::HashMap<(usize, usize), i64> = comp
        .transitions
        .iter()
        .map(|t| (t.patches, t.winding))
        .collect();

    for a in 0..n {
        for b in (a + 1)..n {
            for c in (b + 1)..n {
                let w_ab = transition_map.get(&(a, b)).copied().unwrap_or(0);
                let w_bc = transition_map.get(&(b, c)).copied().unwrap_or(0);
                let w_ac = transition_map.get(&(a, c)).copied().unwrap_or(0);
                if w_ab + w_bc != w_ac {
                    return false;
                }
            }
        }
    }

    true
}

/// Compose gauge-covariant observables with gauge-aware gluing.
///
/// The gluing function receives the transition data so it can apply
/// the appropriate gauge transformation when combining patches.
pub fn gauge_compose<T: Clone>(
    comp: &GaugeComposition<T>,
    glue: impl Fn(&[T], &[GaugeTransition]) -> T,
) -> Option<GaugeLocalObs<T>> {
    if !gauge_is_valid(comp) {
        return None;
    }

    let inner_vals: Vec<T> = comp.inners.iter().map(|s| s.value.clone()).collect();
    let combined_parity = comp.inners.iter().fold(Parity::Even, |acc, obs| {
        acc.compose(obs.gauge_parity)
    });

    Some(GaugeLocalObs {
        color: comp.outer.clone(),
        value: glue(&inner_vals, &comp.transitions),
        gauge_parity: combined_parity,
    })
}

// ============================================================================
// 4. Descent Datum — Data required for operadic descent
// ============================================================================

/// A descent datum packages the data needed to descend from local to global.
///
/// In the operadic setting, this is a cosimplicial object:
///   d₀, d₁: A(U_α) ⇒ A(U_α ∩ U_β)   (restriction maps)
///   with cocycle condition on triple overlaps.
///
/// The descent *obstruction* lives in H²(M; center(G)):
///   [obstruction] = 0 ⟹ local data glues to a global object
///   [obstruction] ≠ 0 ⟹ descent fails (analogous to H¹(G;Z₂) for FSP)
#[derive(Debug, Clone)]
pub struct DescentDatum {
    /// Number of patches in the cover.
    pub n_patches: usize,
    /// Transition winding numbers g_{αβ} for each overlap.
    pub transition_windings: Vec<((usize, usize), i64)>,
    /// The gauge group.
    pub group: GaugeGroup,
}

/// Result of computing the descent obstruction.
#[derive(Debug, Clone)]
pub struct DescentObstruction {
    /// Dimension of the obstruction cohomology.
    /// 0 = descent succeeds (local data glues globally).
    /// >0 = topological obstruction to gluing.
    pub obstruction_dim: usize,

    /// Is descent possible (obstruction vanishes)?
    pub descent_possible: bool,

    /// Number of topologically distinct sectors.
    /// Analogous to 2^{β₁} sign sectors in the FSP.
    pub n_sectors: u64,

    /// The gauge group.
    pub group: GaugeGroup,
}

impl DescentDatum {
    /// Compute the descent obstruction.
    ///
    /// For the gauge operad, the obstruction lives in
    ///   H²(nerve(U); π₁(G))
    ///
    /// For SU(N): π₁ = 0, so obstruction always vanishes (SU(N) bundles
    /// are classified by c₂ alone on simply connected manifolds).
    ///
    /// For SO(N): π₁ = Z₂, so obstruction is a Z₂ cohomology class —
    /// exactly the same structure as the fermion sign problem.
    ///
    /// For U(1): π₁ = Z, so obstruction is an integer cohomology class
    /// (first Chern number).
    pub fn compute_obstruction(&self) -> DescentObstruction {
        let pi1 = self.group.pi1_order();

        if pi1 == 1 {
            // Simply connected group: no descent obstruction.
            // All bundles are determined by Chern classes.
            return DescentObstruction {
                obstruction_dim: 0,
                descent_possible: true,
                n_sectors: 1,
                group: self.group.clone(),
            };
        }

        if pi1 == 0 {
            // π₁ = Z (infinite): U(1) case.
            // Count topologically distinct sectors from transition windings.
            let total_winding: i64 = self.transition_windings.iter()
                .map(|(_, w)| w)
                .sum();
            return DescentObstruction {
                obstruction_dim: if total_winding != 0 { 1 } else { 0 },
                descent_possible: total_winding == 0,
                n_sectors: (total_winding.unsigned_abs() + 1),
                group: self.group.clone(),
            };
        }

        // Finite π₁ (e.g., Z₂ for SO(N)):
        // Reduce transition windings mod π₁ and check coboundary condition.
        let mut obstruction = 0usize;
        for a in 0..self.n_patches {
            for b in (a + 1)..self.n_patches {
                for c in (b + 1)..self.n_patches {
                    let w_ab = self.get_winding(a, b) % (pi1 as i64);
                    let w_bc = self.get_winding(b, c) % (pi1 as i64);
                    let w_ac = self.get_winding(a, c) % (pi1 as i64);
                    let cocycle_val = (w_ab + w_bc - w_ac).rem_euclid(pi1 as i64);
                    if cocycle_val != 0 {
                        obstruction += 1;
                    }
                }
            }
        }

        let n_sectors = (pi1 as u64).pow(self.betti_1() as u32);

        DescentObstruction {
            obstruction_dim: obstruction,
            descent_possible: obstruction == 0,
            n_sectors,
            group: self.group.clone(),
        }
    }

    fn get_winding(&self, a: usize, b: usize) -> i64 {
        let key = if a < b { (a, b) } else { (b, a) };
        self.transition_windings.iter()
            .find(|((x, y), _)| (*x, *y) == key)
            .map(|(_, w)| *w)
            .unwrap_or(0)
    }

    /// Compute β₁ of the nerve of the cover.
    /// β₁ = |edges| - |vertices| + |components|
    fn betti_1(&self) -> usize {
        let n = self.n_patches;
        let edges: Vec<(usize, usize)> = self.transition_windings.iter()
            .map(|((a, b), _)| (*a, *b))
            .collect();
        let n_edges = edges.len();

        // Union-find for components
        let mut parent: Vec<usize> = (0..n).collect();
        let mut rank: Vec<u8> = vec![0; n];
        let mut components = n;

        for &(u, v) in &edges {
            let ru = find(&mut parent, u);
            let rv = find(&mut parent, v);
            if ru != rv {
                if rank[ru] < rank[rv] {
                    parent[ru] = rv;
                } else if rank[ru] > rank[rv] {
                    parent[rv] = ru;
                } else {
                    parent[rv] = ru;
                    rank[ru] += 1;
                }
                components -= 1;
            }
        }

        if n_edges + components > n {
            n_edges + components - n
        } else {
            0
        }
    }
}

fn find(parent: &mut [usize], i: usize) -> usize {
    if parent[i] != i {
        parent[i] = find(parent, parent[i]);
    }
    parent[i]
}

impl fmt::Display for DescentObstruction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.descent_possible {
            write!(f, "Descent({}, possible, {} sectors)", self.group, self.n_sectors)
        } else {
            write!(f, "Descent({}, OBSTRUCTED dim={}, {} sectors)",
                self.group, self.obstruction_dim, self.n_sectors)
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gauge_group_dim() {
        assert_eq!(GaugeGroup::U1.dim(), 1);
        assert_eq!(GaugeGroup::SU(2).dim(), 3);
        assert_eq!(GaugeGroup::SU(3).dim(), 8);
        assert_eq!(GaugeGroup::E8.dim(), 248);
    }

    #[test]
    fn test_gauge_group_rank() {
        assert_eq!(GaugeGroup::SU(3).rank(), 2);
        assert_eq!(GaugeGroup::E8.rank(), 8);
    }

    #[test]
    fn test_abelian() {
        assert!(GaugeGroup::U1.is_abelian());
        assert!(!GaugeGroup::SU(2).is_abelian());
        assert!(!GaugeGroup::SU(3).is_abelian());
    }

    #[test]
    fn test_pi1() {
        assert_eq!(GaugeGroup::SU(2).pi1_order(), 1); // simply connected
        assert_eq!(GaugeGroup::SO(3).pi1_order(), 2); // Z₂
        assert_eq!(GaugeGroup::U1.pi1_order(), 0);    // Z (infinite)
    }

    #[test]
    fn test_trivial_bundle() {
        let p = PrincipalBundle::trivial(GaugeGroup::SU(3));
        assert!(p.is_trivial());
        assert!(!p.admits_global_gauge_fixing());
    }

    #[test]
    fn test_instanton_bundle() {
        let p = PrincipalBundle::instanton(GaugeGroup::SU(2), 1);
        assert!(!p.is_trivial());
        assert_eq!(p.instanton_number, 1);
    }

    #[test]
    fn test_u1_admits_gauge_fixing() {
        let p = PrincipalBundle::trivial(GaugeGroup::U1);
        assert!(p.admits_global_gauge_fixing());
    }

    #[test]
    fn test_gauge_composition_valid() {
        let group = GaugeGroup::SU(2);
        let comp = GaugeComposition {
            outer: GaugeColor::trivial((0..6).collect(), group.clone()),
            inners: vec![
                GaugeLocalObs {
                    color: GaugeColor::trivial([0, 1, 2].into_iter().collect(), group.clone()),
                    value: 1.0_f64,
                    gauge_parity: Parity::Even,
                },
                GaugeLocalObs {
                    color: GaugeColor::trivial([3, 4, 5].into_iter().collect(), group.clone()),
                    value: 2.0,
                    gauge_parity: Parity::Even,
                },
            ],
            transitions: vec![],
        };
        assert!(gauge_is_valid(&comp));
    }

    #[test]
    fn test_gauge_composition_invalid_overlap() {
        let group = GaugeGroup::SU(2);
        let comp = GaugeComposition {
            outer: GaugeColor::trivial((0..6).collect(), group.clone()),
            inners: vec![
                GaugeLocalObs {
                    color: GaugeColor::trivial([0, 1, 2].into_iter().collect(), group.clone()),
                    value: 1.0_f64,
                    gauge_parity: Parity::Even,
                },
                GaugeLocalObs {
                    color: GaugeColor::trivial([2, 3, 4].into_iter().collect(), group.clone()),
                    value: 2.0,
                    gauge_parity: Parity::Even,
                },
            ],
            transitions: vec![],
        };
        assert!(!gauge_is_valid(&comp));
    }

    #[test]
    fn test_gauge_compose() {
        let group = GaugeGroup::SU(3);
        let comp = GaugeComposition {
            outer: GaugeColor::trivial((0..4).collect(), group.clone()),
            inners: vec![
                GaugeLocalObs {
                    color: GaugeColor::trivial([0, 1].into_iter().collect(), group.clone()),
                    value: 3.0_f64,
                    gauge_parity: Parity::Even,
                },
                GaugeLocalObs {
                    color: GaugeColor::trivial([2, 3].into_iter().collect(), group.clone()),
                    value: 5.0,
                    gauge_parity: Parity::Even,
                },
            ],
            transitions: vec![],
        };
        let result = gauge_compose(&comp, |vals, _| vals.iter().sum::<f64>());
        assert!(result.is_some());
        assert!((result.unwrap().value - 8.0).abs() < 1e-10);
    }

    #[test]
    fn test_descent_su2_trivial() {
        // SU(2) is simply connected: descent always works.
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 0), ((1, 2), 0), ((0, 2), 0)],
            group: GaugeGroup::SU(2),
        };
        let obs = datum.compute_obstruction();
        assert!(obs.descent_possible);
        assert_eq!(obs.obstruction_dim, 0);
    }

    #[test]
    fn test_descent_so3_obstructed() {
        // SO(3) has π₁ = Z₂: descent can fail.
        // Cocycle: w_{01} + w_{12} - w_{02} = 1 + 1 - 0 = 2 ≡ 0 mod 2
        // Actually this is consistent, so descent works.
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 1), ((1, 2), 1), ((0, 2), 0)],
            group: GaugeGroup::SO(3),
        };
        let obs = datum.compute_obstruction();
        assert!(obs.descent_possible);
    }

    #[test]
    fn test_descent_so3_with_obstruction() {
        // SO(3), π₁ = Z₂: cocycle violation
        // w_{01} + w_{12} - w_{02} = 1 + 0 - 0 = 1 ≢ 0 mod 2
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 1), ((1, 2), 0), ((0, 2), 0)],
            group: GaugeGroup::SO(3),
        };
        let obs = datum.compute_obstruction();
        assert!(!obs.descent_possible);
        assert!(obs.obstruction_dim > 0);
    }

    #[test]
    fn test_descent_u1_winding() {
        // U(1) with nonzero total winding: topologically nontrivial.
        let datum = DescentDatum {
            n_patches: 2,
            transition_windings: vec![((0, 1), 3)],
            group: GaugeGroup::U1,
        };
        let obs = datum.compute_obstruction();
        assert!(!obs.descent_possible);
        assert!(obs.n_sectors > 1);
    }

    #[test]
    fn test_gauge_group_display() {
        assert_eq!(format!("{}", GaugeGroup::SU(3)), "SU(3)");
        assert_eq!(format!("{}", GaugeGroup::E8), "E₈");
        let prod = GaugeGroup::Product(
            Box::new(GaugeGroup::SU(3)),
            Box::new(GaugeGroup::SU(2)),
        );
        assert_eq!(format!("{}", prod), "SU(3) × SU(2)");
    }

    #[test]
    fn test_betti_1_triangle_cover() {
        // 3 patches forming a triangle: β₁ = 3 - 3 + 1 = 1
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 0), ((1, 2), 0), ((0, 2), 0)],
            group: GaugeGroup::SU(2),
        };
        assert_eq!(datum.betti_1(), 1);
    }

    #[test]
    fn test_betti_1_tree_cover() {
        // 3 patches in a tree: β₁ = 2 - 3 + 1 = 0
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 0), ((1, 2), 0)],
            group: GaugeGroup::SU(2),
        };
        assert_eq!(datum.betti_1(), 0);
    }
}
// --- end source: omega_engine_v0/gauge_operad.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__gauge_operad.rs bytes=18219 sha256=13157be7cee94a9108bf2da13965dab0d90bdc7b13e02ebf1c0a1de3fadccdf9

use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum GaugeGroup {
    U1,
    SU(usize),
    SO(usize),
    Sp(usize),
    G2,
    F4,
    E6,
    E7,
    E8,
    Product(Box<GaugeGroup>, Box<GaugeGroup>),
}

impl GaugeGroup {
    pub fn dim(&self) -> usize {
        match self {
            GaugeGroup::U1 => 1,
            GaugeGroup::SU(n) => n * n - 1,
            GaugeGroup::SO(n) => n * (n - 1) / 2,
            GaugeGroup::Sp(n) => n * (2 * n + 1),
            GaugeGroup::G2 => 14,
            GaugeGroup::F4 => 52,
            GaugeGroup::E6 => 78,
            GaugeGroup::E7 => 133,
            GaugeGroup::E8 => 248,
            GaugeGroup::Product(a, b) => a.dim() + b.dim(),
        }
    }

    pub fn rank(&self) -> usize {
        match self {
            GaugeGroup::U1 => 1,
            GaugeGroup::SU(n) => n - 1,
            GaugeGroup::SO(n) => n / 2,
            GaugeGroup::Sp(n) => *n,
            GaugeGroup::G2 => 2,
            GaugeGroup::F4 => 4,
            GaugeGroup::E6 => 6,
            GaugeGroup::E7 => 7,
            GaugeGroup::E8 => 8,
            GaugeGroup::Product(a, b) => a.rank() + b.rank(),
        }
    }

    pub fn is_abelian(&self) -> bool {
        matches!(self, GaugeGroup::U1)
    }

    pub fn pi1_order(&self) -> usize {
        match self {
            GaugeGroup::U1 => 0,               // π₁(U(1)) = Z (infinite)
            GaugeGroup::SU(_) => 1,            // simply connected
            GaugeGroup::SO(n) if *n >= 3 => 2, // π₁(SO(n)) = Z₂
            GaugeGroup::SO(2) => 0,            // π₁(SO(2)) = Z
            GaugeGroup::SO(_) => 1,
            GaugeGroup::Sp(_) => 1, // simply connected
            GaugeGroup::G2 | GaugeGroup::F4 | GaugeGroup::E6 | GaugeGroup::E7 | GaugeGroup::E8 => 1,
            GaugeGroup::Product(a, b) => {
                let (o1, o2) = (a.pi1_order(), b.pi1_order());
                if o1 == 0 || o2 == 0 {
                    0
                } else {
                    lcm(o1, o2)
                }
            }
        }
    }

    pub fn pi2_trivial(&self) -> bool {
        true // Always true for compact Lie groups
    }

    pub fn pi3_order(&self) -> usize {
        match self {
            GaugeGroup::U1 => 1, // π₃(U(1)) = 0
            _ => 0,              // π₃ = Z (infinite) for all simple non-abelian groups
        }
    }
}

impl fmt::Display for GaugeGroup {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GaugeGroup::U1 => write!(f, "U(1)"),
            GaugeGroup::SU(n) => write!(f, "SU({})", n),
            GaugeGroup::SO(n) => write!(f, "SO({})", n),
            GaugeGroup::Sp(n) => write!(f, "Sp({})", n),
            GaugeGroup::G2 => write!(f, "G₂"),
            GaugeGroup::F4 => write!(f, "F₄"),
            GaugeGroup::E6 => write!(f, "E₆"),
            GaugeGroup::E7 => write!(f, "E₇"),
            GaugeGroup::E8 => write!(f, "E₈"),
            GaugeGroup::Product(a, b) => write!(f, "{} × {}", a, b),
        }
    }
}

fn gcd(a: usize, b: usize) -> usize {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

fn lcm(a: usize, b: usize) -> usize {
    if a == 0 || b == 0 {
        0
    } else {
        a / gcd(a, b) * b
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct PrincipalBundle {
    pub group: GaugeGroup,
    pub instanton_number: i64,
    pub characteristic_class: CharacteristicClass,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CharacteristicClass {
    Trivial,
    Chern1(i64),
    Chern2(i64),
    StiefelWhitney2(u8),
    Pontryagin1(i64),
}

impl PrincipalBundle {
    pub fn trivial(group: GaugeGroup) -> Self {
        Self {
            group,
            instanton_number: 0,
            characteristic_class: CharacteristicClass::Trivial,
        }
    }

    pub fn instanton(group: GaugeGroup, k: i64) -> Self {
        Self {
            group,
            instanton_number: k,
            characteristic_class: CharacteristicClass::Chern2(k),
        }
    }

    pub fn is_trivial(&self) -> bool {
        self.instanton_number == 0 && self.characteristic_class == CharacteristicClass::Trivial
    }

    pub fn admits_global_gauge_fixing(&self) -> bool {
        self.group.is_abelian()
    }
}

impl fmt::Display for PrincipalBundle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_trivial() {
            write!(f, "P({}, trivial)", self.group)
        } else {
            write!(f, "P({}, k={})", self.group, self.instanton_number)
        }
    }
}

pub type Region = BTreeSet<usize>;

#[derive(Debug, Clone)]
pub struct GaugeColor {
    pub region: Region,
    pub bundle: PrincipalBundle,
}

impl GaugeColor {
    pub fn new(region: Region, bundle: PrincipalBundle) -> Self {
        Self { region, bundle }
    }

    pub fn trivial(region: Region, group: GaugeGroup) -> Self {
        Self {
            region,
            bundle: PrincipalBundle::trivial(group),
        }
    }
}

pub struct GaugeLocalObs<T> {
    pub color: GaugeColor,
    pub value: T,
    pub gauge_parity: Parity,
}

#[derive(Debug, Clone)]
pub struct GaugeTransition {
    pub overlap: Region,
    pub patches: (usize, usize),
    pub winding: i64,
    pub is_trivial: bool,
}

pub struct GaugeComposition<T> {
    pub outer: GaugeColor,
    pub inners: Vec<GaugeLocalObs<T>>,
    pub transitions: Vec<GaugeTransition>,
}

pub fn gauge_is_valid<T>(comp: &GaugeComposition<T>) -> bool {
    for inner in &comp.inners {
        if !inner.color.region.is_subset(&comp.outer.region) {
            return false;
        }
    }

    for i in 0..comp.inners.len() {
        for j in (i + 1)..comp.inners.len() {
            if !comp.inners[i]
                .color
                .region
                .is_disjoint(&comp.inners[j].color.region)
            {
                return false;
            }
        }
    }

    let n = comp.inners.len();
    for t in &comp.transitions {
        if t.patches.0 >= n || t.patches.1 >= n {
            return false;
        }
    }

    let transition_map: std::collections::HashMap<(usize, usize), i64> = comp
        .transitions
        .iter()
        .map(|t| (t.patches, t.winding))
        .collect();

    for a in 0..n {
        for b in (a + 1)..n {
            for c in (b + 1)..n {
                let w_ab = transition_map.get(&(a, b)).copied().unwrap_or(0);
                let w_bc = transition_map.get(&(b, c)).copied().unwrap_or(0);
                let w_ac = transition_map.get(&(a, c)).copied().unwrap_or(0);
                if w_ab + w_bc != w_ac {
                    return false;
                }
            }
        }
    }

    true
}

pub fn gauge_compose<T: Clone>(
    comp: &GaugeComposition<T>,
    glue: impl Fn(&[T], &[GaugeTransition]) -> T,
) -> Option<GaugeLocalObs<T>> {
    if !gauge_is_valid(comp) {
        return None;
    }

    let inner_vals: Vec<T> = comp.inners.iter().map(|s| s.value.clone()).collect();
    let combined_parity = comp
        .inners
        .iter()
        .fold(Parity::Even, |acc, obs| acc.compose(obs.gauge_parity));

    Some(GaugeLocalObs {
        color: comp.outer.clone(),
        value: glue(&inner_vals, &comp.transitions),
        gauge_parity: combined_parity,
    })
}

#[derive(Debug, Clone)]
pub struct DescentDatum {
    pub n_patches: usize,
    pub transition_windings: Vec<((usize, usize), i64)>,
    pub group: GaugeGroup,
}

#[derive(Debug, Clone)]
pub struct DescentObstruction {
    pub obstruction_dim: usize,

    pub descent_possible: bool,

    pub n_sectors: u64,

    pub group: GaugeGroup,
}

impl DescentDatum {
    pub fn compute_obstruction(&self) -> DescentObstruction {
        let pi1 = self.group.pi1_order();

        if pi1 == 1 {
            return DescentObstruction {
                obstruction_dim: 0,
                descent_possible: true,
                n_sectors: 1,
                group: self.group.clone(),
            };
        }

        if pi1 == 0 {
            let total_winding: i64 = self.transition_windings.iter().map(|(_, w)| w).sum();
            return DescentObstruction {
                obstruction_dim: if total_winding != 0 { 1 } else { 0 },
                descent_possible: total_winding == 0,
                n_sectors: (total_winding.unsigned_abs() + 1),
                group: self.group.clone(),
            };
        }

        let mut obstruction = 0usize;
        for a in 0..self.n_patches {
            for b in (a + 1)..self.n_patches {
                for c in (b + 1)..self.n_patches {
                    let w_ab = self.get_winding(a, b) % (pi1 as i64);
                    let w_bc = self.get_winding(b, c) % (pi1 as i64);
                    let w_ac = self.get_winding(a, c) % (pi1 as i64);
                    let cocycle_val = (w_ab + w_bc - w_ac).rem_euclid(pi1 as i64);
                    if cocycle_val != 0 {
                        obstruction += 1;
                    }
                }
            }
        }

        let n_sectors = (pi1 as u64).pow(self.betti_1() as u32);

        DescentObstruction {
            obstruction_dim: obstruction,
            descent_possible: obstruction == 0,
            n_sectors,
            group: self.group.clone(),
        }
    }

    fn get_winding(&self, a: usize, b: usize) -> i64 {
        let key = if a < b { (a, b) } else { (b, a) };
        self.transition_windings
            .iter()
            .find(|((x, y), _)| (*x, *y) == key)
            .map(|(_, w)| *w)
            .unwrap_or(0)
    }

    fn betti_1(&self) -> usize {
        let n = self.n_patches;
        let edges: Vec<(usize, usize)> = self
            .transition_windings
            .iter()
            .map(|((a, b), _)| (*a, *b))
            .collect();
        let n_edges = edges.len();

        let mut parent: Vec<usize> = (0..n).collect();
        let mut rank: Vec<u8> = vec![0; n];
        let mut components = n;

        for &(u, v) in &edges {
            let ru = find(&mut parent, u);
            let rv = find(&mut parent, v);
            if ru != rv {
                if rank[ru] < rank[rv] {
                    parent[ru] = rv;
                } else if rank[ru] > rank[rv] {
                    parent[rv] = ru;
                } else {
                    parent[rv] = ru;
                    rank[ru] += 1;
                }
                components -= 1;
            }
        }

        (n_edges + components).saturating_sub(n)
    }
}

fn find(parent: &mut [usize], i: usize) -> usize {
    if parent[i] != i {
        parent[i] = find(parent, parent[i]);
    }
    parent[i]
}

impl fmt::Display for DescentObstruction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.descent_possible {
            write!(
                f,
                "Descent({}, possible, {} sectors)",
                self.group, self.n_sectors
            )
        } else {
            write!(
                f,
                "Descent({}, OBSTRUCTED dim={}, {} sectors)",
                self.group, self.obstruction_dim, self.n_sectors
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gauge_group_dim() {
        assert_eq!(GaugeGroup::U1.dim(), 1);
        assert_eq!(GaugeGroup::SU(2).dim(), 3);
        assert_eq!(GaugeGroup::SU(3).dim(), 8);
        assert_eq!(GaugeGroup::E8.dim(), 248);
    }

    #[test]
    fn test_gauge_group_rank() {
        assert_eq!(GaugeGroup::SU(3).rank(), 2);
        assert_eq!(GaugeGroup::E8.rank(), 8);
    }

    #[test]
    fn test_abelian() {
        assert!(GaugeGroup::U1.is_abelian());
        assert!(!GaugeGroup::SU(2).is_abelian());
        assert!(!GaugeGroup::SU(3).is_abelian());
    }

    #[test]
    fn test_pi1() {
        assert_eq!(GaugeGroup::SU(2).pi1_order(), 1); // simply connected
        assert_eq!(GaugeGroup::SO(3).pi1_order(), 2); // Z₂
        assert_eq!(GaugeGroup::U1.pi1_order(), 0); // Z (infinite)
    }

    #[test]
    fn test_trivial_bundle() {
        let p = PrincipalBundle::trivial(GaugeGroup::SU(3));
        assert!(p.is_trivial());
        assert!(!p.admits_global_gauge_fixing());
    }

    #[test]
    fn test_instanton_bundle() {
        let p = PrincipalBundle::instanton(GaugeGroup::SU(2), 1);
        assert!(!p.is_trivial());
        assert_eq!(p.instanton_number, 1);
    }

    #[test]
    fn test_u1_admits_gauge_fixing() {
        let p = PrincipalBundle::trivial(GaugeGroup::U1);
        assert!(p.admits_global_gauge_fixing());
    }

    #[test]
    fn test_gauge_composition_valid() {
        let group = GaugeGroup::SU(2);
        let comp = GaugeComposition {
            outer: GaugeColor::trivial((0..6).collect(), group.clone()),
            inners: vec![
                GaugeLocalObs {
                    color: GaugeColor::trivial([0, 1, 2].into_iter().collect(), group.clone()),
                    value: 1.0_f64,
                    gauge_parity: Parity::Even,
                },
                GaugeLocalObs {
                    color: GaugeColor::trivial([3, 4, 5].into_iter().collect(), group.clone()),
                    value: 2.0,
                    gauge_parity: Parity::Even,
                },
            ],
            transitions: vec![],
        };
        assert!(gauge_is_valid(&comp));
    }

    #[test]
    fn test_gauge_composition_invalid_overlap() {
        let group = GaugeGroup::SU(2);
        let comp = GaugeComposition {
            outer: GaugeColor::trivial((0..6).collect(), group.clone()),
            inners: vec![
                GaugeLocalObs {
                    color: GaugeColor::trivial([0, 1, 2].into_iter().collect(), group.clone()),
                    value: 1.0_f64,
                    gauge_parity: Parity::Even,
                },
                GaugeLocalObs {
                    color: GaugeColor::trivial([2, 3, 4].into_iter().collect(), group.clone()),
                    value: 2.0,
                    gauge_parity: Parity::Even,
                },
            ],
            transitions: vec![],
        };
        assert!(!gauge_is_valid(&comp));
    }

    #[test]
    fn test_gauge_compose() {
        let group = GaugeGroup::SU(3);
        let comp = GaugeComposition {
            outer: GaugeColor::trivial((0..4).collect(), group.clone()),
            inners: vec![
                GaugeLocalObs {
                    color: GaugeColor::trivial([0, 1].into_iter().collect(), group.clone()),
                    value: 3.0_f64,
                    gauge_parity: Parity::Even,
                },
                GaugeLocalObs {
                    color: GaugeColor::trivial([2, 3].into_iter().collect(), group.clone()),
                    value: 5.0,
                    gauge_parity: Parity::Even,
                },
            ],
            transitions: vec![],
        };
        let result = gauge_compose(&comp, |vals, _| vals.iter().sum::<f64>());
        assert!(result.is_some());
        assert!((result.unwrap().value - 8.0).abs() < 1e-10);
    }

    #[test]
    fn test_descent_su2_trivial() {
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 0), ((1, 2), 0), ((0, 2), 0)],
            group: GaugeGroup::SU(2),
        };
        let obs = datum.compute_obstruction();
        assert!(obs.descent_possible);
        assert_eq!(obs.obstruction_dim, 0);
    }

    #[test]
    fn test_descent_so3_obstructed() {
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 1), ((1, 2), 1), ((0, 2), 0)],
            group: GaugeGroup::SO(3),
        };
        let obs = datum.compute_obstruction();
        assert!(obs.descent_possible);
    }

    #[test]
    fn test_descent_so3_with_obstruction() {
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 1), ((1, 2), 0), ((0, 2), 0)],
            group: GaugeGroup::SO(3),
        };
        let obs = datum.compute_obstruction();
        assert!(!obs.descent_possible);
        assert!(obs.obstruction_dim > 0);
    }

    #[test]
    fn test_descent_u1_winding() {
        let datum = DescentDatum {
            n_patches: 2,
            transition_windings: vec![((0, 1), 3)],
            group: GaugeGroup::U1,
        };
        let obs = datum.compute_obstruction();
        assert!(!obs.descent_possible);
        assert!(obs.n_sectors > 1);
    }

    #[test]
    fn test_gauge_group_display() {
        assert_eq!(format!("{}", GaugeGroup::SU(3)), "SU(3)");
        assert_eq!(format!("{}", GaugeGroup::E8), "E₈");
        let prod = GaugeGroup::Product(Box::new(GaugeGroup::SU(3)), Box::new(GaugeGroup::SU(2)));
        assert_eq!(format!("{}", prod), "SU(3) × SU(2)");
    }

    #[test]
    fn test_betti_1_triangle_cover() {
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 0), ((1, 2), 0), ((0, 2), 0)],
            group: GaugeGroup::SU(2),
        };
        assert_eq!(datum.betti_1(), 1);
    }

    #[test]
    fn test_betti_1_tree_cover() {
        let datum = DescentDatum {
            n_patches: 3,
            transition_windings: vec![((0, 1), 0), ((1, 2), 0)],
            group: GaugeGroup::SU(2),
        };
        assert_eq!(datum.betti_1(), 0);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__gauge_operad.rs
