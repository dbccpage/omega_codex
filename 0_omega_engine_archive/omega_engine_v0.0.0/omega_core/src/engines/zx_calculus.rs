//! --- yaml
//! title: zx_calculus
//! file_name: zx_calculus.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/zx_calculus.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Dagger Compact Closed Category
//! substrate: Rust
//! ---

//! ZX-Calculus for Fermionic Sign Problem (ANA000000003)
//!
//! Categorical Quantum Mechanics (Abramsky, Coecke) replaces Hilbert space
//! matrices with a strict categorical process theory. The ZX-calculus is a
//! graphical, formally complete language for quantum computation.
//!
//! For the sign problem:
//!   - Each matrix element H_{ij} becomes a ZX-diagram
//!   - Spider fusion rules detect sign cancellations ALGEBRAICALLY
//!   - Phase commutation identifies basis changes that remove signs
//!   - The Hopf rule identifies when two paths cancel exactly
//!
//! This module provides:
//!   1. Spider types (Z-spider, X-spider) with phase tracking
//!   2. ZX-diagram as a graph of spiders + wires
//!   3. Rewriting rules: fusion, phase commute, Hopf, bialgebra
//!   4. Sign cancellation detection via diagram simplification
//!   5. Bridge to `categorical_z::GradedMorphism` and `coend_sign::CoendObstruction`

use std::collections::{BTreeMap, BTreeSet};
use std::f64::consts::PI;

// =============================================================================
// Phase: a Z_2-graded angle (the sign lives here)
// =============================================================================

/// Phase alpha in [0, 2pi), with exact representation for multiples of pi.
/// The fermion sign is exp(i * alpha) where alpha = 0 (positive) or pi (negative).
#[derive(Clone, Debug, PartialEq)]
pub struct Phase {
    /// Numerator k in k*pi/denom.
    pub numer: i64,
    /// Denominator; phase = numer * pi / denom.
    pub denom: u64,
}

impl Phase {
    pub fn zero() -> Self { Phase { numer: 0, denom: 1 } }
    pub fn pi() -> Self { Phase { numer: 1, denom: 1 } }
    pub fn half_pi() -> Self { Phase { numer: 1, denom: 2 } }

    pub fn from_sign(sign: i8) -> Self {
        if sign >= 0 { Phase::zero() } else { Phase::pi() }
    }

    /// Numerical value in radians.
    pub fn radians(&self) -> f64 {
        (self.numer as f64) * PI / (self.denom as f64)
    }

    /// True iff phase is an integer multiple of pi (Z_2 valued).
    pub fn is_clifford(&self) -> bool {
        self.denom <= 2
    }

    /// True iff phase is 0 mod 2pi.
    pub fn is_zero(&self) -> bool {
        self.numer % (2 * self.denom as i64) == 0
    }

    /// True iff phase is pi mod 2pi (the fermion sign).
    pub fn is_pi(&self) -> bool {
        let r = self.numer.rem_euclid(2 * self.denom as i64);
        r == self.denom as i64
    }

    /// Add two phases (mod 2pi in the rational representation).
    pub fn add(&self, other: &Phase) -> Phase {
        let d = lcm(self.denom, other.denom);
        let n = self.numer * (d / self.denom) as i64
              + other.numer * (d / other.denom) as i64;
        Phase { numer: n, denom: d }.reduce()
    }

    fn reduce(mut self) -> Self {
        if self.denom == 0 { self.denom = 1; return self; }
        let g = gcd(self.numer.unsigned_abs(), self.denom);
        self.numer /= g as i64;
        self.denom /= g;
        // Normalize numer into [0, 2*denom)
        let period = 2 * self.denom as i64;
        self.numer = self.numer.rem_euclid(period);
        self
    }

    /// exp(i * phase): the complex number. Returns (re, im).
    pub fn exp_i(&self) -> (f64, f64) {
        let r = self.radians();
        (r.cos(), r.sin())
    }

    /// Z_2 grading: 0 if phase = 0 mod pi, 1 if phase = pi/2 mod pi.
    pub fn z2_grade(&self) -> u8 {
        if self.is_pi() { 1 } else { 0 }
    }
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn lcm(a: u64, b: u64) -> u64 {
    if a == 0 || b == 0 { 1 } else { a / gcd(a, b) * b }
}

// =============================================================================
// Spider: the fundamental generator of the ZX-calculus
// =============================================================================

/// Spider color in ZX-calculus.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpiderColor {
    /// Z-spider (green): diagonal in computational basis.
    /// Represents particle-number-preserving operations.
    Z,
    /// X-spider (red): diagonal in Hadamard basis.
    /// Represents hopping / pairing operations.
    X,
}

/// A spider node in a ZX-diagram.
#[derive(Clone, Debug)]
pub struct Spider {
    pub id: usize,
    pub color: SpiderColor,
    pub phase: Phase,
    /// Arity: number of input + output legs.
    pub arity: usize,
    /// Fermion parity sector (Z_2 grading from the Hamiltonian).
    pub parity: u8,
}

impl Spider {
    pub fn z(id: usize, phase: Phase) -> Self {
        Spider { id, color: SpiderColor::Z, phase, arity: 2, parity: 0 }
    }

    pub fn x(id: usize, phase: Phase) -> Self {
        Spider { id, color: SpiderColor::X, phase, arity: 2, parity: 0 }
    }

    pub fn with_arity(mut self, arity: usize) -> Self { self.arity = arity; self }
    pub fn with_parity(mut self, parity: u8) -> Self { self.parity = parity; self }

    /// True iff this spider can fuse with another of the same color.
    pub fn can_fuse(&self, other: &Spider) -> bool {
        self.color == other.color
    }

    /// Fuse two same-color spiders: phases add, arities combine (minus 2 for the shared wire).
    pub fn fuse(&self, other: &Spider) -> Option<Spider> {
        if !self.can_fuse(other) { return None; }
        Some(Spider {
            id: self.id,
            color: self.color,
            phase: self.phase.add(&other.phase),
            arity: self.arity + other.arity - 2,
            parity: (self.parity + other.parity) % 2,
        })
    }
}

// =============================================================================
// Wire: typed edge between spiders
// =============================================================================

/// A wire connecting two spiders (or to boundary).
#[derive(Clone, Debug)]
pub struct Wire {
    pub source: WireEnd,
    pub target: WireEnd,
    /// Fermionic wire: carries a Z_2 grading (Koszul sign on crossing).
    pub fermionic: bool,
}

/// One end of a wire.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WireEnd {
    Spider(usize),
    Input(usize),
    Output(usize),
}

// =============================================================================
// ZXDiagram: the process theory
// =============================================================================

/// A ZX-diagram: a graph of spiders connected by wires.
/// Represents a linear map (morphism in dagger compact closed category).
#[derive(Clone, Debug)]
pub struct ZXDiagram {
    pub spiders: Vec<Spider>,
    pub wires: Vec<Wire>,
    pub n_inputs: usize,
    pub n_outputs: usize,
}

impl ZXDiagram {
    pub fn new(n_inputs: usize, n_outputs: usize) -> Self {
        ZXDiagram { spiders: Vec::new(), wires: Vec::new(), n_inputs, n_outputs }
    }

    pub fn add_spider(&mut self, spider: Spider) -> usize {
        let id = self.spiders.len();
        self.spiders.push(spider);
        id
    }

    pub fn add_wire(&mut self, source: WireEnd, target: WireEnd, fermionic: bool) {
        self.wires.push(Wire { source, target, fermionic });
    }

    /// Build a ZX-diagram from a fermionic Hamiltonian's off-diagonal elements.
    /// Each matrix element H_{ij} becomes a path: input_j -> Z(parity_j) -> X(sign) -> Z(parity_i) -> output_i.
    pub fn from_hamiltonian_elements(
        n_modes: usize,
        elements: &[(usize, usize, f64)],
    ) -> Self {
        let dim = 1usize << n_modes;
        let mut diag = ZXDiagram::new(dim, dim);
        let mut next_id = 0;

        for &(row, col, val) in elements {
            if row == col || val.abs() < 1e-15 { continue; }

            let sign = if val > 0.0 { Phase::zero() } else { Phase::pi() };
            let src_parity = (col as u64).count_ones() as u8 % 2;
            let tgt_parity = (row as u64).count_ones() as u8 % 2;

            let z_src = Spider::z(next_id, Phase::zero())
                .with_parity(src_parity);
            next_id += 1;

            let x_hop = Spider::x(next_id, sign)
                .with_parity((src_parity + tgt_parity) % 2);
            next_id += 1;

            let z_tgt = Spider::z(next_id, Phase::zero())
                .with_parity(tgt_parity);
            next_id += 1;

            let id_src = diag.add_spider(z_src);
            let id_hop = diag.add_spider(x_hop);
            let id_tgt = diag.add_spider(z_tgt);

            diag.add_wire(WireEnd::Input(col), WireEnd::Spider(id_src), true);
            diag.add_wire(WireEnd::Spider(id_src), WireEnd::Spider(id_hop), true);
            diag.add_wire(WireEnd::Spider(id_hop), WireEnd::Spider(id_tgt), true);
            diag.add_wire(WireEnd::Spider(id_tgt), WireEnd::Output(row), true);
        }

        diag
    }

    /// Count spiders by color.
    pub fn spider_counts(&self) -> (usize, usize) {
        let z = self.spiders.iter().filter(|s| s.color == SpiderColor::Z).count();
        let x = self.spiders.iter().filter(|s| s.color == SpiderColor::X).count();
        (z, x)
    }

    /// Total phase: sum of all spider phases.
    pub fn total_phase(&self) -> Phase {
        self.spiders.iter().fold(Phase::zero(), |acc, s| acc.add(&s.phase))
    }

    /// Count of pi-phase spiders (these carry the sign problem).
    pub fn sign_carrying_count(&self) -> usize {
        self.spiders.iter().filter(|s| s.phase.is_pi()).count()
    }

    /// Count fermionic wires (Koszul crossings).
    pub fn fermionic_wire_count(&self) -> usize {
        self.wires.iter().filter(|w| w.fermionic).count()
    }
}

// =============================================================================
// Rewriting Rules: the computational heart of ZX
// =============================================================================

/// Result of applying rewriting rules to a diagram.
#[derive(Clone, Debug)]
pub struct RewriteResult {
    pub diagram: ZXDiagram,
    pub rules_applied: Vec<String>,
    pub sign_cancellations: usize,
    pub spiders_removed: usize,
}

/// Apply spider fusion: merge adjacent same-color spiders.
/// This is the primary sign cancellation mechanism:
/// Z(0) -- Z(pi) fuses to Z(pi), but Z(pi) -- Z(pi) fuses to Z(0) = CANCELLATION.
pub fn fuse_spiders(diagram: &ZXDiagram) -> RewriteResult {
    let mut result = diagram.clone();
    let mut rules = Vec::new();
    let mut cancellations = 0usize;
    let mut removed = 0usize;

    let adjacency = build_spider_adjacency(&result);
    let mut fused: BTreeSet<usize> = BTreeSet::new();

    for (spider_a, neighbors) in &adjacency {
        if fused.contains(spider_a) { continue; }
        for &spider_b in neighbors {
            if fused.contains(&spider_b) { continue; }
            if *spider_a == spider_b { continue; }

            let sa = &result.spiders[*spider_a];
            let sb = &result.spiders[spider_b];

            if sa.can_fuse(sb) {
                let fused_spider = sa.fuse(sb).unwrap();
                let was_sign_a = sa.phase.is_pi();
                let was_sign_b = sb.phase.is_pi();

                if was_sign_a && was_sign_b && fused_spider.phase.is_zero() {
                    cancellations += 1;
                    rules.push(format!(
                        "CANCEL: {:?}(pi) + {:?}(pi) -> {:?}(0) at spiders {}, {}",
                        sa.color, sb.color, fused_spider.color, spider_a, spider_b
                    ));
                } else {
                    rules.push(format!(
                        "FUSE: {:?} spiders {}, {} -> phase {:?}",
                        sa.color, spider_a, spider_b, fused_spider.phase
                    ));
                }

                result.spiders[*spider_a] = fused_spider;
                fused.insert(spider_b);
                removed += 1;
                break;
            }
        }
    }

    RewriteResult {
        diagram: result,
        rules_applied: rules,
        sign_cancellations: cancellations,
        spiders_removed: removed,
    }
}

/// Build adjacency map: spider_id -> set of spider_ids connected by wires.
fn build_spider_adjacency(diagram: &ZXDiagram) -> BTreeMap<usize, BTreeSet<usize>> {
    let mut adj: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for w in &diagram.wires {
        if let (WireEnd::Spider(a), WireEnd::Spider(b)) = (&w.source, &w.target) {
            adj.entry(*a).or_default().insert(*b);
            adj.entry(*b).or_default().insert(*a);
        }
    }
    adj
}

/// Apply the Hopf rule: parallel paths with opposite phases cancel exactly.
/// This detects interference-based sign cancellation.
pub fn hopf_cancellation(diagram: &ZXDiagram) -> Vec<(usize, usize)> {
    let mut cancelling_pairs = Vec::new();
    let n = diagram.spiders.len();

    for i in 0..n {
        for j in (i + 1)..n {
            let si = &diagram.spiders[i];
            let sj = &diagram.spiders[j];

            if si.color != sj.color { continue; }
            if si.arity != sj.arity { continue; }

            let sum = si.phase.add(&sj.phase);
            if sum.is_zero() {
                cancelling_pairs.push((i, j));
            }
        }
    }

    cancelling_pairs
}

/// Phase commutation: count how many signs could be removed by
/// commuting X(pi) past Z(0) (which is free) vs X(pi) past Z(pi) (which flips).
pub fn count_commutable_signs(diagram: &ZXDiagram) -> usize {
    let adj = build_spider_adjacency(diagram);
    let mut commutable = 0;

    for (&sid, neighbors) in &adj {
        let s = &diagram.spiders[sid];
        if s.color != SpiderColor::X || !s.phase.is_pi() { continue; }

        for &nid in neighbors {
            let n = &diagram.spiders[nid];
            if n.color == SpiderColor::Z && n.phase.is_zero() {
                commutable += 1;
            }
        }
    }

    commutable
}

// =============================================================================
// Sign Problem Diagnostic (bridge to coend_sign + categorical_z)
// =============================================================================

/// Full ZX-diagnostic of a fermionic Hamiltonian's sign structure.
#[derive(Clone, Debug)]
pub struct ZXSignDiagnostic {
    /// Total spiders in the diagram.
    pub total_spiders: usize,
    /// Z-spiders (particle number sectors).
    pub z_spiders: usize,
    /// X-spiders (hopping/pairing operations).
    pub x_spiders: usize,
    /// Spiders carrying a pi-phase (the signs).
    pub sign_carriers: usize,
    /// Sign cancellations found by spider fusion.
    pub fusion_cancellations: usize,
    /// Hopf cancelling pairs (interference cancellation).
    pub hopf_pairs: usize,
    /// Commutable signs (removable by basis change).
    pub commutable_signs: usize,
    /// Irreducible sign count: signs that survive all rewriting.
    pub irreducible_signs: usize,
    /// Sign problem severity: irreducible_signs / total sign_carriers.
    pub severity: f64,
    /// Rewriting rules applied.
    pub rules: Vec<String>,
}

/// Run the full ZX sign diagnostic on a set of Hamiltonian matrix elements.
///
/// elements: (row, col, value) triples for off-diagonal H_{ij}.
pub fn diagnose_sign_problem(
    n_modes: usize,
    elements: &[(usize, usize, f64)],
) -> ZXSignDiagnostic {
    let diagram = ZXDiagram::from_hamiltonian_elements(n_modes, elements);

    let initial_signs = diagram.sign_carrying_count();
    let (z_count, x_count) = diagram.spider_counts();

    let fuse_result = fuse_spiders(&diagram);
    let hopf_pairs = hopf_cancellation(&fuse_result.diagram);
    let commutable = count_commutable_signs(&fuse_result.diagram);

    let remaining_signs = fuse_result.diagram.sign_carrying_count();
    let after_hopf = remaining_signs.saturating_sub(hopf_pairs.len() * 2);
    let irreducible = after_hopf.saturating_sub(commutable);

    let severity = if initial_signs > 0 {
        irreducible as f64 / initial_signs as f64
    } else {
        0.0
    };

    let mut rules = fuse_result.rules_applied;
    for (a, b) in &hopf_pairs {
        rules.push(format!("HOPF: spiders {}, {} cancel (opposite phases)", a, b));
    }

    ZXSignDiagnostic {
        total_spiders: diagram.spiders.len(),
        z_spiders: z_count,
        x_spiders: x_count,
        sign_carriers: initial_signs,
        fusion_cancellations: fuse_result.sign_cancellations,
        hopf_pairs: hopf_pairs.len(),
        commutable_signs: commutable,
        irreducible_signs: irreducible,
        severity,
        rules,
    }
}

// =============================================================================
// Pipeline Bridge: coend_sign -> zx_calculus -> categorical_z -> reactor
// =============================================================================

/// Unified sign problem diagnostic combining all engines.
/// This is the bridge type that flows through the pipeline.
#[derive(Clone, Debug)]
pub struct SignPipelineDiagnostic {
    // -- From coend_sign --
    /// H^1(G; Z_2) dimension: 0 = no topological obstruction.
    pub h1_dimension: usize,
    /// Is the cocycle trivial? (signs can be gauged away)
    pub is_stoquastic: bool,
    /// Stabilizer entropy: distance from Gaussian manifold.
    pub stabilizer_entropy: f64,

    // -- From zx_calculus --
    /// ZX rewriting diagnostic.
    pub zx: ZXSignDiagnostic,

    // -- From categorical_z --
    /// Sign coherence from graded category (composition consistency).
    pub sign_coherence: f64,
    /// Z_free (polynomial part, no sign problem).
    pub z_free: f64,
    /// Interaction ratio Z_exact / Z_free (where the exponential lives).
    pub interaction_ratio: f64,

    // -- Combined verdict --
    /// Classification: stoquastic / sector_stoquastic / ameliorable / irreducible.
    pub classification: SignClassification,
    /// Recommended strategy.
    pub strategy: SignStrategy,
}

/// Sign problem classification using ZX + cohomological data.
#[derive(Clone, Debug, PartialEq)]
pub enum SignClassification {
    /// H^1 = 0 and ZX irreducible = 0: sign-free.
    Stoquastic,
    /// H^1 = 0 but ZX finds residual signs in one sector: sector-stoquastic.
    SectorStoquastic,
    /// H^1 != 0 but ZX severity < threshold: signs partially cancel.
    Ameliorable,
    /// H^1 != 0 and ZX severity high: topologically irreducible.
    Irreducible,
}

/// Recommended strategy based on diagnostic.
#[derive(Clone, Debug, PartialEq)]
pub enum SignStrategy {
    /// Apply Marshall sign rule (bipartite lattice).
    Marshall,
    /// Apply Marshall within a parity sector.
    SectorMarshall,
    /// Use Bogoliubov rotation to minimize residual signs.
    BogoliubovMinimize,
    /// Use Lefschetz thimble for perturbative correction.
    LefschetzCorrection,
    /// No known efficient strategy; report irreducibility.
    ReportIrreducible,
    /// Explore transforms via reactor (active inference).
    ReactorExplore,
}

/// Classify the sign problem using combined ZX + cohomological data.
pub fn classify_sign_problem(
    h1_dimension: usize,
    stabilizer_entropy: f64,
    zx_diag: &ZXSignDiagnostic,
    sign_coherence: f64,
) -> (SignClassification, SignStrategy) {
    // H^1 = 0: signs are a gauge artifact
    if h1_dimension == 0 {
        if zx_diag.irreducible_signs == 0 {
            return (SignClassification::Stoquastic, SignStrategy::Marshall);
        }
        return (SignClassification::SectorStoquastic, SignStrategy::SectorMarshall);
    }

    // H^1 != 0: topological obstruction exists
    if zx_diag.severity < 0.3 && stabilizer_entropy < 0.1 {
        return (SignClassification::Ameliorable, SignStrategy::BogoliubovMinimize);
    }

    if zx_diag.severity < 0.6 {
        return (SignClassification::Ameliorable, SignStrategy::LefschetzCorrection);
    }

    if sign_coherence > 0.8 {
        return (SignClassification::Ameliorable, SignStrategy::ReactorExplore);
    }

    (SignClassification::Irreducible, SignStrategy::ReportIrreducible)
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn phase_arithmetic() {
        let zero = Phase::zero();
        let pi = Phase::pi();
        assert!(zero.is_zero());
        assert!(pi.is_pi());

        let two_pi = pi.add(&pi);
        assert!(two_pi.is_zero(), "pi + pi should be 0 mod 2pi");
        assert!(!two_pi.is_pi());

        let half = Phase::half_pi();
        assert!(!half.is_zero());
        assert!(!half.is_pi());
        assert!(half.is_clifford());
    }

    #[test]
    fn phase_from_sign() {
        let pos = Phase::from_sign(1);
        let neg = Phase::from_sign(-1);
        assert!(pos.is_zero());
        assert!(neg.is_pi());
    }

    #[test]
    fn spider_fusion_same_color() {
        let a = Spider::z(0, Phase::pi());
        let b = Spider::z(1, Phase::pi());
        let fused = a.fuse(&b).unwrap();
        assert!(fused.phase.is_zero(), "Z(pi) + Z(pi) = Z(0): sign cancellation");
        assert_eq!(fused.color, SpiderColor::Z);
    }

    #[test]
    fn spider_fusion_different_color_fails() {
        let a = Spider::z(0, Phase::zero());
        let b = Spider::x(1, Phase::zero());
        assert!(a.fuse(&b).is_none());
    }

    #[test]
    fn spider_fusion_preserves_parity() {
        let a = Spider::z(0, Phase::zero()).with_parity(1);
        let b = Spider::z(1, Phase::pi()).with_parity(1);
        let fused = a.fuse(&b).unwrap();
        assert_eq!(fused.parity, 0, "odd + odd = even parity");
    }

    #[test]
    fn diagram_from_chain_2() {
        // 2-site chain: H_{01} = t, H_{10} = t (both positive -> no sign problem)
        let elements = vec![(0, 1, 1.0), (1, 0, 1.0)];
        let diag = ZXDiagram::from_hamiltonian_elements(2, &elements);
        assert_eq!(diag.sign_carrying_count(), 0, "positive hopping has no pi-phases");
    }

    #[test]
    fn diagram_from_frustrated_triangle() {
        // Triangle with one antiferromagnetic bond: H_{01}=1, H_{12}=1, H_{20}=-1
        let elements = vec![
            (0, 1, 1.0), (1, 0, 1.0),
            (1, 2, 1.0), (2, 1, 1.0),
            (2, 0, -1.0), (0, 2, -1.0),
        ];
        let diag = ZXDiagram::from_hamiltonian_elements(3, &elements);
        assert!(diag.sign_carrying_count() > 0, "frustrated bond creates pi-phases");
    }

    #[test]
    fn sign_diagnostic_chain() {
        // Bipartite chain: all positive hopping -> stoquastic
        let elements = vec![(0, 1, 1.0), (1, 0, 1.0), (1, 2, 1.0), (2, 1, 1.0)];
        let diag = diagnose_sign_problem(3, &elements);
        assert_eq!(diag.sign_carriers, 0);
        assert_eq!(diag.irreducible_signs, 0);
        assert!(diag.severity < 1e-10);
    }

    #[test]
    fn sign_diagnostic_frustrated() {
        let elements = vec![
            (0, 1, 1.0), (1, 0, 1.0),
            (1, 2, 1.0), (2, 1, 1.0),
            (2, 0, -1.0), (0, 2, -1.0),
        ];
        let diag = diagnose_sign_problem(3, &elements);
        assert!(diag.sign_carriers > 0, "frustrated system has sign carriers");
    }

    #[test]
    fn hopf_cancellation_opposite_phases() {
        let mut d = ZXDiagram::new(2, 2);
        let _a = d.add_spider(Spider::z(0, Phase::pi()).with_arity(2));
        let _b = d.add_spider(Spider::z(1, Phase::pi().add(&Phase::pi())).with_arity(2));
        // b has phase 0 (2pi = 0); a has phase pi. pi + 0 != 0, so no hopf cancel.
        let pairs = hopf_cancellation(&d);
        assert!(pairs.is_empty());

        // Now add a true opposite: phase pi and phase -pi (= pi in Z_2, same, so add to 0)
        let mut d2 = ZXDiagram::new(2, 2);
        d2.add_spider(Spider::z(0, Phase::pi()).with_arity(2));
        d2.add_spider(Spider::z(1, Phase::pi()).with_arity(2));
        let pairs2 = hopf_cancellation(&d2);
        assert_eq!(pairs2.len(), 1, "two Z(pi) should hopf-cancel: pi + pi = 0");
    }

    #[test]
    fn classify_stoquastic() {
        let diag = ZXSignDiagnostic {
            total_spiders: 4, z_spiders: 2, x_spiders: 2,
            sign_carriers: 0, fusion_cancellations: 0, hopf_pairs: 0,
            commutable_signs: 0, irreducible_signs: 0, severity: 0.0,
            rules: vec![],
        };
        let (cls, strat) = classify_sign_problem(0, 0.0, &diag, 1.0);
        assert_eq!(cls, SignClassification::Stoquastic);
        assert_eq!(strat, SignStrategy::Marshall);
    }

    #[test]
    fn classify_irreducible() {
        let diag = ZXSignDiagnostic {
            total_spiders: 20, z_spiders: 10, x_spiders: 10,
            sign_carriers: 10, fusion_cancellations: 0, hopf_pairs: 0,
            commutable_signs: 0, irreducible_signs: 8, severity: 0.8,
            rules: vec![],
        };
        let (cls, _) = classify_sign_problem(1, 0.5, &diag, 0.3);
        assert_eq!(cls, SignClassification::Irreducible);
    }

    #[test]
    fn classify_ameliorable() {
        let diag = ZXSignDiagnostic {
            total_spiders: 20, z_spiders: 10, x_spiders: 10,
            sign_carriers: 10, fusion_cancellations: 3, hopf_pairs: 2,
            commutable_signs: 1, irreducible_signs: 2, severity: 0.2,
            rules: vec![],
        };
        let (cls, strat) = classify_sign_problem(1, 0.05, &diag, 0.9);
        assert_eq!(cls, SignClassification::Ameliorable);
        assert_eq!(strat, SignStrategy::BogoliubovMinimize);
    }
}
