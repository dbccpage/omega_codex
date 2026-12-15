//! --- yaml
//! title: tower
//! file_name: tower.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/tower.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # The Omniversal Ascent: Composed Tower
//!
//! The full tower: lift from Meta-10 to Meta-20 and descend with the answer.
//!
//! ```text
//! Meta-20: Giordano     — "which ground state?"
//!     ↑↓
//! Meta-19: Harpagon     — "shortest proof of stoquasticity"
//!     ↑↓
//! Meta-18: Inquisitor   — "type-check the sign claim"
//!     ↑↓
//! Meta-17: Demiurge     — "rewrite the sieve to not decohere"
//!     ↑↓
//! Meta-16: Koroviev     — "which angles survive scaling?"
//!     ↑↓
//! Meta-15: Euclid       — "|Maps(BG, BZ₂)| = 2^{β₁}"   ← COUNTING
//!     ↑↓
//! Meta-14: Charon       — "M_gap(ρ) = 0?"
//!     ↑↓
//! Meta-13: Hermes       — "truth in Sh(G) is not Boolean"
//!     ↑↓
//! Meta-12: Ariadne      — "H¹(G; Z₂) = 0?"
//!     ↑↓
//! Meta-11: Azazel       — "which derivations are burned?"
//!     ↑↓
//! Meta-10: Anomalon     — "can we sample Z(H)?"
//! ```

use super::{FspClassification, FspProblem, FspView};
use super::orbit_reduction::{self, LatticeSymmetry, OrbitReduction};
use super::affine::Meta11;
use super::cohomological::Meta12;
use super::topos_boundary::Meta13;
use super::magic_gap_gate::Meta14;
use super::hott::{Meta15, LatticeComplex};
use super::conformal::Meta16;
use super::rewrite_engine::Meta17;
use super::proof_types::{Meta18, TowerProofContext};
use super::kolmogorov::Meta19;
use super::symmetry_break::{Meta20, PhysicalGroundState};

// ============================================================================
// The omniversal ascent
// ============================================================================

/// The full ascent: lift from Meta-10 to Meta-20 and descend with the answer.
///
/// This is the composed pipeline. Each level enriches the problem with
/// additional categorical structure, and the classification emerges at Meta-15
/// as a counting problem. The remaining levels (16-20) provide proof, compression,
/// and physical grounding.
pub fn omniversal_ascent(problem: FspProblem) -> AscentResult {
    let mut views = Vec::with_capacity(10);

    // Level 10 → 11: Burn canonical derivations
    let mut affine = Meta11::lift(problem.clone());
    // Auto-burn standard derivations for the initial problem
    super::affine::burn_frustrated_lattice_derivations(&mut affine);
    views.push(Meta11::fsp_reduction(&affine));

    // Level 11 → 12: Build chain complex, compute H^1
    let chain = Meta12::lift(&affine);
    let b1 = chain.betti_1();
    views.push(Meta12::fsp_reduction(&chain, &problem));

    // Level 12 → 13: Sheafify
    let sheaf = Meta13::lift(&chain, problem.n_sites);
    views.push(Meta13::fsp_reduction(&sheaf));

    // Level 13 → 14: Compute M_gap
    let operator = Meta14::lift(&sheaf);
    views.push(Meta14::fsp_reduction(&operator));

    // Level 14 → 15: Classify via HoTT === THE PEAK ===
    // Build a LatticeComplex with the correct betti_1 from Meta-12.
    let complex = LatticeComplex::new(
        problem.n_sites,
        problem.adjacency.clone(),
        b1,
    );
    let hom = Meta15::lift_from_complex(&complex);
    views.push(Meta15::fsp_reduction(&hom));

    // === THE ANSWER IS NOW KNOWN ===
    let mut classification = Meta15::forget(&hom);

    // === SYMMETRY-ORBIT REDUCTION (between Meta-15 and Meta-16) ===
    // If the lattice has known symmetry and β₁ > 0, reduce sign sectors
    // from 2^{β₁} to |H¹(G; Z₂) / Aut(G)| orbits.
    let orbit_red = if let Some(ref sym) = problem.symmetry {
        if b1 > 0 {
            let (_, cycle_basis) = crate::coend_sign::compute_h1_kernel_basis(
                problem.n_sites, &problem.adjacency,
            );
            let red = orbit_reduction::compute_orbit_reduction(&problem, sym, &cycle_basis);
            // Update classification with reduced sector count
            if let FspClassification::Classified { betti_1, stoquastic_sectors, .. } = &classification {
                classification = FspClassification::Classified {
                    betti_1: *betti_1,
                    sign_sectors: red.orbit_count,
                    stoquastic_sectors: *stoquastic_sectors,
                };
            }
            Some(red)
        } else {
            None
        }
    } else {
        None
    };

    // Level 15 → 16: Conformal structure
    let conformal = Meta16::lift(&hom);
    views.push(Meta16::fsp_reduction(&conformal, &classification));

    // Level 16 → 17: Autopoietic endofunctor (applies standard rewrites)
    let endo = Meta17::lift(&conformal, classification.clone());
    views.push(Meta17::fsp_reduction(&endo));

    // Level 17 → 18: Construct proof with full tower context.
    // Thread Meta-12 betti_1, estimated elimination steps, and Meta-17 rewrite count.
    let proof_ctx = TowerProofContext {
        betti_1: b1,
        // Elimination steps: for a graph, GF(2) elimination is O(V+E).
        // Use edge count as proxy for the number of row operations.
        elimination_steps: problem.adjacency.len(),
        rewrite_count: endo.rewrite_count(),
    };
    let proven = match Meta18::lift_with_context(&endo, &proof_ctx) {
        Ok(p) => p,
        Err(e) => {
            // If proof construction fails, return with error
            return AscentResult {
                classification,
                ground_state: None,
                views,
                proof_error: Some(format!("{}", e)),
                orbit_reduction: orbit_red,
            };
        }
    };
    views.push(Meta18::fsp_reduction(&proven));

    // Level 18 → 19: Compress to minimal description
    let minimal = Meta19::compress(&proven);
    views.push(Meta19::fsp_reduction(&minimal));

    // Level 19 → 20: Protect ground state
    let ground_state = Meta20::protect_ground_state(&minimal);
    views.push(Meta20::fsp_reduction(&ground_state));

    AscentResult {
        classification: ground_state.classification.clone(),
        ground_state: Some(ground_state),
        views,
        proof_error: None,
        orbit_reduction: orbit_red,
    }
}

/// Result of the omniversal ascent.
#[derive(Clone, Debug)]
pub struct AscentResult {
    /// The final FSP classification.
    pub classification: FspClassification,
    /// The physical ground state (if the ascent completed).
    pub ground_state: Option<PhysicalGroundState>,
    /// FSP views at each level of the tower.
    pub views: Vec<FspView>,
    /// Proof error (if Meta-18 type-checking failed).
    pub proof_error: Option<String>,
    /// Symmetry-orbit reduction result (if lattice has known symmetry and β₁ > 0).
    pub orbit_reduction: Option<OrbitReduction>,
}

impl AscentResult {
    /// Is the system sign-free?
    pub fn is_sign_free(&self) -> bool {
        matches!(self.classification, FspClassification::SignFree)
    }

    /// Is the proof verified?
    pub fn is_proven(&self) -> bool {
        self.proof_error.is_none()
    }

    /// Get the view at a specific level.
    pub fn view_at(&self, level: u8) -> Option<&FspView> {
        self.views.iter().find(|v| v.level == level)
    }

    /// Print a summary of the ascent.
    pub fn summary(&self) -> String {
        let mut s = String::new();
        s.push_str("=== Omniversal Ascent ===\n");
        for view in &self.views {
            s.push_str(&format!(
                "  Meta-{} ({}): {}\n",
                view.level, view.character, view.description
            ));
        }
        s.push_str(&format!("\nFinal: {}\n", self.classification));
        if let Some(ref err) = self.proof_error {
            s.push_str(&format!("PROOF ERROR: {}\n", err));
        }
        s
    }
}

// ============================================================================
// Convenience: lattice constructors for testing
// ============================================================================

/// Build a chain lattice (path graph) of n sites.
pub fn chain_lattice(n: usize) -> FspProblem {
    let edges: Vec<(usize, usize)> = (0..n.saturating_sub(1)).map(|i| (i, i + 1)).collect();
    FspProblem {
        n_sites: n,
        adjacency: edges,
        edge_signs: None,
        lattice_name: format!("chain_{}", n),
        symmetry: Some(LatticeSymmetry::ChainReflection { n }),
    }
}

/// Build a ring lattice (cycle graph) of n sites.
pub fn ring_lattice(n: usize) -> FspProblem {
    let mut edges: Vec<(usize, usize)> = (0..n.saturating_sub(1)).map(|i| (i, i + 1)).collect();
    if n > 1 {
        edges.push((n - 1, 0));
    }
    FspProblem {
        n_sites: n,
        adjacency: edges,
        edge_signs: None,
        lattice_name: format!("ring_{}", n),
        symmetry: Some(LatticeSymmetry::Dihedral { n }),
    }
}

/// Build a square lattice of Lx * Ly sites with periodic boundary conditions.
pub fn square_lattice(lx: usize, ly: usize) -> FspProblem {
    let n = lx * ly;
    let mut edges = Vec::new();
    for y in 0..ly {
        for x in 0..lx {
            let i = y * lx + x;
            // Horizontal
            let j = y * lx + (x + 1) % lx;
            if i < j || (x + 1 == lx) {
                edges.push((i, j));
            }
            // Vertical
            let k = ((y + 1) % ly) * lx + x;
            if i < k || (y + 1 == ly) {
                edges.push((i, k));
            }
        }
    }
    FspProblem {
        n_sites: n,
        adjacency: edges,
        edge_signs: None,
        lattice_name: format!("square_{}x{}", lx, ly),
        symmetry: Some(LatticeSymmetry::SquareLattice { lx, ly }),
    }
}

/// Build a kagome lattice (corner-sharing triangles) of n unit cells.
/// Each unit cell has 3 sites (forming a triangle in the kagome pattern).
pub fn kagome_lattice(n_cells: usize) -> FspProblem {
    let n_sites = 3 * n_cells;
    let mut edges = Vec::new();

    for c in 0..n_cells {
        let base = 3 * c;
        // Intra-cell: triangle (0-1, 1-2, 2-0)
        edges.push((base, base + 1));
        edges.push((base + 1, base + 2));
        edges.push((base + 2, base));

        // Inter-cell: connect to next cell if it exists
        if c + 1 < n_cells {
            let next_base = 3 * (c + 1);
            edges.push((base + 1, next_base));
            edges.push((base + 2, next_base));
        }
    }

    FspProblem {
        n_sites,
        adjacency: edges,
        edge_signs: None,
        lattice_name: format!("kagome_{}", n_cells),
        symmetry: Some(LatticeSymmetry::KagomeLattice { n_cells }),
    }
}

/// Build a honeycomb lattice of Lx × Ly unit cells (2 sites per cell).
/// The honeycomb is bipartite — it should be sign-free.
pub fn honeycomb_lattice(lx: usize, ly: usize) -> FspProblem {
    let n_sites = 2 * lx * ly;
    let mut edges = Vec::new();

    let idx = |x: usize, y: usize, sub: usize| -> usize {
        2 * (y * lx + x) + sub
    };

    for y in 0..ly {
        for x in 0..lx {
            let a = idx(x, y, 0);
            // x-bond: A(x,y) - B(x,y)
            let b_x = idx(x, y, 1);
            edges.push((a.min(b_x), a.max(b_x)));

            // y-bond: A(x,y) - B(x, (y-1) mod ly)
            let b_y = idx(x, (y + ly - 1) % ly, 1);
            edges.push((a.min(b_y), a.max(b_y)));

            // z-bond: A(x,y) - B((x-1) mod lx, y)
            let b_z = idx((x + lx - 1) % lx, y, 1);
            edges.push((a.min(b_z), a.max(b_z)));
        }
    }

    // Deduplicate
    edges.sort();
    edges.dedup();

    FspProblem {
        n_sites,
        adjacency: edges,
        edge_signs: None,
        lattice_name: format!("honeycomb_{}x{}", lx, ly),
        symmetry: Some(LatticeSymmetry::HoneycombLattice { lx, ly }),
    }
}

/// Build a quantum dot array as a 2D square grid with periodic BC.
/// Lx × Ly sites.  Topologically identical to square_lattice but named
/// for the semiconductor context.
pub fn quantum_dot_lattice(lx: usize, ly: usize) -> FspProblem {
    let mut p = square_lattice(lx, ly);
    p.lattice_name = format!("qdot_{}x{}", lx, ly);
    p
}

/// Build an SYK complete graph on n sites (all-to-all connectivity).
/// K_n has β₁ = (n-1)(n-2)/2, giving massive sign structure.
pub fn syk_lattice(n: usize) -> FspProblem {
    let mut edges = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            edges.push((i, j));
        }
    }
    FspProblem {
        n_sites: n,
        adjacency: edges,
        edge_signs: None,
        lattice_name: format!("syk_{}", n),
        symmetry: Some(LatticeSymmetry::SymmetricGroup { n }),
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_chain_sign_free() {
        let result = omniversal_ascent(chain_lattice(6));
        assert!(result.is_sign_free());
        assert!(result.is_proven());
        assert_eq!(result.views.len(), 10);
    }

    #[test]
    fn test_ring_irreducible() {
        let result = omniversal_ascent(ring_lattice(6));
        assert!(!result.is_sign_free());
        assert!(result.is_proven());
        if let FspClassification::Classified { betti_1, sign_sectors, .. } = &result.classification {
            assert_eq!(*betti_1, 1);
            assert_eq!(*sign_sectors, 2);
        } else {
            panic!("Expected Classified, got {:?}", result.classification);
        }
    }

    #[test]
    fn test_square_lattice_periodic() {
        let result = omniversal_ascent(square_lattice(3, 3));
        // 3x3 periodic square lattice has beta_1 > 0
        assert!(!result.is_sign_free());
        assert!(result.is_proven());
    }

    #[test]
    fn test_kagome_frustrated() {
        let result = omniversal_ascent(kagome_lattice(2));
        // Kagome with inter-cell connections has beta_1 > 0
        assert!(!result.is_sign_free());
        assert!(result.is_proven());
    }

    #[test]
    fn test_single_site() {
        let problem = FspProblem {
            n_sites: 1,
            adjacency: vec![],
            edge_signs: None,
            lattice_name: "single".into(),
            symmetry: None,
        };
        let result = omniversal_ascent(problem);
        assert!(result.is_sign_free());
    }

    #[test]
    fn test_two_site_chain() {
        let result = omniversal_ascent(chain_lattice(2));
        assert!(result.is_sign_free());
    }

    #[test]
    fn test_round_trip_consistency() {
        // The answer from the composed tower must match direct computation
        let problem = ring_lattice(8);
        let tower_result = omniversal_ascent(problem.clone());

        // Direct: compute betti_1 from graph
        let direct_b1 = super::super::cohomological::betti_1_from_graph(
            problem.n_sites,
            &problem.adjacency,
        );

        match &tower_result.classification {
            FspClassification::SignFree => assert_eq!(direct_b1, 0),
            FspClassification::Classified { betti_1, .. } => assert_eq!(*betti_1, direct_b1),
            FspClassification::SectorStoquastic { betti_1, .. } => assert_eq!(*betti_1, direct_b1),
        }
    }

    #[test]
    fn test_views_have_correct_levels() {
        let result = omniversal_ascent(chain_lattice(4));
        let levels: Vec<u8> = result.views.iter().map(|v| v.level).collect();
        assert_eq!(levels, vec![11, 12, 13, 14, 15, 16, 17, 18, 19, 20]);
    }

    #[test]
    fn test_views_have_characters() {
        let result = omniversal_ascent(chain_lattice(4));
        let characters: Vec<&str> = result.views.iter().map(|v| v.character).collect();
        assert_eq!(characters, vec![
            "Azazel", "Ariadne", "Hermes", "Charon", "Euclid's Ghost",
            "Koroviev", "Demiurge", "Grand Inquisitor", "Harpagon", "Giordano",
        ]);
    }

    #[test]
    fn test_summary_output() {
        let result = omniversal_ascent(ring_lattice(4));
        let summary = result.summary();
        assert!(summary.contains("Omniversal Ascent"));
        assert!(summary.contains("Meta-15"));
        assert!(summary.contains("Euclid's Ghost"));
    }

    #[test]
    fn test_view_at() {
        let result = omniversal_ascent(chain_lattice(4));
        let view_15 = result.view_at(15).unwrap();
        assert_eq!(view_15.character, "Euclid's Ghost");
        assert!(result.view_at(99).is_none());
    }

    // ================================================================
    // Advanced lattice constructor tests
    // ================================================================

    #[test]
    fn test_honeycomb_with_pbc() {
        // Honeycomb with PBC has β₁ > 0 due to wrap-around cycles,
        // even though the underlying lattice is bipartite.
        // Bipartiteness enables Marshall sign transform (SectorStoquastic)
        // but the graph topology still has independent cycles.
        let result = omniversal_ascent(honeycomb_lattice(2, 2));
        assert!(!result.is_sign_free(),
            "Honeycomb with PBC has β₁ > 0 from wrap-around cycles");
        assert!(result.is_proven());
    }

    #[test]
    fn test_honeycomb_site_count() {
        let p = honeycomb_lattice(3, 2);
        assert_eq!(p.n_sites, 12); // 3×2 cells × 2 sites/cell
    }

    #[test]
    fn test_quantum_dot_lattice() {
        // Quantum dot 2×2 is topologically square_lattice(2,2)
        let qdot = quantum_dot_lattice(2, 2);
        let sq = square_lattice(2, 2);
        assert_eq!(qdot.n_sites, sq.n_sites);
        assert_eq!(qdot.adjacency.len(), sq.adjacency.len());
        assert!(qdot.lattice_name.starts_with("qdot_"));
    }

    #[test]
    fn test_syk_lattice_complete_graph() {
        let p = syk_lattice(5);
        assert_eq!(p.n_sites, 5);
        // K_5 has C(5,2) = 10 edges
        assert_eq!(p.adjacency.len(), 10);
    }

    #[test]
    fn test_syk_lattice_irreducible() {
        // K_n with n≥3 has β₁ = (n-1)(n-2)/2 > 0
        let result = omniversal_ascent(syk_lattice(4));
        assert!(!result.is_sign_free(),
            "Complete graph K_4 must have irreducible sign problem");
        assert!(result.is_proven());
        if let FspClassification::Classified { betti_1, .. } = &result.classification {
            // β₁(K_4) = E - V + 1 = 6 - 4 + 1 = 3
            assert_eq!(*betti_1, 3);
        } else {
            panic!("Expected Classified for K_4");
        }
    }

    #[test]
    fn test_syk_lattice_massive_sign_structure() {
        // K_6: β₁ = 15 - 6 + 1 = 10
        let result = omniversal_ascent(syk_lattice(6));
        assert!(!result.is_sign_free());
        if let FspClassification::Classified { betti_1, sign_sectors, .. } = &result.classification {
            assert_eq!(*betti_1, 10);
            // After orbit reduction by S_6 (|S_6|=720), 1024 sectors compress
            // to ~16 orbits. sign_sectors reflects the reduced orbit count.
            assert!(*sign_sectors < 1024,
                "Orbit reduction must compress: got {} sectors", sign_sectors);
            assert!(*sign_sectors >= 1);
        }
    }
}
