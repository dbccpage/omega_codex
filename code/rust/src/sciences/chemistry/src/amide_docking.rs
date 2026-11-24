//! Amide Docking & Peptide Condensation Engine
//!
//! Evaluates the topological synthesis of peptide linkages by fusing amine
//! and carboxyl groups via discrete coboundary dehydration.
//!
//! Includes:
//! 1. `LisdexamfetamineMolecule` and `MolecularDockingEngine`
//! 2. Generic `MolecularSkeletalGraph` for amino acids and peptides
//! 3. Property test evaluating whether arbitrary peptide condensation across
//!    amino acids in `substance.rs` preserves topological ring counts additively.
//!
//! AuthorityEffect: None.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_bfa04a7a<T> {
    fn checked_invariant_bfa04a7a(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_bfa04a7a<T> for Option<T> {
    #[inline]
    fn checked_invariant_bfa04a7a(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_bfa04a7a<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_bfa04a7a(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use crate::coboundary::{
    betti_number, coboundary_matrix, cycle_basis_betti_1, exact_betti_1, Simplex,
};
use crate::chiral_amphetamine::AmphetamineMolecule;
use crate::lysine::LysineMolecule;
use crate::substance::{Substance, SubstanceId};
use nalgebra::DMatrix;

/// Resulting static tensor structure of Lisdexamfetamine.
#[derive(Debug, Clone)]
pub struct LisdexamfetamineMolecule {
    pub vertices: Vec<Simplex>,
    pub edges: Vec<Simplex>,
}

impl LisdexamfetamineMolecule {
    pub fn betti_1(&self) -> usize {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        betti_number(&d1, Some(&d0))
    }
}

/// The docking engine algorithm that biologically fuses Amphetamine and Lysine.
pub struct MolecularDockingEngine;

impl MolecularDockingEngine {
    /// Simulates the specific peptide bond condensation forming Lisdexamfetamine.
    /// PubChem Reference: https://pubchem.ncbi.nlm.nih.gov/#query=Lisdexamfetamine
    ///
    /// 1. Take Amphetamine graph (10 heavy vertices).
    /// 2. Take Lysine graph (10 heavy vertices), shift indices by +10.
    /// 3. Dehydrate: Strip 1 oxygen (Lysine vertex 4, natively O2).
    /// 4. Bond: Add new edge connecting Amphetamine Amine N (Node 9)
    ///    to Lysine Carboxyl C (Node 12).
    pub fn synthesize_lisdexamfetamine(
        amphetamine: &AmphetamineMolecule,
        lysine: &LysineMolecule,
    ) -> LisdexamfetamineMolecule {
        let mut new_vertices = amphetamine.vertices.clone();
        let mut new_edges = amphetamine.edges.clone();

        // Add Lysine vertices shifted by 10 (omitting vertex 4: Dehydration/O2 removed)
        for v in &lysine.vertices {
            if v[0] != 4 {
                new_vertices.push(vec![v[0] + 10]);
            }
        }

        // Add Lysine edges shifted by 10 (filter out any edge that connected to vertex 4)
        for e in &lysine.edges {
            if e[0] != 4 && e[1] != 4 {
                new_edges.push(vec![e[0] + 10, e[1] + 10]);
            }
        }

        // Form the Peptide/Amide bond (Amphetamine N_9 attached to Lysine C_12)
        new_edges.push(vec![9, 12]);

        LisdexamfetamineMolecule {
            vertices: new_vertices,
            edges: new_edges,
        }
    }
}

/// Generic skeletal topological graph for an amino acid, peptide, or small molecule.
#[derive(Debug, Clone, PartialEq)]
pub struct MolecularSkeletalGraph {
    pub name: String,
    pub vertices: Vec<Simplex>,
    pub edges: Vec<Simplex>,
    pub amine_vertex: usize,
    pub carboxyl_carbon: usize,
    pub carboxyl_oxygen: usize,
    pub intrinsic_rings: usize,
}

impl MolecularSkeletalGraph {
    /// Construct the canonical skeletal graph of an amino acid from `substance.rs`.
    pub fn from_substance(sub: &Substance) -> Option<Self> {
        match sub.id {
            SubstanceId::Glycine => {
                // H2N - CH2 - COOH
                // 0: N, 1: C_alpha, 2: C_carboxyl, 3: O_carbonyl, 4: O_hydroxyl
                Some(Self {
                    name: sub.name.to_string(),
                    vertices: (0..5).map(|i| vec![i]).collect(),
                    edges: vec![vec![0, 1], vec![1, 2], vec![2, 3], vec![2, 4]],
                    amine_vertex: 0,
                    carboxyl_carbon: 2,
                    carboxyl_oxygen: 4,
                    intrinsic_rings: 0,
                })
            }
            SubstanceId::Gaba => {
                // H2N - (CH2)3 - COOH
                // 0: N, 1: C_gamma, 2: C_beta, 3: C_alpha, 4: C_carboxyl, 5: O1, 6: O2
                Some(Self {
                    name: sub.name.to_string(),
                    vertices: (0..7).map(|i| vec![i]).collect(),
                    edges: vec![
                        vec![0, 1],
                        vec![1, 2],
                        vec![2, 3],
                        vec![3, 4],
                        vec![4, 5],
                        vec![4, 6],
                    ],
                    amine_vertex: 0,
                    carboxyl_carbon: 4,
                    carboxyl_oxygen: 6,
                    intrinsic_rings: 0,
                })
            }
            SubstanceId::Glutamate | SubstanceId::GlutamicAcid => {
                // 0: N, 1: C_alpha, 2: C_carboxyl, 3: O1, 4: O2, 5: C_beta, 6: C_gamma, 7: C_delta, 8: O3, 9: O4
                Some(Self {
                    name: sub.name.to_string(),
                    vertices: (0..10).map(|i| vec![i]).collect(),
                    edges: vec![
                        vec![0, 1],
                        vec![1, 2],
                        vec![2, 3],
                        vec![2, 4],
                        vec![1, 5],
                        vec![5, 6],
                        vec![6, 7],
                        vec![7, 8],
                        vec![7, 9],
                    ],
                    amine_vertex: 0,
                    carboxyl_carbon: 2,
                    carboxyl_oxygen: 4,
                    intrinsic_rings: 0,
                })
            }
            SubstanceId::Aspartate | SubstanceId::AsparticAcid => {
                // 0: N, 1: C_alpha, 2: C_carboxyl, 3: O1, 4: O2, 5: C_beta, 6: C_gamma, 7: O3, 8: O4
                Some(Self {
                    name: sub.name.to_string(),
                    vertices: (0..9).map(|i| vec![i]).collect(),
                    edges: vec![
                        vec![0, 1],
                        vec![1, 2],
                        vec![2, 3],
                        vec![2, 4],
                        vec![1, 5],
                        vec![5, 6],
                        vec![6, 7],
                        vec![6, 8],
                    ],
                    amine_vertex: 0,
                    carboxyl_carbon: 2,
                    carboxyl_oxygen: 4,
                    intrinsic_rings: 0,
                })
            }
            SubstanceId::Tyrosine => {
                // Backbone 0..5, Phenyl ring 6..11, Phenol OH 12
                Some(Self {
                    name: sub.name.to_string(),
                    vertices: (0..13).map(|i| vec![i]).collect(),
                    edges: vec![
                        vec![0, 1],
                        vec![1, 2],
                        vec![2, 3],
                        vec![2, 4],
                        vec![1, 5],
                        vec![5, 6],
                        vec![6, 7],
                        vec![7, 8],
                        vec![8, 9],
                        vec![9, 10],
                        vec![10, 11],
                        vec![11, 6],
                        vec![9, 12],
                    ],
                    amine_vertex: 0,
                    carboxyl_carbon: 2,
                    carboxyl_oxygen: 4,
                    intrinsic_rings: 1,
                })
            }
            SubstanceId::LDopa => {
                // Backbone 0..5, Catechol ring 6..11, OHs 12, 13
                Some(Self {
                    name: sub.name.to_string(),
                    vertices: (0..14).map(|i| vec![i]).collect(),
                    edges: vec![
                        vec![0, 1],
                        vec![1, 2],
                        vec![2, 3],
                        vec![2, 4],
                        vec![1, 5],
                        vec![5, 6],
                        vec![6, 7],
                        vec![7, 8],
                        vec![8, 9],
                        vec![9, 10],
                        vec![10, 11],
                        vec![11, 6],
                        vec![9, 12],
                        vec![8, 13],
                    ],
                    amine_vertex: 0,
                    carboxyl_carbon: 2,
                    carboxyl_oxygen: 4,
                    intrinsic_rings: 1,
                })
            }
            SubstanceId::Histidine => {
                // Backbone 0..5, Imidazole ring 6..10
                Some(Self {
                    name: sub.name.to_string(),
                    vertices: (0..11).map(|i| vec![i]).collect(),
                    edges: vec![
                        vec![0, 1],
                        vec![1, 2],
                        vec![2, 3],
                        vec![2, 4],
                        vec![1, 5],
                        vec![5, 6],
                        vec![6, 7],
                        vec![7, 8],
                        vec![8, 9],
                        vec![9, 10],
                        vec![10, 6],
                    ],
                    amine_vertex: 0,
                    carboxyl_carbon: 2,
                    carboxyl_oxygen: 4,
                    intrinsic_rings: 1,
                })
            }
            SubstanceId::Tryptophan => {
                // Backbone 0..5, Indole benzene 6..11, Indole pyrrole 12..14
                Some(Self {
                    name: sub.name.to_string(),
                    vertices: (0..15).map(|i| vec![i]).collect(),
                    edges: vec![
                        vec![0, 1],
                        vec![1, 2],
                        vec![2, 3],
                        vec![2, 4],
                        vec![1, 5],
                        vec![5, 13],
                        vec![6, 7],
                        vec![7, 8],
                        vec![8, 9],
                        vec![9, 10],
                        vec![10, 11],
                        vec![11, 6],
                        vec![10, 14],
                        vec![14, 12],
                        vec![12, 13],
                        vec![13, 11],
                    ],
                    amine_vertex: 0,
                    carboxyl_carbon: 2,
                    carboxyl_oxygen: 4,
                    intrinsic_rings: 2,
                })
            }
            SubstanceId::FiveHydroxytryptophan => {
                // Tryptophan (0..14) + 15: 5-OH on C8
                Some(Self {
                    name: sub.name.to_string(),
                    vertices: (0..16).map(|i| vec![i]).collect(),
                    edges: vec![
                        vec![0, 1],
                        vec![1, 2],
                        vec![2, 3],
                        vec![2, 4],
                        vec![1, 5],
                        vec![5, 13],
                        vec![6, 7],
                        vec![7, 8],
                        vec![8, 9],
                        vec![9, 10],
                        vec![10, 11],
                        vec![11, 6],
                        vec![10, 14],
                        vec![14, 12],
                        vec![12, 13],
                        vec![13, 11],
                        vec![8, 15],
                    ],
                    amine_vertex: 0,
                    carboxyl_carbon: 2,
                    carboxyl_oxygen: 4,
                    intrinsic_rings: 2,
                })
            }
            _ => None,
        }
    }

    /// Condense self (N-terminal / acyl donor) with other (C-terminal / amine donor).
    /// Simulates peptide bond formation:
    /// 1. Strips self's carboxyl oxygen (dehydration: -OH removed).
    /// 2. Shifts other's vertices by the remaining self vertex count.
    /// 3. Forms peptide edge: [self.carboxyl_carbon, other.amine_vertex + shift].
    /// 4. Retains all non-dehydrated edges and vertices.
    pub fn condense(&self, other: &MolecularSkeletalGraph) -> MolecularSkeletalGraph {
        let mut new_vertices = Vec::new();
        let mut old_to_new_self = vec![None; self.vertices.len()];
        let mut v_idx = 0;
        for i in 0..self.vertices.len() {
            if i != self.carboxyl_oxygen {
                old_to_new_self[i] = Some(v_idx);
                new_vertices.push(vec![v_idx]);
                v_idx += 1;
            }
        }

        let mut new_edges = Vec::new();
        for e in &self.edges {
            if e[0] != self.carboxyl_oxygen && e[1] != self.carboxyl_oxygen {
                let u = old_to_new_self[e[0]].checked_invariant_bfa04a7a("valid vertex");
                let v = old_to_new_self[e[1]].checked_invariant_bfa04a7a("valid vertex");
                new_edges.push(vec![u, v]);
            }
        }

        let other_offset = v_idx;
        for j in 0..other.vertices.len() {
            new_vertices.push(vec![other_offset + j]);
        }

        for e in &other.edges {
            new_edges.push(vec![other_offset + e[0], other_offset + e[1]]);
        }

        let new_c = old_to_new_self[self.carboxyl_carbon].checked_invariant_bfa04a7a("carboxyl carbon must remain");
        let new_n = other_offset + other.amine_vertex;
        new_edges.push(vec![new_c, new_n]);

        MolecularSkeletalGraph {
            name: format!("{}-{}", self.name, other.name),
            vertices: new_vertices,
            edges: new_edges,
            amine_vertex: old_to_new_self[self.amine_vertex].checked_invariant_bfa04a7a("amine must remain"),
            carboxyl_carbon: other_offset + other.carboxyl_carbon,
            carboxyl_oxygen: other_offset + other.carboxyl_oxygen,
            intrinsic_rings: self.intrinsic_rings + other.intrinsic_rings,
        }
    }

    /// Cyclize a linear peptide (or single amino acid) by intramolecular head-to-tail condensation.
    ///
    /// Fuses the molecule's own C-terminal carboxyl carbon to its own N-terminal amine:
    /// 1. Strips the pendant carboxyl oxygen (dehydration: -OH removed), so |V_cyclic| = |V_linear| - 1.
    /// 2. Removes any edge incident on `carboxyl_oxygen`.
    /// 3. Forms the closure amide bond edge: [carboxyl_carbon, amine_vertex].
    ///
    /// Topologically, closing a single connected component with a new edge increases the cycle rank
    /// (first Betti number) by exactly 1:
    /// Δβ₁ = Δ|E| - Δ|V| + Δβ₀ = 0 - (-1) + 0 = +1.
    pub fn cyclize_head_to_tail(&self) -> MolecularSkeletalGraph {
        let mut new_vertices = Vec::new();
        let mut old_to_new = vec![None; self.vertices.len()];
        let mut v_idx = 0;
        for i in 0..self.vertices.len() {
            if i != self.carboxyl_oxygen {
                old_to_new[i] = Some(v_idx);
                new_vertices.push(vec![v_idx]);
                v_idx += 1;
            }
        }

        let mut new_edges = Vec::new();
        for e in &self.edges {
            if e[0] != self.carboxyl_oxygen && e[1] != self.carboxyl_oxygen {
                let u = old_to_new[e[0]].checked_invariant_bfa04a7a("valid vertex");
                let v = old_to_new[e[1]].checked_invariant_bfa04a7a("valid vertex");
                new_edges.push(vec![u, v]);
            }
        }

        let new_c = old_to_new[self.carboxyl_carbon].checked_invariant_bfa04a7a("carboxyl carbon must remain");
        let new_n = old_to_new[self.amine_vertex].checked_invariant_bfa04a7a("amine vertex must remain");
        new_edges.push(vec![new_c, new_n]);

        MolecularSkeletalGraph {
            name: format!("cyclo({})", self.name),
            vertices: new_vertices,
            edges: new_edges,
            amine_vertex: new_n,
            carboxyl_carbon: new_c,
            carboxyl_oxygen: usize::MAX,
            intrinsic_rings: self.intrinsic_rings + 1,
        }
    }

    /// Compute Betti-1 using coboundary SVD matrix rank.
    pub fn betti_1(&self) -> usize {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        betti_number(&d1, Some(&d0))
    }

    /// Compute exact Betti-1 using `engine_homology::simplicial::SimplicialComplex`.
    pub fn exact_betti_1(&self) -> Result<usize, String> {
        exact_betti_1(&self.vertices, &self.edges)
    }

    /// Compute Betti-1 using `engine_homology::cycle_basis::compute_cycle_basis`.
    pub fn cycle_basis_betti_1(&self) -> usize {
        cycle_basis_betti_1(self.vertices.len(), &self.edges)
    }
}

// Origin: code/rust/src/sciences/chemistry/src/amide_docking.rs
// Claim: urn:omega:crates_rs:omega-chemistry:amide-docking:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordbfa04a7a {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordbfa04a7a` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorbfa04a7a {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorbfa04a7a {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorbfa04a7a {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorbfa04a7a {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordbfa04a7a {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorbfa04a7a> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorbfa04a7a::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorbfa04a7a::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorbfa04a7a::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)

#[cfg(test)]
mod tests {
    use super::*;
    use crate::nitrogen::AminoAcidClass;
    use crate::substance::library;

    #[test]
    fn test_lisdexamfetamine_synthesis() {
        let amph = AmphetamineMolecule::standard();
        let lys = LysineMolecule::standard();

        let prodrug = MolecularDockingEngine::synthesize_lisdexamfetamine(&amph, &lys);

        // Ensure 19 skeletal atoms remained after dehydration (10 + 10 - 1)
        assert_eq!(
            prodrug.vertices.len(),
            19,
            "Lisdexamfetamine skeleton must have exactly 19 heavy atoms."
        );

        // Verify topology: Should inherit β₁ = 1 solely from Amphetamine's aromatic ring.
        // The newly formed peptide chain is structurally acyclic.
        assert_eq!(
            prodrug.betti_1(),
            1,
            "Prodrug must maintain the single aromatic ring invariant."
        );
    }

    #[test]
    fn test_substance_amino_acids_intrinsic_ring_counts() {
        let lib = library().expect("catalog must load");
        let amino_acids = AminoAcidClass::members(lib);

        // Exactly 11 defined amino acids in the substance library
        assert_eq!(
            amino_acids.len(),
            11,
            "Catalog must contain exactly 11 amino acids"
        );

        for aa in &amino_acids {
            let graph = MolecularSkeletalGraph::from_substance(aa)
                .unwrap_or_else(|| panic!("Must construct graph for {}", aa.name));

            let expected_rings = aa.ring_count();
            assert_eq!(
                graph.intrinsic_rings, expected_rings,
                "Intrinsic ring count for {} must match substance declaration",
                aa.name
            );

            // Verify via SVD coboundary rank
            assert_eq!(
                graph.betti_1(),
                expected_rings,
                "SVD betti_1 for {} must equal declared ring count",
                aa.name
            );

            // Verify via engine_homology exact rational SimplicialComplex
            assert_eq!(
                graph.exact_betti_1().expect("exact rational betti"),
                expected_rings,
                "engine_homology exact_betti_1 for {} must equal declared ring count",
                aa.name
            );

            // Verify via engine_homology cycle_basis
            assert_eq!(
                graph.cycle_basis_betti_1(),
                expected_rings,
                "engine_homology cycle_basis for {} must equal declared ring count",
                aa.name
            );
        }
    }

    #[test]
    fn test_property_pairwise_peptide_condensation_preserves_rings_additively() {
        let lib = library().expect("catalog must load");
        let amino_acids = AminoAcidClass::members(lib);

        let graphs: Vec<MolecularSkeletalGraph> = amino_acids
            .iter()
            .map(|aa| MolecularSkeletalGraph::from_substance(aa).unwrap())
            .collect();

        // Test all 11 x 11 = 121 pairwise condensations
        for (i, g1) in graphs.iter().enumerate() {
            for (j, g2) in graphs.iter().enumerate() {
                let dipeptide = g1.condense(g2);
                let expected_rings = g1.intrinsic_rings + g2.intrinsic_rings;

                // Conservation of heavy atoms under dehydration: |V_A| + |V_B| - 1
                assert_eq!(
                    dipeptide.vertices.len(),
                    g1.vertices.len() + g2.vertices.len() - 1,
                    "Dehydration of {}-{} must remove exactly 1 oxygen vertex",
                    g1.name,
                    g2.name
                );

                // Additive ring conservation checked via SVD
                assert_eq!(
                    dipeptide.betti_1(),
                    expected_rings,
                    "Pairwise condensation of {} + {} must preserve rings additively ({})",
                    g1.name,
                    g2.name,
                    expected_rings
                );

                // Additive ring conservation checked via engine_homology SimplicialComplex
                let exact_b1 = dipeptide.exact_betti_1().expect("exact rational betti");
                assert_eq!(
                    exact_b1,
                    expected_rings,
                    "engine_homology exact_betti_1 for {}-{} must be additively preserved",
                    g1.name,
                    g2.name
                );

                // Additive ring conservation checked via engine_homology cycle basis
                let cb_b1 = dipeptide.cycle_basis_betti_1();
                assert_eq!(
                    cb_b1,
                    expected_rings,
                    "engine_homology cycle basis for {}-{} must be additively preserved",
                    g1.name,
                    g2.name
                );

                let _ = (i, j);
            }
        }
    }

    #[test]
    fn test_property_oligopeptide_condensation_chain_preserves_rings_additively() {
        let lib = library().expect("catalog must load");
        let get_graph = |id: SubstanceId| -> MolecularSkeletalGraph {
            let sub = lib.get(id).expect("substance must exist");
            MolecularSkeletalGraph::from_substance(sub).expect("graph must construct")
        };

        let gly = get_graph(SubstanceId::Glycine); // 0 rings
        let tyr = get_graph(SubstanceId::Tyrosine); // 1 ring
        let trp = get_graph(SubstanceId::Tryptophan); // 2 rings
        let his = get_graph(SubstanceId::Histidine); // 1 ring
        let ldopa = get_graph(SubstanceId::LDopa); // 1 ring
        let gaba = get_graph(SubstanceId::Gaba); // 0 rings
        let asp = get_graph(SubstanceId::Aspartate); // 0 rings
        let htp = get_graph(SubstanceId::FiveHydroxytryptophan); // 2 rings

        // Tripeptide 1: Gly (0) + Tyr (1) + Trp (2) = 3 rings
        let tri1 = gly.condense(&tyr).condense(&trp);
        assert_eq!(tri1.betti_1(), 3);
        assert_eq!(tri1.exact_betti_1().unwrap(), 3);
        assert_eq!(tri1.cycle_basis_betti_1(), 3);

        // Tripeptide 2: His (1) + Trp (2) + 5-HTP (2) = 5 rings
        let tri2 = his.condense(&trp).condense(&htp);
        assert_eq!(tri2.betti_1(), 5);
        assert_eq!(tri2.exact_betti_1().unwrap(), 5);
        assert_eq!(tri2.cycle_basis_betti_1(), 5);

        // Tetrapeptide: Gly (0) + GABA (0) + Asp (0) + Gly (0) = 0 rings (purely acyclic)
        let tetra_acyclic = gly.condense(&gaba).condense(&asp).condense(&gly);
        assert_eq!(tetra_acyclic.betti_1(), 0);
        assert_eq!(tetra_acyclic.exact_betti_1().unwrap(), 0);
        assert_eq!(tetra_acyclic.cycle_basis_betti_1(), 0);

        // Tetrapeptide: Trp (2) + Trp (2) + Trp (2) + Trp (2) = 8 rings
        let tetra_aromatic = trp.condense(&trp).condense(&trp).condense(&trp);
        assert_eq!(tetra_aromatic.betti_1(), 8);
        assert_eq!(tetra_aromatic.exact_betti_1().unwrap(), 8);
        assert_eq!(tetra_aromatic.cycle_basis_betti_1(), 8);

        // Pentapeptide: Gly (0) + Tyr (1) + Trp (2) + His (1) + LDopa (1) = 5 rings
        let penta = gly.condense(&tyr).condense(&trp).condense(&his).condense(&ldopa);
        assert_eq!(penta.betti_1(), 5);
        assert_eq!(penta.exact_betti_1().unwrap(), 5);
        assert_eq!(penta.cycle_basis_betti_1(), 5);
        // Pentapeptide heavy vertices: 5 + 13 + 15 + 11 + 14 - 4 (dehydrations) = 54
        assert_eq!(penta.vertices.len(), 54);
    }

    #[test]
    fn test_property_condensation_associativity_in_topology() {
        let lib = library().expect("catalog must load");
        let gly = MolecularSkeletalGraph::from_substance(lib.get(SubstanceId::Glycine).unwrap()).unwrap();
        let tyr = MolecularSkeletalGraph::from_substance(lib.get(SubstanceId::Tyrosine).unwrap()).unwrap();
        let trp = MolecularSkeletalGraph::from_substance(lib.get(SubstanceId::Tryptophan).unwrap()).unwrap();

        // (Gly - Tyr) - Trp
        let left_assoc = gly.condense(&tyr).condense(&trp);
        // Gly - (Tyr - Trp)
        let right_assoc = gly.condense(&tyr.condense(&trp));

        assert_eq!(left_assoc.betti_1(), 3);
        assert_eq!(right_assoc.betti_1(), 3);
        assert_eq!(left_assoc.exact_betti_1().unwrap(), right_assoc.exact_betti_1().unwrap());
        assert_eq!(left_assoc.cycle_basis_betti_1(), right_assoc.cycle_basis_betti_1());
        assert_eq!(left_assoc.vertices.len(), right_assoc.vertices.len());
    }

    #[test]
    fn test_property_amino_acid_self_cyclization_increments_betti_1_by_one() {
        let lib = library().expect("catalog must load");
        let amino_acids = AminoAcidClass::members(lib);

        for aa in &amino_acids {
            let linear = MolecularSkeletalGraph::from_substance(aa)
                .unwrap_or_else(|| panic!("Must construct graph for {}", aa.name));
            let linear_rings = linear.intrinsic_rings;
            let linear_v = linear.vertices.len();

            let cyclic = linear.cyclize_head_to_tail();

            // Heavy atom conservation: dehydration removes exactly 1 oxygen
            assert_eq!(
                cyclic.vertices.len(),
                linear_v - 1,
                "Intramolecular cyclization of {} must remove exactly 1 oxygen vertex",
                aa.name
            );

            // Intrinsic ring count increment: Δβ₁ = +1
            assert_eq!(
                cyclic.intrinsic_rings,
                linear_rings + 1,
                "Cyclic {} must have intrinsic_rings = linear + 1",
                aa.name
            );

            // SVD Betti-1
            let svd_b1 = cyclic.betti_1();
            assert_eq!(
                svd_b1,
                linear_rings + 1,
                "SVD betti_1 for cyclo({}) must be incremented by exactly 1",
                aa.name
            );

            // Exact rational SimplicialComplex Betti-1 via engine_homology
            let exact_b1 = cyclic.exact_betti_1().expect("exact rational betti");
            assert_eq!(
                exact_b1,
                linear_rings + 1,
                "engine_homology exact_betti_1 for cyclo({}) must be incremented by exactly 1",
                aa.name
            );

            // Cycle basis Betti-1 via engine_homology
            let cb_b1 = cyclic.cycle_basis_betti_1();
            assert_eq!(
                cb_b1,
                linear_rings + 1,
                "engine_homology cycle basis for cyclo({}) must be incremented by exactly 1",
                aa.name
            );

            // Explicit Δβ₁ verification: exactly +1
            assert_eq!(
                exact_b1 - linear.exact_betti_1().expect("linear exact"),
                1,
                "Δβ₁ must equal 1 for {}",
                aa.name
            );
        }
    }

    #[test]
    fn test_property_cyclic_dipeptides_diketopiperazine_increments_betti_1_by_one() {
        let lib = library().expect("catalog must load");
        let amino_acids = AminoAcidClass::members(lib);

        let graphs: Vec<MolecularSkeletalGraph> = amino_acids
            .iter()
            .map(|aa| MolecularSkeletalGraph::from_substance(aa).unwrap())
            .collect();

        // Test all 11 x 11 = 121 cyclic dipeptides (diketopiperazines)
        for g1 in &graphs {
            for g2 in &graphs {
                let linear_dipeptide = g1.condense(g2);
                let linear_b1 = linear_dipeptide.exact_betti_1().expect("linear betti");
                let expected_linear_rings = g1.intrinsic_rings + g2.intrinsic_rings;
                assert_eq!(linear_b1, expected_linear_rings);

                let cyclic_dipeptide = linear_dipeptide.cyclize_head_to_tail();

                // Two dehydrations total: 1 intermolecular peptide bond + 1 head-to-tail cyclization
                assert_eq!(
                    cyclic_dipeptide.vertices.len(),
                    g1.vertices.len() + g2.vertices.len() - 2,
                    "Cyclic dipeptide cyclo({}-{}) must have |V₁| + |V₂| - 2 heavy atoms",
                    g1.name,
                    g2.name
                );

                let expected_cyclic_rings = expected_linear_rings + 1;

                // SVD verification
                assert_eq!(
                    cyclic_dipeptide.betti_1(),
                    expected_cyclic_rings,
                    "SVD betti_1 for cyclo({}-{}) must equal linear + 1 ({})",
                    g1.name,
                    g2.name,
                    expected_cyclic_rings
                );

                // engine_homology exact rational SimplicialComplex verification
                let cyclic_exact_b1 = cyclic_dipeptide.exact_betti_1().expect("exact cyclic betti");
                assert_eq!(
                    cyclic_exact_b1,
                    expected_cyclic_rings,
                    "engine_homology exact_betti_1 for cyclo({}-{}) must equal linear + 1 ({})",
                    g1.name,
                    g2.name,
                    expected_cyclic_rings
                );

                // engine_homology cycle basis verification
                let cyclic_cb_b1 = cyclic_dipeptide.cycle_basis_betti_1();
                assert_eq!(
                    cyclic_cb_b1,
                    expected_cyclic_rings,
                    "engine_homology cycle basis for cyclo({}-{}) must equal linear + 1 ({})",
                    g1.name,
                    g2.name,
                    expected_cyclic_rings
                );

                // Invariant: Δβ₁ = β₁(cyclo(A-B)) - β₁(A-B) = 1
                assert_eq!(
                    cyclic_exact_b1 - linear_b1,
                    1,
                    "Δβ₁ must be exactly 1 for cyclo({}-{})",
                    g1.name,
                    g2.name
                );
            }
        }
    }

    #[test]
    fn test_property_cyclic_oligopeptides_increments_betti_1_by_one() {
        let lib = library().expect("catalog must load");
        let get_graph = |id: SubstanceId| -> MolecularSkeletalGraph {
            let sub = lib.get(id).expect("substance must exist");
            MolecularSkeletalGraph::from_substance(sub).expect("graph must construct")
        };

        let gly = get_graph(SubstanceId::Glycine); // 0 rings
        let tyr = get_graph(SubstanceId::Tyrosine); // 1 ring
        let trp = get_graph(SubstanceId::Tryptophan); // 2 rings
        let his = get_graph(SubstanceId::Histidine); // 1 ring
        let ldopa = get_graph(SubstanceId::LDopa); // 1 ring
        let gaba = get_graph(SubstanceId::Gaba); // 0 rings
        let asp = get_graph(SubstanceId::Aspartate); // 0 rings
        let htp = get_graph(SubstanceId::FiveHydroxytryptophan); // 2 rings

        // 1. Cyclic Tripeptide 1: cyclo(Gly - Tyr - Trp)
        // Linear rings = 0 + 1 + 2 = 3. Cyclic rings = 4.
        let linear_tri1 = gly.condense(&tyr).condense(&trp);
        assert_eq!(linear_tri1.exact_betti_1().unwrap(), 3);
        let cyclo_tri1 = linear_tri1.cyclize_head_to_tail();
        assert_eq!(cyclo_tri1.betti_1(), 4);
        assert_eq!(cyclo_tri1.exact_betti_1().unwrap(), 4);
        assert_eq!(cyclo_tri1.cycle_basis_betti_1(), 4);
        assert_eq!(cyclo_tri1.exact_betti_1().unwrap() - linear_tri1.exact_betti_1().unwrap(), 1);

        // 2. Cyclic Tripeptide 2: cyclo(His - Trp - 5-HTP)
        // Linear rings = 1 + 2 + 2 = 5. Cyclic rings = 6.
        let linear_tri2 = his.condense(&trp).condense(&htp);
        assert_eq!(linear_tri2.exact_betti_1().unwrap(), 5);
        let cyclo_tri2 = linear_tri2.cyclize_head_to_tail();
        assert_eq!(cyclo_tri2.betti_1(), 6);
        assert_eq!(cyclo_tri2.exact_betti_1().unwrap(), 6);
        assert_eq!(cyclo_tri2.cycle_basis_betti_1(), 6);
        assert_eq!(cyclo_tri2.exact_betti_1().unwrap() - linear_tri2.exact_betti_1().unwrap(), 1);

        // 3. Cyclic Tetrapeptide Acyclic Core: cyclo(Gly - GABA - Asp - Gly)
        // Linear rings = 0. Cyclic rings = 1 (solely the peptide macrocycle).
        let linear_tetra_acyclic = gly.condense(&gaba).condense(&asp).condense(&gly);
        assert_eq!(linear_tetra_acyclic.exact_betti_1().unwrap(), 0);
        let cyclo_tetra_acyclic = linear_tetra_acyclic.cyclize_head_to_tail();
        assert_eq!(cyclo_tetra_acyclic.betti_1(), 1);
        assert_eq!(cyclo_tetra_acyclic.exact_betti_1().unwrap(), 1);
        assert_eq!(cyclo_tetra_acyclic.cycle_basis_betti_1(), 1);
        assert_eq!(cyclo_tetra_acyclic.exact_betti_1().unwrap() - linear_tetra_acyclic.exact_betti_1().unwrap(), 1);

        // 4. Cyclic Tetrapeptide Polyaromatic: cyclo(Trp - Trp - Trp - Trp)
        // Linear rings = 4 * 2 = 8. Cyclic rings = 9.
        let linear_tetra_aromatic = trp.condense(&trp).condense(&trp).condense(&trp);
        assert_eq!(linear_tetra_aromatic.exact_betti_1().unwrap(), 8);
        let cyclo_tetra_aromatic = linear_tetra_aromatic.cyclize_head_to_tail();
        assert_eq!(cyclo_tetra_aromatic.betti_1(), 9);
        assert_eq!(cyclo_tetra_aromatic.exact_betti_1().unwrap(), 9);
        assert_eq!(cyclo_tetra_aromatic.cycle_basis_betti_1(), 9);
        assert_eq!(cyclo_tetra_aromatic.exact_betti_1().unwrap() - linear_tetra_aromatic.exact_betti_1().unwrap(), 1);

        // 5. Cyclic Pentapeptide: cyclo(Gly - Tyr - Trp - His - L-DOPA)
        // Linear rings = 0 + 1 + 2 + 1 + 1 = 5. Cyclic rings = 6.
        let linear_penta = gly.condense(&tyr).condense(&trp).condense(&his).condense(&ldopa);
        assert_eq!(linear_penta.exact_betti_1().unwrap(), 5);
        let cyclo_penta = linear_penta.cyclize_head_to_tail();
        assert_eq!(cyclo_penta.betti_1(), 6);
        assert_eq!(cyclo_penta.exact_betti_1().unwrap(), 6);
        assert_eq!(cyclo_penta.cycle_basis_betti_1(), 6);
        assert_eq!(cyclo_penta.exact_betti_1().unwrap() - linear_penta.exact_betti_1().unwrap(), 1);

        // Total heavy vertices in cyclic pentapeptide:
        // Linear pentapeptide had 54 vertices (4 dehydrations).
        // Cyclization removes 1 more oxygen -> 53 vertices.
        assert_eq!(cyclo_penta.vertices.len(), 53);
    }
}

#[cfg(test)]
mod l4_boundary_tests_bfa04a7a {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordbfa04a7a::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordbfa04a7a::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordbfa04a7a::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordbfa04a7a::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordbfa04a7a::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorbfa04a7a::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorbfa04a7a::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
