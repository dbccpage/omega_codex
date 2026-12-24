//! # L071_4 — Categorical Mineral Database (Problem 14)
//! status: Coal
//! invariance_level: Tier 7
//! logic_system: Category-Theoretic Database (Spivak)
//! substrate: Rust
//!
//! A category-theoretic database schema M where:
//!   Objects = crystal lattices (mineral structures)
//!   Morphisms = isomorphic elemental substitutions
//!     (e.g., Fe replacing Mg in olivine: Forsterite ↔ Fayalite)
//!
//! The substitution morphism S: Mg₂SiO₄ → Fe₂SiO₄ is a structure-preserving
//! functor that swaps node properties while maintaining the orthorhombic
//! Pbnm space group symmetry.
//!
//! The entire solid solution series is a continuous family of limits
//! connected by the substitution functor S.
//!
//! Tower bridges:
//!   down → L060 (category theory: functors, natural transformations)
//!   down → L071 (topos theory: categorical database schemas)
//!   up   → L071_5 (h-principle folding: deformation of geological structures)

use std::collections::{BTreeMap, BTreeSet};

/// An element occupying a site in the crystal lattice.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Element {
    Mg,
    Fe,
    Si,
    O,
    Ca,
    Al,
    Na,
    K,
}

/// A crystallographic space group encoding the lattice symmetry.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SpaceGroup {
    /// Orthorhombic Pbnm (olivine series)
    Pbnm,
    /// Monoclinic C2/c (pyroxene series)
    C2c,
    /// Triclinic P1̄ (plagioclase series)
    P1bar,
}

/// A site in the crystal lattice, identified by its Wyckoff position.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Site(pub u32);

/// A crystal lattice: an object in the mineral category M.
///
/// Formally: a labeled graph where nodes are crystallographic sites
/// and edges are bonding relations, with element assignments.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrystalLattice {
    /// Mineral name.
    pub name: String,
    /// Space group symmetry (preserved under substitution morphisms).
    pub space_group: SpaceGroup,
    /// Element assignment: site → element.
    pub site_occupancy: BTreeMap<Site, Element>,
    /// Bonding topology: set of (site, site) pairs.
    pub bonds: BTreeSet<(Site, Site)>,
}

/// A substitution morphism in the mineral category.
///
/// Maps one crystal lattice to another by substituting elements at
/// specified sites while preserving the space group and bonding topology.
///
/// This is a structure-preserving functor: it maps sites to sites,
/// bonds to bonds, and only changes the element labeling.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubstitutionMorphism {
    /// Source mineral name.
    pub source: String,
    /// Target mineral name.
    pub target: String,
    /// Element replacement map: old_element → new_element.
    pub substitution: BTreeMap<Element, Element>,
}

impl SubstitutionMorphism {
    /// Apply this morphism to a crystal lattice, producing the target.
    pub fn apply(&self, lattice: &CrystalLattice) -> CrystalLattice {
        let site_occupancy = lattice
            .site_occupancy
            .iter()
            .map(|(&site, &elem)| {
                let new_elem = self.substitution.get(&elem).copied().unwrap_or(elem);
                (site, new_elem)
            })
            .collect();

        CrystalLattice {
            name: self.target.clone(),
            space_group: lattice.space_group,
            site_occupancy,
            bonds: lattice.bonds.clone(),
        }
    }

    /// Verify that this morphism preserves the space group (structure-preservation).
    pub fn preserves_space_group(&self, source: &CrystalLattice) -> bool {
        let target = self.apply(source);
        target.space_group == source.space_group
    }

    /// Verify that this morphism preserves the bonding topology.
    pub fn preserves_bonds(&self, source: &CrystalLattice) -> bool {
        let target = self.apply(source);
        target.bonds == source.bonds
    }

    /// Compose two substitution morphisms: g ∘ f.
    pub fn compose(&self, other: &Self) -> Self {
        // Apply f first (other), then g (self).
        let substitution = other
            .substitution
            .iter()
            .map(|(&k, &v)| {
                let final_elem = self.substitution.get(&v).copied().unwrap_or(v);
                (k, final_elem)
            })
            .collect();

        Self {
            source: other.source.clone(),
            target: self.target.clone(),
            substitution,
        }
    }

    /// Identity morphism: no substitution.
    pub fn identity(mineral: &str) -> Self {
        Self {
            source: mineral.to_string(),
            target: mineral.to_string(),
            substitution: BTreeMap::new(),
        }
    }
}

/// The mineral category M: objects are crystal lattices, morphisms are substitutions.
#[derive(Debug, Clone)]
pub struct MineralCategory {
    /// Objects: crystal lattices indexed by name.
    pub minerals: BTreeMap<String, CrystalLattice>,
    /// Morphisms: substitution arrows.
    pub morphisms: Vec<SubstitutionMorphism>,
}

impl MineralCategory {
    /// Verify that all morphisms preserve space group symmetry.
    pub fn verify_structure_preservation(&self) -> bool {
        self.morphisms.iter().all(|m| {
            self.minerals
                .get(&m.source)
                .map(|src| m.preserves_space_group(src) && m.preserves_bonds(src))
                .unwrap_or(false)
        })
    }

    /// Find all minerals connected to a given mineral by substitution morphisms.
    /// This traces the solid solution series.
    pub fn solid_solution_series(&self, start: &str) -> BTreeSet<String> {
        let mut visited = BTreeSet::new();
        let mut frontier = vec![start.to_string()];

        // BFS through the morphism graph
        let mut result = BTreeSet::new();
        for _ in 0..self.minerals.len() {
            let current: Vec<String> = frontier.drain(..).collect();
            for name in &current {
                if !visited.insert(name.clone()) {
                    continue;
                }
                result.insert(name.clone());
                for m in &self.morphisms {
                    if m.source == *name {
                        frontier.push(m.target.clone());
                    } else if m.target == *name {
                        frontier.push(m.source.clone());
                    }
                }
            }
        }

        result
    }
}

/// Construct the Olivine solid solution series (Forsterite ↔ Fayalite).
///
/// This is the canonical example: Mg₂SiO₄ → Fe₂SiO₄ in Pbnm symmetry.
pub fn olivine_series() -> MineralCategory {
    let m1 = Site(1); // M1 octahedral site
    let m2 = Site(2); // M2 octahedral site
    let si = Site(3); // Tetrahedral site
    let o1 = Site(4); // Oxygen 1
    let o2 = Site(5); // Oxygen 2
    let o3 = Site(6); // Oxygen 3

    let bonds: BTreeSet<(Site, Site)> = [
        (m1, o1),
        (m1, o2),
        (m2, o1),
        (m2, o3),
        (si, o1),
        (si, o2),
        (si, o3),
    ]
    .into_iter()
    .collect();

    let forsterite = CrystalLattice {
        name: "Forsterite".into(),
        space_group: SpaceGroup::Pbnm,
        site_occupancy: [
            (m1, Element::Mg),
            (m2, Element::Mg),
            (si, Element::Si),
            (o1, Element::O),
            (o2, Element::O),
            (o3, Element::O),
        ]
        .into_iter()
        .collect(),
        bonds: bonds.clone(),
    };

    let fayalite = CrystalLattice {
        name: "Fayalite".into(),
        space_group: SpaceGroup::Pbnm,
        site_occupancy: [
            (m1, Element::Fe),
            (m2, Element::Fe),
            (si, Element::Si),
            (o1, Element::O),
            (o2, Element::O),
            (o3, Element::O),
        ]
        .into_iter()
        .collect(),
        bonds: bonds.clone(),
    };

    let mg_to_fe = SubstitutionMorphism {
        source: "Forsterite".into(),
        target: "Fayalite".into(),
        substitution: [(Element::Mg, Element::Fe)].into_iter().collect(),
    };

    let fe_to_mg = SubstitutionMorphism {
        source: "Fayalite".into(),
        target: "Forsterite".into(),
        substitution: [(Element::Fe, Element::Mg)].into_iter().collect(),
    };

    MineralCategory {
        minerals: [
            ("Forsterite".into(), forsterite),
            ("Fayalite".into(), fayalite),
        ]
        .into_iter()
        .collect(),
        morphisms: vec![mg_to_fe, fe_to_mg],
    }
}

/// Construct the Plagioclase feldspar series (Albite ↔ Anorthite).
///
/// NaAlSi₃O₈ → CaAl₂Si₂O₈ with coupled substitution Na⁺Si⁴⁺ ↔ Ca²⁺Al³⁺.
pub fn plagioclase_series() -> MineralCategory {
    let t1 = Site(1); // Tetrahedral site 1 (Si/Al)
    let t2 = Site(2); // Tetrahedral site 2 (Si/Al)
    let m_site = Site(3); // Framework cation site (Na/Ca)
    let o1 = Site(4);
    let o2 = Site(5);

    let bonds: BTreeSet<(Site, Site)> = [
        (t1, o1),
        (t1, o2),
        (t2, o1),
        (t2, o2),
        (m_site, o1),
        (m_site, o2),
    ]
    .into_iter()
    .collect();

    let albite = CrystalLattice {
        name: "Albite".into(),
        space_group: SpaceGroup::P1bar,
        site_occupancy: [
            (t1, Element::Si),
            (t2, Element::Si),
            (m_site, Element::Na),
            (o1, Element::O),
            (o2, Element::O),
        ]
        .into_iter()
        .collect(),
        bonds: bonds.clone(),
    };

    let anorthite = CrystalLattice {
        name: "Anorthite".into(),
        space_group: SpaceGroup::P1bar,
        site_occupancy: [
            (t1, Element::Al),
            (t2, Element::Al),
            (m_site, Element::Ca),
            (o1, Element::O),
            (o2, Element::O),
        ]
        .into_iter()
        .collect(),
        bonds: bonds.clone(),
    };

    // Coupled substitution: Na + Si → Ca + Al
    let albite_to_anorthite = SubstitutionMorphism {
        source: "Albite".into(),
        target: "Anorthite".into(),
        substitution: [(Element::Na, Element::Ca), (Element::Si, Element::Al)]
            .into_iter()
            .collect(),
    };

    MineralCategory {
        minerals: [("Albite".into(), albite), ("Anorthite".into(), anorthite)]
            .into_iter()
            .collect(),
        morphisms: vec![albite_to_anorthite],
    }
}

/// Construct the Pyroxene solid solution series (Enstatite ↔ Ferrosilite).
///
/// MgSiO₃ → FeSiO₃ in monoclinic C2/c symmetry (clinopyroxene).
/// Simple Mg ↔ Fe substitution on the M1 octahedral site, preserving
/// the single-chain silicate inosilicate topology.
pub fn pyroxene_series() -> MineralCategory {
    let m1 = Site(1); // M1 octahedral site (Mg/Fe)
    let si = Site(2); // Tetrahedral site (Si)
    let o1 = Site(3); // Bridging oxygen
    let o2 = Site(4); // Non-bridging oxygen
    let o3 = Site(5); // Apical oxygen

    let bonds: BTreeSet<(Site, Site)> = [(m1, o1), (m1, o2), (si, o1), (si, o2), (si, o3)]
        .into_iter()
        .collect();

    let enstatite = CrystalLattice {
        name: "Enstatite".into(),
        space_group: SpaceGroup::C2c,
        site_occupancy: [
            (m1, Element::Mg),
            (si, Element::Si),
            (o1, Element::O),
            (o2, Element::O),
            (o3, Element::O),
        ]
        .into_iter()
        .collect(),
        bonds: bonds.clone(),
    };

    let ferrosilite = CrystalLattice {
        name: "Ferrosilite".into(),
        space_group: SpaceGroup::C2c,
        site_occupancy: [
            (m1, Element::Fe),
            (si, Element::Si),
            (o1, Element::O),
            (o2, Element::O),
            (o3, Element::O),
        ]
        .into_iter()
        .collect(),
        bonds: bonds.clone(),
    };

    let mg_to_fe = SubstitutionMorphism {
        source: "Enstatite".into(),
        target: "Ferrosilite".into(),
        substitution: [(Element::Mg, Element::Fe)].into_iter().collect(),
    };

    let fe_to_mg = SubstitutionMorphism {
        source: "Ferrosilite".into(),
        target: "Enstatite".into(),
        substitution: [(Element::Fe, Element::Mg)].into_iter().collect(),
    };

    MineralCategory {
        minerals: [
            ("Enstatite".into(), enstatite),
            ("Ferrosilite".into(), ferrosilite),
        ]
        .into_iter()
        .collect(),
        morphisms: vec![mg_to_fe, fe_to_mg],
    }
}

// ============================================================================
// Crystal System Classification
// ============================================================================

/// The seven crystal systems, ordered by decreasing symmetry.
///
/// Each SpaceGroup belongs to exactly one crystal system. This is the
/// forgetful functor U: SpaceGroup → CrystalSystem that discards the
/// translational symmetry details and retains only the point-group class.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CrystalSystem {
    Cubic,
    Hexagonal,
    Trigonal,
    Tetragonal,
    Orthorhombic,
    Monoclinic,
    Triclinic,
}

/// Forgetful functor U: SpaceGroup → CrystalSystem.
///
/// ```text
/// U: SpaceGroup → CrystalSystem
/// ```
///
/// This is a structure-erasing morphism: it maps each space group to
/// its parent crystal system, losing the detailed symmetry operations
/// but preserving the essential metric constraints (axis lengths, angles).
pub fn crystal_system(sg: &SpaceGroup) -> CrystalSystem {
    match sg {
        SpaceGroup::Pbnm => CrystalSystem::Orthorhombic,
        SpaceGroup::C2c => CrystalSystem::Monoclinic,
        SpaceGroup::P1bar => CrystalSystem::Triclinic,
    }
}

/// A cross-series functor image: the crystal system "skeleton" of a
/// mineral category, forgetting element assignments and retaining only
/// the system-level symmetry class for each mineral.
///
/// ```text
/// crystal_skeleton: &MineralCategory → BTreeMap<String, CrystalSystem>
/// ```
pub fn crystal_skeleton(cat: &MineralCategory) -> BTreeMap<String, CrystalSystem> {
    cat.minerals
        .iter()
        .map(|(name, lattice)| (name.clone(), crystal_system(&lattice.space_group)))
        .collect()
}

// ============================================================================
// Cross-System Functor
// ============================================================================

/// A cross-system natural transformation between two mineral categories.
///
/// Given two solid-solution series (e.g., olivine and pyroxene) that share
/// the same substitution element pair (Mg ↔ Fe), this detects whether
/// the substitution morphisms commute with the forgetful functor to
/// crystal systems — i.e., whether the "same" chemical substitution
/// respects the symmetry boundary between different crystal systems.
///
/// ```text
/// cross_system_check: (&MineralCategory, &MineralCategory) → CrossSystemVerdict
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CrossSystemVerdict {
    /// Both series share the same crystal system — the substitution
    /// functor factors through a single fiber of U.
    SameSystem(CrystalSystem),
    /// The series span different crystal systems — the substitution
    /// is a cross-fiber morphism in the total category over CrystalSystem.
    CrossFiber {
        system_a: CrystalSystem,
        system_b: CrystalSystem,
    },
}

/// Check whether two mineral categories live in the same crystal-system fiber.
pub fn cross_system_check(cat_a: &MineralCategory, cat_b: &MineralCategory) -> CrossSystemVerdict {
    let systems_a: BTreeSet<CrystalSystem> = cat_a
        .minerals
        .values()
        .map(|l| crystal_system(&l.space_group))
        .collect();
    let systems_b: BTreeSet<CrystalSystem> = cat_b
        .minerals
        .values()
        .map(|l| crystal_system(&l.space_group))
        .collect();

    // Each series should be internally consistent (same system within a series)
    let a_system = systems_a.iter().next().copied();
    let b_system = systems_b.iter().next().copied();

    match (a_system, b_system) {
        (Some(a), Some(b)) => match a == b {
            true => CrossSystemVerdict::SameSystem(a),
            false => CrossSystemVerdict::CrossFiber {
                system_a: a,
                system_b: b,
            },
        },
        _ => CrossSystemVerdict::SameSystem(CrystalSystem::Triclinic), // degenerate
    }
}

/// Merge two mineral categories into a single combined category.
///
/// ```text
/// merge_categories: (MineralCategory, MineralCategory) → MineralCategory
/// ```
///
/// This is the coproduct in the category of mineral categories:
/// objects are the disjoint union, morphisms are the disjoint union.
pub fn merge_categories(a: MineralCategory, b: MineralCategory) -> MineralCategory {
    let minerals: BTreeMap<String, CrystalLattice> =
        a.minerals.into_iter().chain(b.minerals).collect();
    let morphisms: Vec<SubstitutionMorphism> = a.morphisms.into_iter().chain(b.morphisms).collect();
    MineralCategory {
        minerals,
        morphisms,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_olivine_substitution_preserves_symmetry() {
        let cat = olivine_series();
        assert!(
            cat.verify_structure_preservation(),
            "Olivine substitution must preserve Pbnm space group and bonds"
        );
    }

    #[test]
    fn test_olivine_morphism_application() {
        let cat = olivine_series();
        let forsterite = &cat.minerals["Forsterite"];
        let mg_to_fe = &cat.morphisms[0];

        let result = mg_to_fe.apply(forsterite);
        assert_eq!(result.name, "Fayalite");
        assert_eq!(result.space_group, SpaceGroup::Pbnm);

        // M1 and M2 sites should now be Fe
        assert_eq!(result.site_occupancy[&Site(1)], Element::Fe);
        assert_eq!(result.site_occupancy[&Site(2)], Element::Fe);
        // Si and O sites unchanged
        assert_eq!(result.site_occupancy[&Site(3)], Element::Si);
    }

    #[test]
    fn test_morphism_composition_roundtrip() {
        let cat = olivine_series();
        let mg_to_fe = &cat.morphisms[0]; // Forsterite → Fayalite
        let fe_to_mg = &cat.morphisms[1]; // Fayalite → Forsterite

        // Compose: Fe→Mg ∘ Mg→Fe should be identity on Mg (roundtrip)
        let roundtrip = fe_to_mg.compose(mg_to_fe);
        let forsterite = &cat.minerals["Forsterite"];
        let result = roundtrip.apply(forsterite);

        assert_eq!(
            result.site_occupancy, forsterite.site_occupancy,
            "Roundtrip substitution must return to original"
        );
    }

    #[test]
    fn test_solid_solution_connectivity() {
        let cat = olivine_series();
        let series = cat.solid_solution_series("Forsterite");

        assert!(series.contains("Forsterite"));
        assert!(series.contains("Fayalite"));
        assert_eq!(series.len(), 2, "Olivine series has exactly 2 endmembers");
    }

    #[test]
    fn test_plagioclase_coupled_substitution() {
        let cat = plagioclase_series();
        assert!(
            cat.verify_structure_preservation(),
            "Plagioclase coupled substitution must preserve P1̄ and bonds"
        );

        let albite = &cat.minerals["Albite"];
        let morph = &cat.morphisms[0];
        let result = morph.apply(albite);

        // Na → Ca, Si → Al
        assert_eq!(result.site_occupancy[&Site(3)], Element::Ca);
        assert_eq!(result.site_occupancy[&Site(1)], Element::Al);
    }

    #[test]
    fn test_identity_morphism() {
        let cat = olivine_series();
        let forsterite = &cat.minerals["Forsterite"];
        let id = SubstitutionMorphism::identity("Forsterite");
        let result = id.apply(forsterite);

        assert_eq!(
            result.site_occupancy, forsterite.site_occupancy,
            "Identity morphism must not change anything"
        );
    }

    #[test]
    fn test_bonds_preserved_across_substitution() {
        let cat = olivine_series();
        let forsterite = &cat.minerals["Forsterite"];
        let fayalite = &cat.minerals["Fayalite"];

        assert_eq!(
            forsterite.bonds, fayalite.bonds,
            "Substitution preserves bonding topology"
        );
    }

    // ── Pyroxene series tests ──

    #[test]
    fn test_pyroxene_substitution_preserves_symmetry() {
        let cat = pyroxene_series();
        assert!(
            cat.verify_structure_preservation(),
            "Pyroxene substitution must preserve C2/c space group and bonds"
        );
    }

    #[test]
    fn test_pyroxene_morphism_application() {
        let cat = pyroxene_series();
        let enstatite = &cat.minerals["Enstatite"];
        let mg_to_fe = &cat.morphisms[0];
        let result = mg_to_fe.apply(enstatite);

        assert_eq!(result.name, "Ferrosilite");
        assert_eq!(result.space_group, SpaceGroup::C2c);
        assert_eq!(result.site_occupancy[&Site(1)], Element::Fe);
    }

    #[test]
    fn test_pyroxene_roundtrip() {
        let cat = pyroxene_series();
        let mg_to_fe = &cat.morphisms[0];
        let fe_to_mg = &cat.morphisms[1];
        let roundtrip = fe_to_mg.compose(mg_to_fe);
        let enstatite = &cat.minerals["Enstatite"];
        let result = roundtrip.apply(enstatite);

        assert_eq!(
            result.site_occupancy, enstatite.site_occupancy,
            "Pyroxene roundtrip must return to original"
        );
    }

    // ── Crystal system tests ──

    #[test]
    fn test_forgetful_functor_space_group_to_crystal_system() {
        assert_eq!(
            crystal_system(&SpaceGroup::Pbnm),
            CrystalSystem::Orthorhombic
        );
        assert_eq!(crystal_system(&SpaceGroup::C2c), CrystalSystem::Monoclinic);
        assert_eq!(crystal_system(&SpaceGroup::P1bar), CrystalSystem::Triclinic);
    }

    #[test]
    fn test_crystal_skeleton_olivine() {
        let cat = olivine_series();
        let skel = crystal_skeleton(&cat);
        // All olivine members are orthorhombic
        assert!(skel.values().all(|&s| s == CrystalSystem::Orthorhombic));
    }

    #[test]
    fn test_crystal_skeleton_plagioclase() {
        let cat = plagioclase_series();
        let skel = crystal_skeleton(&cat);
        assert!(skel.values().all(|&s| s == CrystalSystem::Triclinic));
    }

    // ── Cross-system functor tests ──

    #[test]
    fn test_cross_system_olivine_pyroxene() {
        let olivine = olivine_series();
        let pyroxene = pyroxene_series();
        let verdict = cross_system_check(&olivine, &pyroxene);

        // Olivine = Orthorhombic, Pyroxene = Monoclinic → cross-fiber
        assert_eq!(
            verdict,
            CrossSystemVerdict::CrossFiber {
                system_a: CrystalSystem::Orthorhombic,
                system_b: CrystalSystem::Monoclinic,
            }
        );
    }

    #[test]
    fn test_same_system_olivine_olivine() {
        let olivine_a = olivine_series();
        let olivine_b = olivine_series();
        let verdict = cross_system_check(&olivine_a, &olivine_b);

        assert_eq!(
            verdict,
            CrossSystemVerdict::SameSystem(CrystalSystem::Orthorhombic)
        );
    }

    #[test]
    fn test_merge_categories_combines_all() {
        let olivine = olivine_series();
        let pyroxene = pyroxene_series();
        let merged = merge_categories(olivine, pyroxene);

        assert_eq!(merged.minerals.len(), 4); // 2 + 2
        assert_eq!(merged.morphisms.len(), 4); // 2 + 2
        assert!(merged.minerals.contains_key("Forsterite"));
        assert!(merged.minerals.contains_key("Enstatite"));
    }

    #[test]
    fn test_merged_category_structure_preservation() {
        let olivine = olivine_series();
        let pyroxene = pyroxene_series();
        let merged = merge_categories(olivine, pyroxene);

        // All morphisms still preserve their respective space groups
        assert!(merged.verify_structure_preservation());
    }
}
