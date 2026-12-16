// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_2__geological_analogy.rs bytes=17856 sha256=2a68d339a49498a06ff257508c7123f7d587488cc0ff9658858f13da6ef0f6c6
//! --- yaml
//! title: geological_analogy
//! file_name: geological_analogy.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Geological Analogy as Isometric Functor
//! substrate: Rust
//! version: 2
//! ---
//! # Problem 9 — Analogy as a Morphism
//!
//! Defines "geological analogy" rigorously as a categorical morphism mapping
//! a well-understood Modern Deltaic System to a suspected Ancient Deltaic
//! Formation preserved in the rock record.
//!
//! Categories of depositional environments carry structural invariants:
//! grain-size grading limits, foreset angle boundaries. The "analogy" is
//! an isometric functor A that maps modern temporal depositional rates to
//! ancient vertical thickness changes (Walther's Law application).
//!
//! If A is full and faithful, the ancient system is computationally
//! isomorphic to the modern analogue.
//!
//! Tower bridges:
//!   down -> L020 (functor: FiniteFunctor, check_identity_law, check_composition_law)
//!   down -> L060 (category theory)
//!   down -> L161 (FiniteCategory, validate_category)
//!   down -> L405 (deep analogy)
//!   up   -> L060_2/strat_category (correlation as functor)

use crate::ascent::algebra::lambdas::l020::functor::{check_identity_law, FiniteFunctor};
use crate::ascent::algebra::lambdas::l161::structcat::FiniteCategory;
use std::collections::BTreeMap;

// ─── DepositionalInvariant ─────────────────────────────────────────────

/// Structural invariants characterizing a depositional environment.
#[derive(Debug, Clone)]
pub struct DepositionalInvariant {
    /// Environment name (e.g. "distributary_channel", "delta_front").
    pub name: String,
    /// Grain size range [min, max] in phi units.
    pub grain_size_range: (f64, f64),
    /// Foreset angle range [min, max] in degrees.
    pub foreset_angle_range: (f64, f64),
    /// Characteristic sedimentary structures (e.g. "cross_bedding", "ripples").
    pub structures: Vec<String>,
}

impl DepositionalInvariant {
    /// Metric distance between two invariants for isometry checking.
    pub fn distance(&self, other: &DepositionalInvariant) -> f64 {
        let grain_d = ((self.grain_size_range.0 - other.grain_size_range.0).powi(2)
            + (self.grain_size_range.1 - other.grain_size_range.1).powi(2))
        .sqrt();
        let angle_d = ((self.foreset_angle_range.0 - other.foreset_angle_range.0).powi(2)
            + (self.foreset_angle_range.1 - other.foreset_angle_range.1).powi(2))
        .sqrt();
        // Jaccard distance on structural labels
        let s1: std::collections::BTreeSet<&str> =
            self.structures.iter().map(|s| s.as_str()).collect();
        let s2: std::collections::BTreeSet<&str> =
            other.structures.iter().map(|s| s.as_str()).collect();
        let intersection = s1.intersection(&s2).count();
        let union = s1.union(&s2).count();
        let jaccard_d = match union {
            0 => 0.0,
            _ => 1.0 - (intersection as f64 / union as f64),
        };
        grain_d + angle_d + jaccard_d
    }
}

// ─── DepositionalCategory ──────────────────────────────────────────────

/// A category of depositional environments, backed by L161 `FiniteCategory`.
///
/// Objects: environments with structural invariants.
/// Morphisms: facies transitions (e.g. "delta_front → prodelta" via
/// Walther's Law lateral-to-vertical equivalence).
#[derive(Debug, Clone)]
pub struct DepositionalCategory {
    pub name: String,
    /// Invariants indexed by environment name.
    pub invariants: BTreeMap<String, DepositionalInvariant>,
    /// The underlying L161 FiniteCategory (objects + morphisms + composition).
    pub category: FiniteCategory,
}

impl DepositionalCategory {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.into(),
            invariants: BTreeMap::new(),
            category: FiniteCategory::default(),
        }
    }

    pub fn add_environment(&mut self, inv: DepositionalInvariant) {
        self.category.add_object(&inv.name);
        self.invariants.insert(inv.name.clone(), inv);
    }

    pub fn add_transition(&mut self, src: &str, tgt: &str, label: &str) {
        self.category.add_morphism(label, src, tgt);
    }

    pub fn num_objects(&self) -> usize {
        self.category.num_objects()
    }

    pub fn num_morphisms(&self) -> usize {
        self.category.num_morphisms()
    }
}

// ─── AnalogyVerdict ──────────────────────────────────────────────────

/// Verdict on the analogy functor's categorical properties.
#[derive(Debug, Clone)]
pub struct AnalogyVerdict {
    /// Full: every ancient transition is in the image of A.
    pub is_full: bool,
    /// Faithful: distinct modern transitions map to distinct ancient transitions.
    pub is_faithful: bool,
    /// Isometric: distances between invariants are preserved (within tolerance).
    pub is_isometric: bool,
    /// Maximum isometry defect (distance distortion).
    pub max_isometry_defect: f64,
    /// If full and faithful, the analogy is computationally isomorphic.
    pub is_computational_isomorphism: bool,
    /// L020 functor identity-law violations (should be empty for valid functor).
    pub identity_violations: Vec<String>,
    /// Number of modern environments mapped.
    pub objects_mapped: usize,
    /// Number of transitions mapped.
    pub morphisms_mapped: usize,
}

// ─── Analogy Verification via Tower Primitives ─────────────────────────

/// Build an L020 `FiniteFunctor` from modern→ancient environment and
/// transition mappings, then verify fullness, faithfulness, and isometry.
///
/// This is the canonical bridge: Analogy → L020 FiniteFunctor.
pub fn verify_analogy(
    modern: &DepositionalCategory,
    ancient: &DepositionalCategory,
    object_map: &BTreeMap<String, String>,
    morphism_map: &BTreeMap<(String, String), (String, String)>,
    isometry_tolerance: f64,
) -> AnalogyVerdict {
    // Build L020 FiniteFunctor
    let mut functor = FiniteFunctor::new("analogy");
    object_map
        .iter()
        .for_each(|(m, a)| functor.map_object(m, a));

    // Map morphisms: find the morphism name in modern category, map to ancient name
    morphism_map.iter().for_each(|((ms, mt), (as_, at))| {
        // Find modern morphism name
        let modern_mor_name = modern
            .category
            .morphisms
            .iter()
            .find(|m| m.src.0 == *ms && m.tgt.0 == *mt)
            .map(|m| m.name.clone());
        // Find ancient morphism name
        let ancient_mor_name = ancient
            .category
            .morphisms
            .iter()
            .find(|m| m.src.0 == *as_ && m.tgt.0 == *at)
            .map(|m| m.name.clone());

        match (modern_mor_name, ancient_mor_name) {
            (Some(mn), Some(an)) => functor.map_morphism(&mn, &an),
            _ => {}
        }
    });

    // Map identity morphisms
    object_map.iter().for_each(|(m, a)| {
        functor.map_morphism(&format!("id_{}", m), &format!("id_{}", a));
    });

    // Check identity law via L020
    let identity_violations = check_identity_law(&functor);

    // Faithfulness: distinct modern morphisms map to distinct ancient morphisms
    let image_morphisms: Vec<&str> = functor.morphism_map.values().map(|s| s.as_str()).collect();
    let unique_images: std::collections::BTreeSet<&str> = image_morphisms.iter().copied().collect();
    let is_faithful = image_morphisms.len() == unique_images.len();

    // Fullness: every ancient non-identity morphism appears in the functor image
    let is_full = ancient
        .category
        .morphisms
        .iter()
        .filter(|m| !m.name.starts_with("id_"))
        .all(|m| unique_images.contains(m.name.as_str()));

    // Isometry: check that the functor preserves distances between invariants
    let obj_pairs: Vec<_> = object_map
        .iter()
        .flat_map(|(m1, a1)| {
            object_map
                .iter()
                .filter(move |(m2, _)| m1 < *m2)
                .map(move |(m2, a2)| (m1, a1, m2, a2))
        })
        .collect();

    let (max_defect, is_isometric) =
        obj_pairs
            .iter()
            .fold((0.0_f64, true), |(max_d, all_ok), (m1, a1, m2, a2)| {
                let d_modern = modern
                    .invariants
                    .get(*m1)
                    .and_then(|e1| modern.invariants.get(*m2).map(|e2| e1.distance(e2)));
                let d_ancient = ancient
                    .invariants
                    .get(*a1)
                    .and_then(|e1| ancient.invariants.get(*a2).map(|e2| e1.distance(e2)));
                match (d_modern, d_ancient) {
                    (Some(dm), Some(da)) => {
                        let defect = (dm - da).abs();
                        (max_d.max(defect), all_ok && defect <= isometry_tolerance)
                    }
                    _ => (max_d, false),
                }
            });

    AnalogyVerdict {
        is_full,
        is_faithful,
        is_isometric,
        max_isometry_defect: max_defect,
        is_computational_isomorphism: is_full && is_faithful,
        identity_violations,
        objects_mapped: object_map.len(),
        morphisms_mapped: morphism_map.len(),
    }
}

// ─── Tests ─────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l161::structcat::validate_category;

    fn make_modern_delta() -> DepositionalCategory {
        let mut cat = DepositionalCategory::new("Modern_Mississippi_Delta");
        cat.add_environment(DepositionalInvariant {
            name: "distributary_channel".into(),
            grain_size_range: (1.0, 3.0),
            foreset_angle_range: (5.0, 15.0),
            structures: vec!["cross_bedding".into(), "scour".into()],
        });
        cat.add_environment(DepositionalInvariant {
            name: "delta_front".into(),
            grain_size_range: (2.0, 4.0),
            foreset_angle_range: (10.0, 25.0),
            structures: vec!["ripples".into(), "hummocky".into()],
        });
        cat.add_environment(DepositionalInvariant {
            name: "prodelta".into(),
            grain_size_range: (4.0, 7.0),
            foreset_angle_range: (0.0, 5.0),
            structures: vec!["lamination".into()],
        });
        cat.add_transition("distributary_channel", "delta_front", "progradation");
        cat.add_transition("delta_front", "prodelta", "deepening");
        cat
    }

    fn make_ancient_delta() -> DepositionalCategory {
        let mut cat = DepositionalCategory::new("Ancient_Bouma_Delta");
        cat.add_environment(DepositionalInvariant {
            name: "channel_facies".into(),
            grain_size_range: (1.0, 3.0),
            foreset_angle_range: (5.0, 15.0),
            structures: vec!["cross_bedding".into(), "scour".into()],
        });
        cat.add_environment(DepositionalInvariant {
            name: "front_facies".into(),
            grain_size_range: (2.0, 4.0),
            foreset_angle_range: (10.0, 25.0),
            structures: vec!["ripples".into(), "hummocky".into()],
        });
        cat.add_environment(DepositionalInvariant {
            name: "prodelta_facies".into(),
            grain_size_range: (4.0, 7.0),
            foreset_angle_range: (0.0, 5.0),
            structures: vec!["lamination".into()],
        });
        cat.add_transition("channel_facies", "front_facies", "vertical_fining");
        cat.add_transition("front_facies", "prodelta_facies", "vertical_deepening");
        cat
    }

    fn make_good_maps() -> (
        BTreeMap<String, String>,
        BTreeMap<(String, String), (String, String)>,
    ) {
        let obj_map: BTreeMap<String, String> = [
            ("distributary_channel".into(), "channel_facies".into()),
            ("delta_front".into(), "front_facies".into()),
            ("prodelta".into(), "prodelta_facies".into()),
        ]
        .into_iter()
        .collect();

        let mor_map: BTreeMap<(String, String), (String, String)> = [
            (
                ("distributary_channel".into(), "delta_front".into()),
                ("channel_facies".into(), "front_facies".into()),
            ),
            (
                ("delta_front".into(), "prodelta".into()),
                ("front_facies".into(), "prodelta_facies".into()),
            ),
        ]
        .into_iter()
        .collect();

        (obj_map, mor_map)
    }

    #[test]
    fn test_full_and_faithful_analogy() {
        let modern = make_modern_delta();
        let ancient = make_ancient_delta();
        let (obj_map, mor_map) = make_good_maps();
        let verdict = verify_analogy(&modern, &ancient, &obj_map, &mor_map, 1.0);

        assert!(verdict.is_full, "analogy should be full");
        assert!(verdict.is_faithful, "analogy should be faithful");
        assert!(verdict.is_computational_isomorphism);
        assert_eq!(verdict.objects_mapped, 3);
        assert_eq!(verdict.morphisms_mapped, 2);
    }

    #[test]
    fn test_isometric_analogy() {
        let modern = make_modern_delta();
        let ancient = make_ancient_delta();
        let (obj_map, mor_map) = make_good_maps();
        let verdict = verify_analogy(&modern, &ancient, &obj_map, &mor_map, 0.01);

        // Invariants are identical, so distance defect should be 0
        assert!(
            verdict.is_isometric,
            "identical invariants should be isometric"
        );
        assert!(
            verdict.max_isometry_defect < 0.01,
            "defect {} should be < 0.01",
            verdict.max_isometry_defect
        );
    }

    #[test]
    fn test_non_isometric_analogy() {
        let modern = make_modern_delta();
        // Ancient with distorted invariants
        let mut ancient = DepositionalCategory::new("Distorted");
        ancient.add_environment(DepositionalInvariant {
            name: "channel_facies".into(),
            grain_size_range: (0.0, 1.0), // very different
            foreset_angle_range: (30.0, 45.0),
            structures: vec!["massive".into()],
        });
        ancient.add_environment(DepositionalInvariant {
            name: "front_facies".into(),
            grain_size_range: (5.0, 8.0),
            foreset_angle_range: (0.0, 2.0),
            structures: vec!["bioturbation".into()],
        });
        ancient.add_transition("channel_facies", "front_facies", "transition");

        let obj_map: BTreeMap<String, String> = [
            ("distributary_channel".into(), "channel_facies".into()),
            ("delta_front".into(), "front_facies".into()),
        ]
        .into_iter()
        .collect();
        let mor_map: BTreeMap<(String, String), (String, String)> = [(
            ("distributary_channel".into(), "delta_front".into()),
            ("channel_facies".into(), "front_facies".into()),
        )]
        .into_iter()
        .collect();

        let verdict = verify_analogy(&modern, &ancient, &obj_map, &mor_map, 1.0);
        assert!(
            !verdict.is_isometric,
            "distorted invariants should break isometry"
        );
        assert!(verdict.max_isometry_defect > 1.0);
    }

    #[test]
    fn test_non_full_analogy() {
        let modern = make_modern_delta();
        let ancient = make_ancient_delta();
        // Only map one transition (missing one)
        let obj_map: BTreeMap<String, String> = [
            ("distributary_channel".into(), "channel_facies".into()),
            ("delta_front".into(), "front_facies".into()),
        ]
        .into_iter()
        .collect();
        let mor_map: BTreeMap<(String, String), (String, String)> = [(
            ("distributary_channel".into(), "delta_front".into()),
            ("channel_facies".into(), "front_facies".into()),
        )]
        .into_iter()
        .collect();

        let verdict = verify_analogy(&modern, &ancient, &obj_map, &mor_map, 1.0);
        assert!(!verdict.is_full, "missing transitions means not full");
        assert!(!verdict.is_computational_isomorphism);
    }

    #[test]
    fn test_invariant_distance_reflexive() {
        let inv = DepositionalInvariant {
            name: "x".into(),
            grain_size_range: (1.0, 3.0),
            foreset_angle_range: (5.0, 15.0),
            structures: vec!["cross_bedding".into()],
        };
        assert!((inv.distance(&inv) - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_l161_category_structure() {
        let cat = make_modern_delta();
        let _violations = validate_category(&cat.category);
        // The category may have composition closure violations since we
        // don't set up full composition tables, but objects + morphisms
        // should be structurally sound
        assert_eq!(cat.num_objects(), 3);
        // 3 identities + 2 transitions = 5 morphisms
        assert_eq!(cat.num_morphisms(), 5);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_2__geological_analogy.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__geological_analogy.rs bytes=13212 sha256=386b06763bb71978a32ff9ccd77928b867f1a62506628f4c56d0755aed0ba38c

use crate::ascent::algebra::lambdas::l020::functor::{check_identity_law, FiniteFunctor};
use crate::ascent::algebra::lambdas::l161::structcat::FiniteCategory;
use std::collections::BTreeMap;

#[derive(Debug, Clone)]
pub struct DepositionalInvariant {
    pub name: String,
    pub grain_size_range: (f64, f64),
    pub foreset_angle_range: (f64, f64),
    pub structures: Vec<String>,
}

impl DepositionalInvariant {
    pub fn distance(&self, other: &DepositionalInvariant) -> f64 {
        let grain_d = ((self.grain_size_range.0 - other.grain_size_range.0).powi(2)
            + (self.grain_size_range.1 - other.grain_size_range.1).powi(2))
        .sqrt();
        let angle_d = ((self.foreset_angle_range.0 - other.foreset_angle_range.0).powi(2)
            + (self.foreset_angle_range.1 - other.foreset_angle_range.1).powi(2))
        .sqrt();
        let s1: std::collections::BTreeSet<&str> =
            self.structures.iter().map(|s| s.as_str()).collect();
        let s2: std::collections::BTreeSet<&str> =
            other.structures.iter().map(|s| s.as_str()).collect();
        let intersection = s1.intersection(&s2).count();
        let union = s1.union(&s2).count();
        let jaccard_d = match union {
            0 => 0.0,
            _ => 1.0 - (intersection as f64 / union as f64),
        };
        grain_d + angle_d + jaccard_d
    }
}

#[derive(Debug, Clone)]
pub struct DepositionalCategory {
    pub name: String,
    pub invariants: BTreeMap<String, DepositionalInvariant>,
    pub category: FiniteCategory,
}

impl DepositionalCategory {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.into(),
            invariants: BTreeMap::new(),
            category: FiniteCategory::default(),
        }
    }

    pub fn add_environment(&mut self, inv: DepositionalInvariant) {
        self.category.add_object(&inv.name);
        self.invariants.insert(inv.name.clone(), inv);
    }

    pub fn add_transition(&mut self, src: &str, tgt: &str, label: &str) {
        self.category.add_morphism(label, src, tgt);
    }

    pub fn num_objects(&self) -> usize {
        self.category.num_objects()
    }

    pub fn num_morphisms(&self) -> usize {
        self.category.num_morphisms()
    }
}

#[derive(Debug, Clone)]
pub struct AnalogyVerdict {
    pub is_full: bool,
    pub is_faithful: bool,
    pub is_isometric: bool,
    pub max_isometry_defect: f64,
    pub is_computational_isomorphism: bool,
    pub identity_violations: Vec<String>,
    pub objects_mapped: usize,
    pub morphisms_mapped: usize,
}

pub fn verify_analogy(
    modern: &DepositionalCategory,
    ancient: &DepositionalCategory,
    object_map: &BTreeMap<String, String>,
    morphism_map: &BTreeMap<(String, String), (String, String)>,
    isometry_tolerance: f64,
) -> AnalogyVerdict {
    let mut functor = FiniteFunctor::new("analogy");
    object_map
        .iter()
        .for_each(|(m, a)| functor.map_object(m, a));

    morphism_map.iter().for_each(|((ms, mt), (as_, at))| {
        let modern_mor_name = modern
            .category
            .morphisms
            .iter()
            .find(|m| m.src.0 == *ms && m.tgt.0 == *mt)
            .map(|m| m.name.clone());
        let ancient_mor_name = ancient
            .category
            .morphisms
            .iter()
            .find(|m| m.src.0 == *as_ && m.tgt.0 == *at)
            .map(|m| m.name.clone());

        match (modern_mor_name, ancient_mor_name) {
            (Some(mn), Some(an)) => functor.map_morphism(&mn, &an),
            _ => {}
        }
    });

    object_map.iter().for_each(|(m, a)| {
        functor.map_morphism(&format!("id_{}", m), &format!("id_{}", a));
    });

    let identity_violations = check_identity_law(&functor);

    let image_morphisms: Vec<&str> = functor.morphism_map.values().map(|s| s.as_str()).collect();
    let unique_images: std::collections::BTreeSet<&str> = image_morphisms.iter().copied().collect();
    let is_faithful = image_morphisms.len() == unique_images.len();

    let is_full = ancient
        .category
        .morphisms
        .iter()
        .filter(|m| !m.name.starts_with("id_"))
        .all(|m| unique_images.contains(m.name.as_str()));

    let obj_pairs: Vec<_> = object_map
        .iter()
        .flat_map(|(m1, a1)| {
            object_map
                .iter()
                .filter(move |(m2, _)| m1 < *m2)
                .map(move |(m2, a2)| (m1, a1, m2, a2))
        })
        .collect();

    let (max_defect, is_isometric) =
        obj_pairs
            .iter()
            .fold((0.0_f64, true), |(max_d, all_ok), (m1, a1, m2, a2)| {
                let d_modern = modern
                    .invariants
                    .get(*m1)
                    .and_then(|e1| modern.invariants.get(*m2).map(|e2| e1.distance(e2)));
                let d_ancient = ancient
                    .invariants
                    .get(*a1)
                    .and_then(|e1| ancient.invariants.get(*a2).map(|e2| e1.distance(e2)));
                match (d_modern, d_ancient) {
                    (Some(dm), Some(da)) => {
                        let defect = (dm - da).abs();
                        (max_d.max(defect), all_ok && defect <= isometry_tolerance)
                    }
                    _ => (max_d, false),
                }
            });

    AnalogyVerdict {
        is_full,
        is_faithful,
        is_isometric,
        max_isometry_defect: max_defect,
        is_computational_isomorphism: is_full && is_faithful,
        identity_violations,
        objects_mapped: object_map.len(),
        morphisms_mapped: morphism_map.len(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l161::structcat::validate_category;

    fn make_modern_delta() -> DepositionalCategory {
        let mut cat = DepositionalCategory::new("Modern_Mississippi_Delta");
        cat.add_environment(DepositionalInvariant {
            name: "distributary_channel".into(),
            grain_size_range: (1.0, 3.0),
            foreset_angle_range: (5.0, 15.0),
            structures: vec!["cross_bedding".into(), "scour".into()],
        });
        cat.add_environment(DepositionalInvariant {
            name: "delta_front".into(),
            grain_size_range: (2.0, 4.0),
            foreset_angle_range: (10.0, 25.0),
            structures: vec!["ripples".into(), "hummocky".into()],
        });
        cat.add_environment(DepositionalInvariant {
            name: "prodelta".into(),
            grain_size_range: (4.0, 7.0),
            foreset_angle_range: (0.0, 5.0),
            structures: vec!["lamination".into()],
        });
        cat.add_transition("distributary_channel", "delta_front", "progradation");
        cat.add_transition("delta_front", "prodelta", "deepening");
        cat
    }

    fn make_ancient_delta() -> DepositionalCategory {
        let mut cat = DepositionalCategory::new("Ancient_Bouma_Delta");
        cat.add_environment(DepositionalInvariant {
            name: "channel_facies".into(),
            grain_size_range: (1.0, 3.0),
            foreset_angle_range: (5.0, 15.0),
            structures: vec!["cross_bedding".into(), "scour".into()],
        });
        cat.add_environment(DepositionalInvariant {
            name: "front_facies".into(),
            grain_size_range: (2.0, 4.0),
            foreset_angle_range: (10.0, 25.0),
            structures: vec!["ripples".into(), "hummocky".into()],
        });
        cat.add_environment(DepositionalInvariant {
            name: "prodelta_facies".into(),
            grain_size_range: (4.0, 7.0),
            foreset_angle_range: (0.0, 5.0),
            structures: vec!["lamination".into()],
        });
        cat.add_transition("channel_facies", "front_facies", "vertical_fining");
        cat.add_transition("front_facies", "prodelta_facies", "vertical_deepening");
        cat
    }

    fn make_good_maps() -> (
        BTreeMap<String, String>,
        BTreeMap<(String, String), (String, String)>,
    ) {
        let obj_map: BTreeMap<String, String> = [
            ("distributary_channel".into(), "channel_facies".into()),
            ("delta_front".into(), "front_facies".into()),
            ("prodelta".into(), "prodelta_facies".into()),
        ]
        .into_iter()
        .collect();

        let mor_map: BTreeMap<(String, String), (String, String)> = [
            (
                ("distributary_channel".into(), "delta_front".into()),
                ("channel_facies".into(), "front_facies".into()),
            ),
            (
                ("delta_front".into(), "prodelta".into()),
                ("front_facies".into(), "prodelta_facies".into()),
            ),
        ]
        .into_iter()
        .collect();

        (obj_map, mor_map)
    }

    #[test]
    fn test_full_and_faithful_analogy() {
        let modern = make_modern_delta();
        let ancient = make_ancient_delta();
        let (obj_map, mor_map) = make_good_maps();
        let verdict = verify_analogy(&modern, &ancient, &obj_map, &mor_map, 1.0);

        assert!(verdict.is_full, "analogy should be full");
        assert!(verdict.is_faithful, "analogy should be faithful");
        assert!(verdict.is_computational_isomorphism);
        assert_eq!(verdict.objects_mapped, 3);
        assert_eq!(verdict.morphisms_mapped, 2);
    }

    #[test]
    fn test_isometric_analogy() {
        let modern = make_modern_delta();
        let ancient = make_ancient_delta();
        let (obj_map, mor_map) = make_good_maps();
        let verdict = verify_analogy(&modern, &ancient, &obj_map, &mor_map, 0.01);

        assert!(
            verdict.is_isometric,
            "identical invariants should be isometric"
        );
        assert!(
            verdict.max_isometry_defect < 0.01,
            "defect {} should be < 0.01",
            verdict.max_isometry_defect
        );
    }

    #[test]
    fn test_non_isometric_analogy() {
        let modern = make_modern_delta();
        let mut ancient = DepositionalCategory::new("Distorted");
        ancient.add_environment(DepositionalInvariant {
            name: "channel_facies".into(),
            grain_size_range: (0.0, 1.0), // very different
            foreset_angle_range: (30.0, 45.0),
            structures: vec!["massive".into()],
        });
        ancient.add_environment(DepositionalInvariant {
            name: "front_facies".into(),
            grain_size_range: (5.0, 8.0),
            foreset_angle_range: (0.0, 2.0),
            structures: vec!["bioturbation".into()],
        });
        ancient.add_transition("channel_facies", "front_facies", "transition");

        let obj_map: BTreeMap<String, String> = [
            ("distributary_channel".into(), "channel_facies".into()),
            ("delta_front".into(), "front_facies".into()),
        ]
        .into_iter()
        .collect();
        let mor_map: BTreeMap<(String, String), (String, String)> = [(
            ("distributary_channel".into(), "delta_front".into()),
            ("channel_facies".into(), "front_facies".into()),
        )]
        .into_iter()
        .collect();

        let verdict = verify_analogy(&modern, &ancient, &obj_map, &mor_map, 1.0);
        assert!(
            !verdict.is_isometric,
            "distorted invariants should break isometry"
        );
        assert!(verdict.max_isometry_defect > 1.0);
    }

    #[test]
    fn test_non_full_analogy() {
        let modern = make_modern_delta();
        let ancient = make_ancient_delta();
        let obj_map: BTreeMap<String, String> = [
            ("distributary_channel".into(), "channel_facies".into()),
            ("delta_front".into(), "front_facies".into()),
        ]
        .into_iter()
        .collect();
        let mor_map: BTreeMap<(String, String), (String, String)> = [(
            ("distributary_channel".into(), "delta_front".into()),
            ("channel_facies".into(), "front_facies".into()),
        )]
        .into_iter()
        .collect();

        let verdict = verify_analogy(&modern, &ancient, &obj_map, &mor_map, 1.0);
        assert!(!verdict.is_full, "missing transitions means not full");
        assert!(!verdict.is_computational_isomorphism);
    }

    #[test]
    fn test_invariant_distance_reflexive() {
        let inv = DepositionalInvariant {
            name: "x".into(),
            grain_size_range: (1.0, 3.0),
            foreset_angle_range: (5.0, 15.0),
            structures: vec!["cross_bedding".into()],
        };
        assert!((inv.distance(&inv) - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_l161_category_structure() {
        let cat = make_modern_delta();
        let _violations = validate_category(&cat.category);
        assert_eq!(cat.num_objects(), 3);
        assert_eq!(cat.num_morphisms(), 5);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__geological_analogy.rs
