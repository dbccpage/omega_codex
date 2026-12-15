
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
