// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_2__map_colimit.rs bytes=17044 sha256=d7a7c0dd69fe92ae230407e2828e33d0288310cbc26a8e9f0644c68c46cc969b
//! --- yaml
//! title: map_colimit
//! file_name: map_colimit.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Colimits of Overlapping Geological Maps
//! substrate: Rust
//! version: 2
//! ---
//! # Problem 8 — Colimits of Overlapping Maps
//!
//! A geological survey produces N overlapping local structural maps.
//! We use categorical colimits to "glue" these maps into a single globally
//! consistent regional model.
//!
//! Let maps be objects Mᵢ (finite point sets). The overlaps are intersections
//! Mᵢⱼ = Mᵢ ∩ Mⱼ, with inclusion morphisms fᵢⱼ: Mᵢⱼ ↪ Mᵢ and gᵢⱼ: Mᵢⱼ ↪ Mⱼ.
//! The regional model is the colimit of this diagram — the disjoint union of
//! all Mᵢ quotiented by the equivalence relation identifying points glued
//! by the inclusions.
//!
//! If the maps conflict structurally, the colimit fails to exist uniquely
//! in the strictly consistent category, signaling a geological mapping error
//! (an obstruction).
//!
//! Tower bridges:
//!   down -> L020 (morphism, coproduct: Coproduct<A,B>)
//!   down -> L020 (equivalence: Equivalence trait, quotient)
//!   down -> L185 (∞-Limits & Colimits)
//!   down -> L335 (cloth collapse / terminal colimit)
//!   up   -> L060_2/strat_sheaf (sheaf gluing = colimit)

use std::collections::{BTreeMap, BTreeSet};

// ─── GeoPoint ──────────────────────────────────────────────────────────

/// A point on a geological map with spatial coordinates and structural data.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GeoPoint {
    /// Unique identifier within a local map.
    pub id: String,
    /// Discretized structural label (e.g. "anticline", "syncline", "fault").
    pub structure: String,
}

// ─── LocalMap ──────────────────────────────────────────────────────────

/// A local geological map: a finite set of geo-points.
#[derive(Debug, Clone)]
pub struct LocalMap {
    pub name: String,
    pub points: BTreeSet<GeoPoint>,
}

impl LocalMap {
    pub fn new(name: &str, points: Vec<GeoPoint>) -> Self {
        Self {
            name: name.into(),
            points: points.into_iter().collect(),
        }
    }
}

// ─── Overlap ───────────────────────────────────────────────────────────

/// An overlap specification between two maps: identifies which points
/// in map_i correspond to which points in map_j.
///
/// Each entry `(point_in_i, point_in_j)` asserts that these two points
/// represent the same geological location.
#[derive(Debug, Clone)]
pub struct Overlap {
    pub map_i: usize,
    pub map_j: usize,
    /// Correspondence: (id_in_map_i, id_in_map_j).
    pub correspondences: Vec<(String, String)>,
}

// ─── ColimitDiagram ────────────────────────────────────────────────────

/// The diagram whose colimit gives the glued regional model.
///
/// Objects: local maps M₀, M₁, ..., Mₙ₋₁.
/// Spans: for each overlap, inclusion morphisms from the intersection
///        into each map.
#[derive(Debug, Clone)]
pub struct ColimitDiagram {
    pub maps: Vec<LocalMap>,
    pub overlaps: Vec<Overlap>,
}

// ─── Obstruction ───────────────────────────────────────────────────────

/// A structural conflict detected during colimit construction.
#[derive(Debug, Clone)]
pub struct GluingObstruction {
    pub point_class: Vec<(usize, String)>,
    pub conflicting_structures: Vec<String>,
    pub description: String,
}

// ─── ColimitResult ─────────────────────────────────────────────────────

/// The result of computing the colimit (glued regional model).
#[derive(Debug, Clone)]
pub struct ColimitResult {
    /// Equivalence classes of identified points.
    pub equivalence_classes: Vec<Vec<(usize, String)>>,
    /// Total number of distinct geological points in the regional model.
    pub num_global_points: usize,
    /// Structural obstructions (conflicts).
    pub obstructions: Vec<GluingObstruction>,
    /// Whether the colimit is well-defined (no obstructions).
    pub is_consistent: bool,
}

// ─── Union-Find (Goo: algorithmically irreducible) ────────────────────

/// Union-Find for equivalence class computation.
///
/// **Goo classification**: Union-find requires mutable state and while-loop
/// path compression. This is algorithmically irreducible — there is no
/// purely functional encoding that preserves O(α(n)) amortized complexity.
/// Isolating it here quarantines the procedural tear from the rest of
/// the categorical computation.
fn union_find_classes(n: usize, merges: &[(usize, usize)]) -> BTreeMap<usize, Vec<usize>> {
    let mut parent: Vec<usize> = (0..n).collect();
    let mut rank: Vec<usize> = vec![0; n];

    let find = |parent: &mut Vec<usize>, mut x: usize| -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    };

    let union = |parent: &mut Vec<usize>, rank: &mut Vec<usize>, a: usize, b: usize| {
        let ra = find(parent, a);
        let rb = find(parent, b);
        match ra == rb {
            true => {}
            false => match rank[ra].cmp(&rank[rb]) {
                std::cmp::Ordering::Less => parent[ra] = rb,
                std::cmp::Ordering::Greater => parent[rb] = ra,
                std::cmp::Ordering::Equal => {
                    parent[rb] = ra;
                    rank[ra] += 1;
                }
            },
        }
    };

    merges
        .iter()
        .for_each(|&(a, b)| union(&mut parent, &mut rank, a, b));

    let mut classes: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    (0..n).for_each(|i| {
        let root = find(&mut parent, i);
        classes.entry(root).or_default().push(i);
    });
    classes
}

// ─── Colimit Computation ───────────────────────────────────────────────

/// Compute the colimit of a diagram of overlapping geological maps.
///
/// Uses union-find (Goo) to merge identified points. Detects obstructions
/// when the same equivalence class contains points with conflicting
/// structural labels.
pub fn compute_colimit(diagram: &ColimitDiagram) -> ColimitResult {
    // Build index: (map_index, point_id) → flat index
    let indexed_points: Vec<(usize, String, String)> = diagram
        .maps
        .iter()
        .enumerate()
        .flat_map(|(mi, m)| {
            m.points
                .iter()
                .map(move |p| (mi, p.id.clone(), p.structure.clone()))
        })
        .collect();

    let n = indexed_points.len();
    let point_index: BTreeMap<(usize, &str), usize> = indexed_points
        .iter()
        .enumerate()
        .map(|(idx, (mi, pid, _))| ((*mi, pid.as_str()), idx))
        .collect();

    // Build merge list from overlaps
    let merges: Vec<(usize, usize)> = diagram
        .overlaps
        .iter()
        .flat_map(|ov| {
            ov.correspondences.iter().filter_map(|(id_i, id_j)| {
                let idx_i = point_index.get(&(ov.map_i, id_i.as_str()));
                let idx_j = point_index.get(&(ov.map_j, id_j.as_str()));
                match (idx_i, idx_j) {
                    (Some(&a), Some(&b)) => Some((a, b)),
                    _ => None,
                }
            })
        })
        .collect();

    // Delegate to Goo union-find
    let classes = union_find_classes(n, &merges);

    // Build equivalence classes with labels
    let equivalence_classes: Vec<Vec<(usize, String)>> = classes
        .values()
        .map(|members| {
            members
                .iter()
                .map(|&idx| {
                    let (mi, pid, _) = &indexed_points[idx];
                    (*mi, pid.clone())
                })
                .collect()
        })
        .collect();

    // Detect obstructions: conflicting structures in same equivalence class
    let obstructions: Vec<GluingObstruction> = classes
        .values()
        .filter_map(|members| {
            let structures: BTreeSet<&str> = members
                .iter()
                .map(|&idx| indexed_points[idx].2.as_str())
                .collect();
            (structures.len() > 1).then(|| {
                let point_class: Vec<(usize, String)> = members
                    .iter()
                    .map(|&idx| {
                        let (mi, pid, _) = &indexed_points[idx];
                        (*mi, pid.clone())
                    })
                    .collect();
                let conflicting: Vec<String> = structures.iter().map(|s| s.to_string()).collect();
                GluingObstruction {
                    description: format!(
                        "Structural conflict: points {:?} have labels {:?}",
                        point_class, conflicting
                    ),
                    point_class,
                    conflicting_structures: conflicting,
                }
            })
        })
        .collect();

    ColimitResult {
        num_global_points: equivalence_classes.len(),
        is_consistent: obstructions.is_empty(),
        equivalence_classes,
        obstructions,
    }
}

// ─── Tests ─────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    fn make_consistent_diagram() -> ColimitDiagram {
        // Map 0: points A, B (both anticline)
        // Map 1: points B, C (anticline, syncline)
        // Overlap: Map0.B = Map1.B (both anticline → consistent)
        let m0 = LocalMap::new(
            "M0",
            vec![
                GeoPoint {
                    id: "A".into(),
                    structure: "anticline".into(),
                },
                GeoPoint {
                    id: "B".into(),
                    structure: "anticline".into(),
                },
            ],
        );
        let m1 = LocalMap::new(
            "M1",
            vec![
                GeoPoint {
                    id: "B".into(),
                    structure: "anticline".into(),
                },
                GeoPoint {
                    id: "C".into(),
                    structure: "syncline".into(),
                },
            ],
        );
        let overlap = Overlap {
            map_i: 0,
            map_j: 1,
            correspondences: vec![("B".into(), "B".into())],
        };
        ColimitDiagram {
            maps: vec![m0, m1],
            overlaps: vec![overlap],
        }
    }

    fn make_conflicting_diagram() -> ColimitDiagram {
        // Map 0: point P labeled "anticline"
        // Map 1: point P labeled "syncline"
        // Overlap identifies them → structural conflict (obstruction)
        let m0 = LocalMap::new(
            "M0",
            vec![GeoPoint {
                id: "P".into(),
                structure: "anticline".into(),
            }],
        );
        let m1 = LocalMap::new(
            "M1",
            vec![GeoPoint {
                id: "P".into(),
                structure: "syncline".into(),
            }],
        );
        let overlap = Overlap {
            map_i: 0,
            map_j: 1,
            correspondences: vec![("P".into(), "P".into())],
        };
        ColimitDiagram {
            maps: vec![m0, m1],
            overlaps: vec![overlap],
        }
    }

    #[test]
    fn test_consistent_colimit() {
        let diagram = make_consistent_diagram();
        let result = compute_colimit(&diagram);

        // 3 unique points: A (map 0), B (merged), C (map 1)
        assert_eq!(result.num_global_points, 3);
        assert!(result.is_consistent);
        assert!(result.obstructions.is_empty());
    }

    #[test]
    fn test_conflicting_colimit_detects_obstruction() {
        let diagram = make_conflicting_diagram();
        let result = compute_colimit(&diagram);

        assert_eq!(result.num_global_points, 1);
        assert!(!result.is_consistent);
        assert_eq!(result.obstructions.len(), 1);
        let obs = &result.obstructions[0];
        assert!(obs
            .conflicting_structures
            .contains(&"anticline".to_string()));
        assert!(obs.conflicting_structures.contains(&"syncline".to_string()));
    }

    #[test]
    fn test_no_overlap_is_disjoint_union() {
        let m0 = LocalMap::new(
            "M0",
            vec![GeoPoint {
                id: "A".into(),
                structure: "fault".into(),
            }],
        );
        let m1 = LocalMap::new(
            "M1",
            vec![GeoPoint {
                id: "B".into(),
                structure: "fold".into(),
            }],
        );
        let diagram = ColimitDiagram {
            maps: vec![m0, m1],
            overlaps: vec![],
        };
        let result = compute_colimit(&diagram);

        // No overlaps: colimit is the disjoint union
        assert_eq!(result.num_global_points, 2);
        assert!(result.is_consistent);
    }

    #[test]
    fn test_three_map_transitive_gluing() {
        // M0: {A}, M1: {A, B}, M2: {B}
        // Overlap 0↔1 on A, Overlap 1↔2 on B
        // Global: 2 points (A-class, B-class)
        let m0 = LocalMap::new(
            "M0",
            vec![GeoPoint {
                id: "A".into(),
                structure: "limestone".into(),
            }],
        );
        let m1 = LocalMap::new(
            "M1",
            vec![
                GeoPoint {
                    id: "A".into(),
                    structure: "limestone".into(),
                },
                GeoPoint {
                    id: "B".into(),
                    structure: "sandstone".into(),
                },
            ],
        );
        let m2 = LocalMap::new(
            "M2",
            vec![GeoPoint {
                id: "B".into(),
                structure: "sandstone".into(),
            }],
        );
        let diagram = ColimitDiagram {
            maps: vec![m0, m1, m2],
            overlaps: vec![
                Overlap {
                    map_i: 0,
                    map_j: 1,
                    correspondences: vec![("A".into(), "A".into())],
                },
                Overlap {
                    map_i: 1,
                    map_j: 2,
                    correspondences: vec![("B".into(), "B".into())],
                },
            ],
        };
        let result = compute_colimit(&diagram);
        assert_eq!(result.num_global_points, 2);
        assert!(result.is_consistent);
    }

    #[test]
    fn test_empty_diagram() {
        let diagram = ColimitDiagram {
            maps: vec![],
            overlaps: vec![],
        };
        let result = compute_colimit(&diagram);
        assert_eq!(result.num_global_points, 0);
        assert!(result.is_consistent);
    }

    #[test]
    fn test_single_map_identity_colimit() {
        let m0 = LocalMap::new(
            "M0",
            vec![
                GeoPoint {
                    id: "X".into(),
                    structure: "basalt".into(),
                },
                GeoPoint {
                    id: "Y".into(),
                    structure: "granite".into(),
                },
            ],
        );
        let diagram = ColimitDiagram {
            maps: vec![m0],
            overlaps: vec![],
        };
        let result = compute_colimit(&diagram);
        assert_eq!(result.num_global_points, 2);
        assert!(result.is_consistent);
    }

    #[test]
    fn test_union_find_classes_isolated() {
        // Direct test of the Goo union-find
        let classes = union_find_classes(5, &[(0, 1), (2, 3)]);
        // Should have 3 classes: {0,1}, {2,3}, {4}
        assert_eq!(classes.len(), 3);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060_2__map_colimit.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__map_colimit.rs bytes=11301 sha256=1d1492a9f8fbd2d18a723aefd3b8adbf0bf528b0d4cf60785f865d1f9e00d365

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GeoPoint {
    pub id: String,
    pub structure: String,
}

#[derive(Debug, Clone)]
pub struct LocalMap {
    pub name: String,
    pub points: BTreeSet<GeoPoint>,
}

impl LocalMap {
    pub fn new(name: &str, points: Vec<GeoPoint>) -> Self {
        Self {
            name: name.into(),
            points: points.into_iter().collect(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct Overlap {
    pub map_i: usize,
    pub map_j: usize,
    pub correspondences: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
pub struct ColimitDiagram {
    pub maps: Vec<LocalMap>,
    pub overlaps: Vec<Overlap>,
}

#[derive(Debug, Clone)]
pub struct GluingObstruction {
    pub point_class: Vec<(usize, String)>,
    pub conflicting_structures: Vec<String>,
    pub description: String,
}

#[derive(Debug, Clone)]
pub struct ColimitResult {
    pub equivalence_classes: Vec<Vec<(usize, String)>>,
    pub num_global_points: usize,
    pub obstructions: Vec<GluingObstruction>,
    pub is_consistent: bool,
}

fn union_find_classes(n: usize, merges: &[(usize, usize)]) -> BTreeMap<usize, Vec<usize>> {
    let mut parent: Vec<usize> = (0..n).collect();
    let mut rank: Vec<usize> = vec![0; n];

    let find = |parent: &mut Vec<usize>, mut x: usize| -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    };

    let union = |parent: &mut Vec<usize>, rank: &mut Vec<usize>, a: usize, b: usize| {
        let ra = find(parent, a);
        let rb = find(parent, b);
        match ra == rb {
            true => {}
            false => match rank[ra].cmp(&rank[rb]) {
                std::cmp::Ordering::Less => parent[ra] = rb,
                std::cmp::Ordering::Greater => parent[rb] = ra,
                std::cmp::Ordering::Equal => {
                    parent[rb] = ra;
                    rank[ra] += 1;
                }
            },
        }
    };

    merges
        .iter()
        .for_each(|&(a, b)| union(&mut parent, &mut rank, a, b));

    let mut classes: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    (0..n).for_each(|i| {
        let root = find(&mut parent, i);
        classes.entry(root).or_default().push(i);
    });
    classes
}

pub fn compute_colimit(diagram: &ColimitDiagram) -> ColimitResult {
    let indexed_points: Vec<(usize, String, String)> = diagram
        .maps
        .iter()
        .enumerate()
        .flat_map(|(mi, m)| {
            m.points
                .iter()
                .map(move |p| (mi, p.id.clone(), p.structure.clone()))
        })
        .collect();

    let n = indexed_points.len();
    let point_index: BTreeMap<(usize, &str), usize> = indexed_points
        .iter()
        .enumerate()
        .map(|(idx, (mi, pid, _))| ((*mi, pid.as_str()), idx))
        .collect();

    let merges: Vec<(usize, usize)> = diagram
        .overlaps
        .iter()
        .flat_map(|ov| {
            ov.correspondences.iter().filter_map(|(id_i, id_j)| {
                let idx_i = point_index.get(&(ov.map_i, id_i.as_str()));
                let idx_j = point_index.get(&(ov.map_j, id_j.as_str()));
                match (idx_i, idx_j) {
                    (Some(&a), Some(&b)) => Some((a, b)),
                    _ => None,
                }
            })
        })
        .collect();

    let classes = union_find_classes(n, &merges);

    let equivalence_classes: Vec<Vec<(usize, String)>> = classes
        .values()
        .map(|members| {
            members
                .iter()
                .map(|&idx| {
                    let (mi, pid, _) = &indexed_points[idx];
                    (*mi, pid.clone())
                })
                .collect()
        })
        .collect();

    let obstructions: Vec<GluingObstruction> = classes
        .values()
        .filter_map(|members| {
            let structures: BTreeSet<&str> = members
                .iter()
                .map(|&idx| indexed_points[idx].2.as_str())
                .collect();
            (structures.len() > 1).then(|| {
                let point_class: Vec<(usize, String)> = members
                    .iter()
                    .map(|&idx| {
                        let (mi, pid, _) = &indexed_points[idx];
                        (*mi, pid.clone())
                    })
                    .collect();
                let conflicting: Vec<String> = structures.iter().map(|s| s.to_string()).collect();
                GluingObstruction {
                    description: format!(
                        "Structural conflict: points {:?} have labels {:?}",
                        point_class, conflicting
                    ),
                    point_class,
                    conflicting_structures: conflicting,
                }
            })
        })
        .collect();

    ColimitResult {
        num_global_points: equivalence_classes.len(),
        is_consistent: obstructions.is_empty(),
        equivalence_classes,
        obstructions,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_consistent_diagram() -> ColimitDiagram {
        let m0 = LocalMap::new(
            "M0",
            vec![
                GeoPoint {
                    id: "A".into(),
                    structure: "anticline".into(),
                },
                GeoPoint {
                    id: "B".into(),
                    structure: "anticline".into(),
                },
            ],
        );
        let m1 = LocalMap::new(
            "M1",
            vec![
                GeoPoint {
                    id: "B".into(),
                    structure: "anticline".into(),
                },
                GeoPoint {
                    id: "C".into(),
                    structure: "syncline".into(),
                },
            ],
        );
        let overlap = Overlap {
            map_i: 0,
            map_j: 1,
            correspondences: vec![("B".into(), "B".into())],
        };
        ColimitDiagram {
            maps: vec![m0, m1],
            overlaps: vec![overlap],
        }
    }

    fn make_conflicting_diagram() -> ColimitDiagram {
        let m0 = LocalMap::new(
            "M0",
            vec![GeoPoint {
                id: "P".into(),
                structure: "anticline".into(),
            }],
        );
        let m1 = LocalMap::new(
            "M1",
            vec![GeoPoint {
                id: "P".into(),
                structure: "syncline".into(),
            }],
        );
        let overlap = Overlap {
            map_i: 0,
            map_j: 1,
            correspondences: vec![("P".into(), "P".into())],
        };
        ColimitDiagram {
            maps: vec![m0, m1],
            overlaps: vec![overlap],
        }
    }

    #[test]
    fn test_consistent_colimit() {
        let diagram = make_consistent_diagram();
        let result = compute_colimit(&diagram);

        assert_eq!(result.num_global_points, 3);
        assert!(result.is_consistent);
        assert!(result.obstructions.is_empty());
    }

    #[test]
    fn test_conflicting_colimit_detects_obstruction() {
        let diagram = make_conflicting_diagram();
        let result = compute_colimit(&diagram);

        assert_eq!(result.num_global_points, 1);
        assert!(!result.is_consistent);
        assert_eq!(result.obstructions.len(), 1);
        let obs = &result.obstructions[0];
        assert!(obs
            .conflicting_structures
            .contains(&"anticline".to_string()));
        assert!(obs.conflicting_structures.contains(&"syncline".to_string()));
    }

    #[test]
    fn test_no_overlap_is_disjoint_union() {
        let m0 = LocalMap::new(
            "M0",
            vec![GeoPoint {
                id: "A".into(),
                structure: "fault".into(),
            }],
        );
        let m1 = LocalMap::new(
            "M1",
            vec![GeoPoint {
                id: "B".into(),
                structure: "fold".into(),
            }],
        );
        let diagram = ColimitDiagram {
            maps: vec![m0, m1],
            overlaps: vec![],
        };
        let result = compute_colimit(&diagram);

        assert_eq!(result.num_global_points, 2);
        assert!(result.is_consistent);
    }

    #[test]
    fn test_three_map_transitive_gluing() {
        let m0 = LocalMap::new(
            "M0",
            vec![GeoPoint {
                id: "A".into(),
                structure: "limestone".into(),
            }],
        );
        let m1 = LocalMap::new(
            "M1",
            vec![
                GeoPoint {
                    id: "A".into(),
                    structure: "limestone".into(),
                },
                GeoPoint {
                    id: "B".into(),
                    structure: "sandstone".into(),
                },
            ],
        );
        let m2 = LocalMap::new(
            "M2",
            vec![GeoPoint {
                id: "B".into(),
                structure: "sandstone".into(),
            }],
        );
        let diagram = ColimitDiagram {
            maps: vec![m0, m1, m2],
            overlaps: vec![
                Overlap {
                    map_i: 0,
                    map_j: 1,
                    correspondences: vec![("A".into(), "A".into())],
                },
                Overlap {
                    map_i: 1,
                    map_j: 2,
                    correspondences: vec![("B".into(), "B".into())],
                },
            ],
        };
        let result = compute_colimit(&diagram);
        assert_eq!(result.num_global_points, 2);
        assert!(result.is_consistent);
    }

    #[test]
    fn test_empty_diagram() {
        let diagram = ColimitDiagram {
            maps: vec![],
            overlaps: vec![],
        };
        let result = compute_colimit(&diagram);
        assert_eq!(result.num_global_points, 0);
        assert!(result.is_consistent);
    }

    #[test]
    fn test_single_map_identity_colimit() {
        let m0 = LocalMap::new(
            "M0",
            vec![
                GeoPoint {
                    id: "X".into(),
                    structure: "basalt".into(),
                },
                GeoPoint {
                    id: "Y".into(),
                    structure: "granite".into(),
                },
            ],
        );
        let diagram = ColimitDiagram {
            maps: vec![m0],
            overlaps: vec![],
        };
        let result = compute_colimit(&diagram);
        assert_eq!(result.num_global_points, 2);
        assert!(result.is_consistent);
    }

    #[test]
    fn test_union_find_classes_isolated() {
        let classes = union_find_classes(5, &[(0, 1), (2, 3)]);
        assert_eq!(classes.len(), 3);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__map_colimit.rs
