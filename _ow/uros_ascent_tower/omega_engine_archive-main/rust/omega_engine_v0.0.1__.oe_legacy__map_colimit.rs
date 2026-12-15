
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
