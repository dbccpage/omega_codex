
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum StratumTopology {
    Sphere,
    Plane,
    Torus,
    Genus(usize),
}

impl StratumTopology {
    pub fn expected_euler(&self) -> i64 {
        match self {
            StratumTopology::Sphere => 2,
            StratumTopology::Plane => 1,
            StratumTopology::Torus => 0,
            StratumTopology::Genus(g) => 2 - 2 * (*g as i64),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SimplicialSurface {
    pub vertices: Vec<[f64; 3]>,
    pub triangles: Vec<[usize; 3]>,
    pub edges: Vec<(usize, usize)>,
    pub topology: StratumTopology,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TectonicDeformation {
    pub displacements: Vec<[f64; 3]>,
    pub max_stress: f64,
    pub tensile_strength: f64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum InvarianceVerdict {
    Conserved { chi_before: i64, chi_after: i64 },
    Violated {
        chi_before: i64,
        chi_after: i64,
        tear_count: usize,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TopologicalTear {
    pub edge: (usize, usize),
    pub stress: f64,
}

pub fn extract_edges(triangles: &[[usize; 3]]) -> Vec<(usize, usize)> {
    let mut edge_set: std::collections::BTreeSet<(usize, usize)> =
        std::collections::BTreeSet::new();

    triangles.iter().for_each(|&[a, b, c]| {
        [(a, b), (b, c), (a, c)].iter().for_each(|&(u, v)| {
            let canonical = match u <= v {
                true => (u, v),
                false => (v, u),
            };
            edge_set.insert(canonical);
        });
    });

    edge_set.into_iter().collect()
}

pub fn euler_characteristic(surface: &SimplicialSurface) -> i64 {
    let v = surface.vertices.len() as i64;
    let e = surface.edges.len() as i64;
    let f = surface.triangles.len() as i64;
    v - e + f
}

pub fn apply_deformation(
    surface: &SimplicialSurface,
    deformation: &TectonicDeformation,
) -> SimplicialSurface {
    let new_vertices: Vec<[f64; 3]> = surface
        .vertices
        .iter()
        .zip(deformation.displacements.iter())
        .map(|(pos, disp)| [pos[0] + disp[0], pos[1] + disp[1], pos[2] + disp[2]])
        .collect();

    SimplicialSurface {
        vertices: new_vertices,
        triangles: surface.triangles.clone(),
        edges: surface.edges.clone(),
        topology: surface.topology,
    }
}

pub fn detect_tears(
    surface: &SimplicialSurface,
    deformation: &TectonicDeformation,
) -> Vec<TopologicalTear> {
    surface
        .edges
        .iter()
        .filter_map(|&(u, v)| {
            let du = &deformation.displacements[u];
            let dv = &deformation.displacements[v];
            let strain =
                ((du[0] - dv[0]).powi(2) + (du[1] - dv[1]).powi(2) + (du[2] - dv[2]).powi(2))
                    .sqrt();

            match strain > deformation.tensile_strength {
                true => Some(TopologicalTear {
                    edge: (u, v),
                    stress: strain,
                }),
                false => None,
            }
        })
        .collect()
}

pub fn apply_tears(surface: &SimplicialSurface, tears: &[TopologicalTear]) -> SimplicialSurface {
    let torn_edges: std::collections::BTreeSet<(usize, usize)> = tears
        .iter()
        .map(|t| {
            let (u, v) = t.edge;
            match u <= v {
                true => (u, v),
                false => (v, u),
            }
        })
        .collect();

    let surviving_edges: Vec<(usize, usize)> = surface
        .edges
        .iter()
        .copied()
        .filter(|&(u, v)| {
            let canonical = match u <= v {
                true => (u, v),
                false => (v, u),
            };
            !torn_edges.contains(&canonical)
        })
        .collect();

    let surviving_triangles: Vec<[usize; 3]> = surface
        .triangles
        .iter()
        .copied()
        .filter(|&[a, b, c]| {
            [(a, b), (b, c), (a, c)].iter().all(|&(u, v)| {
                let canonical = match u <= v {
                    true => (u, v),
                    false => (v, u),
                };
                !torn_edges.contains(&canonical)
            })
        })
        .collect();

    SimplicialSurface {
        vertices: surface.vertices.clone(),
        triangles: surviving_triangles,
        edges: surviving_edges,
        topology: surface.topology,
    }
}

pub fn verify_invariance(
    surface: &SimplicialSurface,
    deformation: &TectonicDeformation,
) -> InvarianceVerdict {
    let chi_before = euler_characteristic(surface);
    let tears = detect_tears(surface, deformation);

    match tears.is_empty() {
        true => {
            InvarianceVerdict::Conserved {
                chi_before,
                chi_after: chi_before,
            }
        }
        false => {
            let torn_surface = apply_tears(surface, &tears);
            let chi_after = euler_characteristic(&torn_surface);
            InvarianceVerdict::Violated {
                chi_before,
                chi_after,
                tear_count: tears.len(),
            }
        }
    }
}

pub fn topology_consistency(surface: &SimplicialSurface) -> bool {
    euler_characteristic(surface) == surface.topology.expected_euler()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tetrahedron_sphere() -> SimplicialSurface {
        let triangles = vec![[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]];
        let edges = extract_edges(&triangles);
        SimplicialSurface {
            vertices: vec![
                [0.0, 0.0, 0.0],
                [1.0, 0.0, 0.0],
                [0.5, 0.866, 0.0],
                [0.5, 0.289, 0.816],
            ],
            triangles,
            edges,
            topology: StratumTopology::Sphere,
        }
    }

    fn gentle_fold() -> TectonicDeformation {
        TectonicDeformation {
            displacements: vec![
                [0.01, 0.02, 0.05],
                [0.02, 0.01, 0.04],
                [0.015, 0.025, 0.03],
                [0.01, 0.01, 0.06],
            ],
            max_stress: 0.05,
            tensile_strength: 10.0,
        }
    }

    fn violent_tear() -> TectonicDeformation {
        TectonicDeformation {
            displacements: vec![
                [0.0, 0.0, 0.0],
                [0.0, 0.0, 0.0],
                [0.0, 0.0, 0.0],
                [100.0, 100.0, 100.0], // vertex 3 ripped away
            ],
            max_stress: 200.0,
            tensile_strength: 10.0,
        }
    }

    #[test]
    fn test_tetrahedron_euler() {
        let sphere = tetrahedron_sphere();
        assert_eq!(euler_characteristic(&sphere), 2);
    }

    #[test]
    fn test_topology_consistency() {
        let sphere = tetrahedron_sphere();
        assert!(topology_consistency(&sphere));
    }

    #[test]
    fn test_gentle_fold_conserves_chi() {
        let sphere = tetrahedron_sphere();
        let fold = gentle_fold();
        match verify_invariance(&sphere, &fold) {
            InvarianceVerdict::Conserved {
                chi_before,
                chi_after,
            } => {
                assert_eq!(chi_before, 2);
                assert_eq!(chi_after, 2);
            }
            other => panic!("Expected Conserved, got {:?}", other),
        }
    }

    #[test]
    fn test_violent_tear_violates_chi() {
        let sphere = tetrahedron_sphere();
        let tear = violent_tear();
        match verify_invariance(&sphere, &tear) {
            InvarianceVerdict::Violated {
                chi_before,
                tear_count,
                ..
            } => {
                assert_eq!(chi_before, 2);
                assert!(tear_count > 0);
            }
            other => panic!("Expected Violated, got {:?}", other),
        }
    }

    #[test]
    fn test_deformation_preserves_combinatorics() {
        let sphere = tetrahedron_sphere();
        let fold = gentle_fold();
        let deformed = apply_deformation(&sphere, &fold);
        assert_eq!(sphere.triangles.len(), deformed.triangles.len());
        assert_eq!(sphere.edges.len(), deformed.edges.len());
        assert_eq!(sphere.vertices.len(), deformed.vertices.len());
    }

    #[test]
    fn test_extract_edges_tetrahedron() {
        let tris = vec![[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]];
        let edges = extract_edges(&tris);
        assert_eq!(edges.len(), 6); // tetrahedron has 6 edges
    }

    #[test]
    fn test_stratum_topology_euler() {
        assert_eq!(StratumTopology::Sphere.expected_euler(), 2);
        assert_eq!(StratumTopology::Plane.expected_euler(), 1);
        assert_eq!(StratumTopology::Torus.expected_euler(), 0);
        assert_eq!(StratumTopology::Genus(2).expected_euler(), -2);
    }
}
