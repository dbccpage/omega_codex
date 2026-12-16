// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l425_euler_stratum_invariance__stratum_invariance.rs bytes=14824 sha256=e2f30e622f8ece64f465ebd225498afc6240ac4d0204961459498ca1a6312511
//! --- yaml
//! title: euler_stratum_invariance
//! file_name: stratum_invariance.rs
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Gauss-Bonnet Invariance under Continuous Deformation
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L425 — Euler Characteristic of a Stratum
//!
//! **Operator:** `(Stratum, TectonicDeformation) → InvarianceVerdict`
//!
//! Prove that the Euler characteristic χ_geo of a completely conformable
//! sedimentary layer (a 2-manifold without boundary) remains invariant
//! under tectonic folding operations, assuming no erosional punctuation
//! (holes) or tearing occurs.
//!
//! By the Gauss-Bonnet theorem and topological invariance, folding a
//! continuous 2D surface is a homotopy-preserving continuous deformation.
//! Since the layer is homeomorphic to a 2-sphere (χ = 2) or a plane
//! (χ = 1), its Euler characteristic is fixed. Any tectonic stress is
//! merely a diffeomorphism. Unless the stress breaches the ultimate
//! tensile strength (inducing a topological tear/fault, which changes
//! the Betti numbers), χ_geo is strictly conserved.
//!
//! ```text
//! Stratum →[triangulate]→ SimplicialSurface →[deform]→ DeformedSurface
//!   →[verify χ]→ InvarianceVerdict
//! ```
//!
//! ## Tower bridges
//! ```text
//! down → L023 (Algebraic Topology — Euler characteristic, Betti numbers)
//!        L022 (Differential Geometry — Gauss-Bonnet, curvature)
//! up   → L422 (Fault Network Homeomorphism — homeomorphism detection)
//!        L424 (Betti Fracture Sets — structural destruction thresholds)
//! ```

use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// The topology class of a sedimentary stratum.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum StratumTopology {
    /// Closed 2-sphere (no boundary): χ = 2.
    Sphere,
    /// Plane / disk (with boundary): χ = 1.
    Plane,
    /// Torus (genus-1 surface): χ = 0.
    Torus,
    /// General surface of genus g: χ = 2 - 2g.
    Genus(usize),
}

impl StratumTopology {
    /// The expected Euler characteristic of this surface type.
    pub fn expected_euler(&self) -> i64 {
        match self {
            StratumTopology::Sphere => 2,
            StratumTopology::Plane => 1,
            StratumTopology::Torus => 0,
            StratumTopology::Genus(g) => 2 - 2 * (*g as i64),
        }
    }
}

/// A triangulated 2-manifold representing a sedimentary stratum.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SimplicialSurface {
    /// Vertex positions (x, y, z).
    pub vertices: Vec<[f64; 3]>,
    /// Triangular faces as vertex index triples.
    pub triangles: Vec<[usize; 3]>,
    /// Edge list (derived from triangles).
    pub edges: Vec<(usize, usize)>,
    /// Expected topology of the stratum.
    pub topology: StratumTopology,
}

/// A tectonic deformation: a continuous map on vertex positions.
/// Represented as a displacement field δ(x, y, z).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TectonicDeformation {
    /// Displacement vectors for each vertex: [δx, δy, δz].
    pub displacements: Vec<[f64; 3]>,
    /// Maximum stress magnitude applied.
    pub max_stress: f64,
    /// Ultimate tensile strength of the rock.
    pub tensile_strength: f64,
}

/// Result of the invariance verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum InvarianceVerdict {
    /// χ is conserved: the deformation is a diffeomorphism.
    Conserved { chi_before: i64, chi_after: i64 },
    /// χ is violated: a topological tear has occurred.
    Violated {
        chi_before: i64,
        chi_after: i64,
        tear_count: usize,
    },
}

/// A topological tear induced by exceeding tensile strength.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TopologicalTear {
    /// The edge (u, v) that tore.
    pub edge: (usize, usize),
    /// The stress that caused the tear.
    pub stress: f64,
}

// ============================================================================
// Operators (pure morphisms)
// ============================================================================

/// Extract edges from a triangle mesh (each edge appears once).
///
/// ```text
/// extract_edges: &[[usize; 3]] → Vec<(usize, usize)>
/// ```
pub fn extract_edges(triangles: &[[usize; 3]]) -> Vec<(usize, usize)> {
    let mut edge_set: std::collections::BTreeSet<(usize, usize)> =
        std::collections::BTreeSet::new();

    triangles.iter().for_each(|&[a, b, c]| {
        // Canonical ordering: (min, max)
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

/// Compute the Euler characteristic χ = V - E + F of a triangulated surface.
///
/// ```text
/// euler_characteristic: &SimplicialSurface → i64
/// ```
pub fn euler_characteristic(surface: &SimplicialSurface) -> i64 {
    let v = surface.vertices.len() as i64;
    let e = surface.edges.len() as i64;
    let f = surface.triangles.len() as i64;
    v - e + f
}

/// Apply a tectonic deformation to a surface, producing the deformed surface.
///
/// ```text
/// apply_deformation: (&SimplicialSurface, &TectonicDeformation) → SimplicialSurface
/// ```
///
/// The deformation only moves vertices. If no tear occurs, the
/// combinatorial structure (triangles, edges) remains identical,
/// guaranteeing χ invariance by construction.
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

/// Detect edges where the deformation exceeds tensile strength (tears).
///
/// ```text
/// detect_tears: (&SimplicialSurface, &TectonicDeformation) → Vec<TopologicalTear>
/// ```
///
/// An edge tears when the differential strain across it exceeds
/// the rock's ultimate tensile strength.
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
            // Differential displacement (strain proxy)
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

/// Remove torn edges and their adjacent faces, yielding the post-tear surface.
///
/// ```text
/// apply_tears: (&SimplicialSurface, &[TopologicalTear]) → SimplicialSurface
/// ```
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
            // Triangle survives iff none of its edges tore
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

/// Verify Euler characteristic invariance under tectonic deformation.
///
/// The core VERIFY operator:
/// ```text
/// verify_invariance: (&SimplicialSurface, &TectonicDeformation) → InvarianceVerdict
/// ```
///
/// If max_stress < tensile_strength → deformation is a diffeomorphism → χ conserved.
/// If max_stress ≥ tensile_strength → tears may occur → χ may change.
pub fn verify_invariance(
    surface: &SimplicialSurface,
    deformation: &TectonicDeformation,
) -> InvarianceVerdict {
    let chi_before = euler_characteristic(surface);
    let tears = detect_tears(surface, deformation);

    match tears.is_empty() {
        true => {
            // No tears: combinatorial structure unchanged → χ invariant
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

/// Check that χ matches the expected value for the surface topology.
///
/// ```text
/// topology_consistency: &SimplicialSurface → bool
/// ```
pub fn topology_consistency(surface: &SimplicialSurface) -> bool {
    euler_characteristic(surface) == surface.topology.expected_euler()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a minimal triangulated sphere: a tetrahedron (4 vertices, 6 edges, 4 faces).
    /// χ = 4 - 6 + 4 = 2 ✓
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

    /// A gentle fold: displacements well below tensile strength.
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

    /// A violent tear: one vertex ripped far away.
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
        // Same number of triangles/edges/vertices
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l425_euler_stratum_invariance__stratum_invariance.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__stratum_invariance.rs bytes=9240 sha256=749a2efdef5c895061fd6857c2fea1cd328cbbb6864d0bd8b45002dd7c07c3d3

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__stratum_invariance.rs
