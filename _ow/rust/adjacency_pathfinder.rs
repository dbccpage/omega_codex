// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l426_adjacency_topology_gis__adjacency_pathfinder.rs bytes=19020 sha256=ce36c9839b50b6c73a44ba250bd78ea0c4c27980a6e253b15bac6215bffa6af9
//! --- yaml
//! title: adjacency_topology_gis
//! file_name: adjacency_pathfinder.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: CW Complex Dual Graph — ℓ¹ Geodesic Pathfinding
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L426 — Adjacency Topology in GIS
//!
//! **Operator:** `GeologicalMap → HydrothermalConduit`
//!
//! Formalize the spatial adjacency of discrete rock formations as a cellular
//! topology map, and define a pathfinding functor that identifies the most
//! probable conduit for hydrothermal mineralized fluids.
//!
//! Each distinct rock unit is a 2D face in a CW complex. The dual graph has
//! vertices = rock units and edges iff two units share a 1D boundary (contact).
//! Edge weights correspond to the permeability contrast across the contact.
//! The hydrothermal pathfinder is a minimal-path functor finding the
//! lowest-resistance ℓ¹ geodesic through the dual graph.
//!
//! ```text
//! GeologicalMap →[CW complex]→ CellComplex →[dualize]→ DualGraph
//!   →[weight by permeability]→ WeightedGraph →[ℓ¹ geodesic]→ HydrothermalConduit
//! ```
//!
//! ## Tower bridges
//! ```text
//! down → L023 (Algebraic Topology — CW complexes, cellular homology)
//!        L021 (Point-Set Topology — neighborhood, basis)
//! up   → L422 (Fault Network Homeomorphism — graph invariants)
//!        L424 (Betti Fracture Sets — percolation thresholds)
//! ```

use serde::{Deserialize, Serialize};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

// ============================================================================
// Types
// ============================================================================

/// A rock formation (face in the CW complex).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RockUnit {
    /// Unique identifier for this rock unit.
    pub id: usize,
    /// Lithology name (e.g., "granite", "basalt", "sandstone").
    pub lithology: String,
    /// Permeability of this unit (in darcy or relative units).
    pub permeability: f64,
    /// Boundary vertices (polygon outline) — for adjacency detection.
    pub boundary_vertices: Vec<usize>,
}

/// A geological contact between two adjacent rock units.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GeologicalContact {
    /// Rock unit on one side.
    pub unit_a: usize,
    /// Rock unit on the other side.
    pub unit_b: usize,
    /// Shared boundary vertices.
    pub shared_boundary: Vec<usize>,
    /// Permeability contrast (transmissibility) across this contact.
    pub transmissibility: f64,
}

/// A geological map as a CW complex.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GeologicalMap {
    /// Rock units (2-cells).
    pub units: Vec<RockUnit>,
    /// Contacts between units (1-cells in the dual sense).
    pub contacts: Vec<GeologicalContact>,
}

/// The dual graph of the geological map.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DualGraph {
    /// Number of vertices (one per rock unit).
    pub vertex_count: usize,
    /// Adjacency list: vertex → [(neighbor, weight)].
    pub adjacency: BTreeMap<usize, Vec<(usize, f64)>>,
}

/// A hydrothermal conduit: the optimal fluid pathway through the rock mass.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HydrothermalConduit {
    /// Ordered sequence of rock unit IDs along the conduit.
    pub path: Vec<usize>,
    /// Total ℓ¹ resistance (sum of edge weights along path).
    pub total_resistance: f64,
    /// Individual segment resistances.
    pub segment_resistances: Vec<f64>,
}

// ============================================================================
// Operators (pure morphisms)
// ============================================================================

/// Detect contacts between rock units based on shared boundary vertices.
///
/// ```text
/// detect_contacts: &[RockUnit] → Vec<GeologicalContact>
/// ```
///
/// Two units are adjacent iff they share at least one boundary vertex.
/// Transmissibility is the harmonic mean of their permeabilities,
/// weighted by the number of shared vertices.
pub fn detect_contacts(units: &[RockUnit]) -> Vec<GeologicalContact> {
    let n = units.len();
    (0..n)
        .flat_map(|i| {
            (i + 1..n).filter_map(move |j| {
                let boundary_i: BTreeSet<usize> =
                    units[i].boundary_vertices.iter().copied().collect();
                let boundary_j: BTreeSet<usize> =
                    units[j].boundary_vertices.iter().copied().collect();
                let shared: Vec<usize> = boundary_i.intersection(&boundary_j).copied().collect();

                match shared.is_empty() {
                    true => None,
                    false => {
                        // Harmonic mean of permeabilities × shared boundary length
                        let k_i = units[i].permeability;
                        let k_j = units[j].permeability;
                        let transmissibility = match (k_i + k_j).abs() > 1e-15 {
                            true => 2.0 * k_i * k_j / (k_i + k_j) * shared.len() as f64,
                            false => 0.0,
                        };
                        Some(GeologicalContact {
                            unit_a: units[i].id,
                            unit_b: units[j].id,
                            shared_boundary: shared,
                            transmissibility,
                        })
                    }
                }
            })
        })
        .collect()
}

/// Construct the dual graph from a geological map.
///
/// ```text
/// dualize: &GeologicalMap → DualGraph
/// ```
///
/// Vertices = rock units; edges weighted by 1/transmissibility (resistance).
/// A high-transmissibility contact has low resistance.
pub fn dualize(map: &GeologicalMap) -> DualGraph {
    let vertex_count = map.units.len();
    let mut adjacency: BTreeMap<usize, Vec<(usize, f64)>> = BTreeMap::new();

    // Initialize all vertices
    map.units.iter().for_each(|u| {
        adjacency.entry(u.id).or_insert_with(Vec::new);
    });

    // Add edges weighted by resistance = 1 / transmissibility
    map.contacts.iter().for_each(|c| {
        let resistance = match c.transmissibility > 1e-15 {
            true => 1.0 / c.transmissibility,
            false => f64::INFINITY,
        };

        adjacency
            .entry(c.unit_a)
            .or_insert_with(Vec::new)
            .push((c.unit_b, resistance));
        adjacency
            .entry(c.unit_b)
            .or_insert_with(Vec::new)
            .push((c.unit_a, resistance));
    });

    DualGraph {
        vertex_count,
        adjacency,
    }
}

/// Find the minimum-resistance (ℓ¹ geodesic) path between two rock units.
///
/// The core SEARCH operator:
/// ```text
/// l1_geodesic: (&DualGraph, source, target) → Option<HydrothermalConduit>
/// ```
///
/// Uses Dijkstra's algorithm (the ℓ¹-optimal pathfinder on non-negative
/// weighted graphs). The total path cost is the sum of edge resistances,
/// which is the ℓ¹ norm of the resistance vector along the path.
pub fn l1_geodesic(graph: &DualGraph, source: usize, target: usize) -> Option<HydrothermalConduit> {
    // Dijkstra with BinaryHeap (min-heap via Reverse)
    let mut dist: BTreeMap<usize, f64> = BTreeMap::new();
    let mut prev: BTreeMap<usize, usize> = BTreeMap::new();
    let mut heap: BinaryHeap<Reverse<OrdF64Entry>> = BinaryHeap::new();

    dist.insert(source, 0.0);
    heap.push(Reverse(OrdF64Entry {
        cost: 0.0,
        node: source,
    }));

    // Relaxation loop
    #[allow(clippy::while_let_loop)]
    loop {
        match heap.pop() {
            None => break,
            Some(Reverse(entry)) => {
                match entry.node == target {
                    true => break,
                    false => {}
                }

                let current_dist = *dist.get(&entry.node).unwrap_or(&f64::INFINITY);
                match entry.cost > current_dist {
                    true => {} // stale entry, skip
                    false => {
                        graph
                            .adjacency
                            .get(&entry.node)
                            .unwrap_or(&vec![])
                            .iter()
                            .for_each(|&(neighbor, weight)| {
                                let new_dist = current_dist + weight;
                                let old_dist = *dist.get(&neighbor).unwrap_or(&f64::INFINITY);
                                match new_dist < old_dist {
                                    true => {
                                        dist.insert(neighbor, new_dist);
                                        prev.insert(neighbor, entry.node);
                                        heap.push(Reverse(OrdF64Entry {
                                            cost: new_dist,
                                            node: neighbor,
                                        }));
                                    }
                                    false => {}
                                }
                            });
                    }
                }
            }
        }
    }

    // Reconstruct path from target back to source
    match dist.contains_key(&target) {
        false => None,
        true => {
            let total_resistance = dist[&target];
            match total_resistance.is_infinite() {
                true => None,
                false => {
                    let mut path = vec![target];
                    let mut current = target;
                    #[allow(unused_assignments)]
                    {
                        let mut done = false;
                        while current != source {
                            match prev.get(&current) {
                                Some(&p) => {
                                    path.push(p);
                                    current = p;
                                }
                                None => {
                                    done = true;
                                    break;
                                }
                            }
                        }
                        let _ = done;
                    }
                    path.reverse();

                    // Compute individual segment resistances
                    let segment_resistances: Vec<f64> = path
                        .windows(2)
                        .filter_map(|w| {
                            let from = w[0];
                            let to = w[1];
                            graph.adjacency.get(&from).and_then(|neighbors| {
                                neighbors.iter().find(|&&(n, _)| n == to).map(|&(_, r)| r)
                            })
                        })
                        .collect();

                    Some(HydrothermalConduit {
                        path,
                        total_resistance,
                        segment_resistances,
                    })
                }
            }
        }
    }
}

/// Compute the total ℓ¹ resistance of a conduit.
///
/// ```text
/// l1_norm: &HydrothermalConduit → f64
/// ```
pub fn l1_norm(conduit: &HydrothermalConduit) -> f64 {
    conduit
        .segment_resistances
        .iter()
        .fold(0.0, |acc, &r| acc + r)
}

/// Identify all rock units reachable from a source within a resistance budget.
///
/// ```text
/// reachable_within: (&DualGraph, source, budget) → BTreeSet<usize>
/// ```
pub fn reachable_within(graph: &DualGraph, source: usize, budget: f64) -> BTreeSet<usize> {
    let mut dist: BTreeMap<usize, f64> = BTreeMap::new();
    let mut heap: BinaryHeap<Reverse<OrdF64Entry>> = BinaryHeap::new();

    dist.insert(source, 0.0);
    heap.push(Reverse(OrdF64Entry {
        cost: 0.0,
        node: source,
    }));

    loop {
        match heap.pop() {
            None => break,
            Some(Reverse(entry)) => {
                let current_dist = *dist.get(&entry.node).unwrap_or(&f64::INFINITY);
                match entry.cost > current_dist {
                    true => {}
                    false => {
                        graph
                            .adjacency
                            .get(&entry.node)
                            .unwrap_or(&vec![])
                            .iter()
                            .for_each(|&(neighbor, weight)| {
                                let new_dist = current_dist + weight;
                                match new_dist <= budget {
                                    true => {
                                        let old_dist =
                                            *dist.get(&neighbor).unwrap_or(&f64::INFINITY);
                                        match new_dist < old_dist {
                                            true => {
                                                dist.insert(neighbor, new_dist);
                                                heap.push(Reverse(OrdF64Entry {
                                                    cost: new_dist,
                                                    node: neighbor,
                                                }));
                                            }
                                            false => {}
                                        }
                                    }
                                    false => {}
                                }
                            });
                    }
                }
            }
        }
    }

    dist.keys().copied().collect()
}

// ============================================================================
// Internal: ordered f64 wrapper for BinaryHeap
// ============================================================================

#[derive(Debug, Clone, PartialEq)]
struct OrdF64Entry {
    cost: f64,
    node: usize,
}

impl Eq for OrdF64Entry {}

impl PartialOrd for OrdF64Entry {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OrdF64Entry {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.cost
            .partial_cmp(&other.cost)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| self.node.cmp(&other.node))
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a simple 3-unit geological map:
    /// [Granite] --contact-- [Sandstone] --contact-- [Basalt]
    fn three_unit_map() -> GeologicalMap {
        let units = vec![
            RockUnit {
                id: 0,
                lithology: "granite".into(),
                permeability: 0.001,
                boundary_vertices: vec![0, 1, 2, 3],
            },
            RockUnit {
                id: 1,
                lithology: "sandstone".into(),
                permeability: 1.0,
                boundary_vertices: vec![2, 3, 4, 5],
            },
            RockUnit {
                id: 2,
                lithology: "basalt".into(),
                permeability: 0.01,
                boundary_vertices: vec![4, 5, 6, 7],
            },
        ];
        let contacts = detect_contacts(&units);
        GeologicalMap { units, contacts }
    }

    #[test]
    fn test_contact_detection() {
        let map = three_unit_map();
        // Granite shares vertices {2,3} with sandstone
        // Sandstone shares vertices {4,5} with basalt
        // Granite does NOT share with basalt
        assert_eq!(map.contacts.len(), 2);
    }

    #[test]
    fn test_dual_graph_structure() {
        let map = three_unit_map();
        let dual = dualize(&map);
        assert_eq!(dual.vertex_count, 3);
        // Each contact creates two directed edges
        assert!(dual.adjacency.get(&0).unwrap().len() == 1); // granite → sandstone
        assert!(dual.adjacency.get(&1).unwrap().len() == 2); // sandstone → granite, basalt
        assert!(dual.adjacency.get(&2).unwrap().len() == 1); // basalt → sandstone
    }

    #[test]
    fn test_l1_geodesic_exists() {
        let map = three_unit_map();
        let dual = dualize(&map);
        let conduit = l1_geodesic(&dual, 0, 2);
        assert!(conduit.is_some());
        let c = conduit.unwrap();
        assert_eq!(*c.path.first().unwrap(), 0);
        assert_eq!(*c.path.last().unwrap(), 2);
        assert!(c.total_resistance > 0.0);
    }

    #[test]
    fn test_l1_geodesic_self() {
        let map = three_unit_map();
        let dual = dualize(&map);
        let conduit = l1_geodesic(&dual, 1, 1);
        assert!(conduit.is_some());
        let c = conduit.unwrap();
        assert_eq!(c.path, vec![1]);
        assert!(c.total_resistance.abs() < 1e-10);
    }

    #[test]
    fn test_l1_norm_matches_total() {
        let map = three_unit_map();
        let dual = dualize(&map);
        let conduit = l1_geodesic(&dual, 0, 2).unwrap();
        let norm = l1_norm(&conduit);
        assert!((norm - conduit.total_resistance).abs() < 1e-10);
    }

    #[test]
    fn test_reachable_within_budget() {
        let map = three_unit_map();
        let dual = dualize(&map);
        // With infinite budget, all nodes reachable
        let all = reachable_within(&dual, 0, f64::INFINITY);
        assert_eq!(all.len(), 3);
        // With zero budget, only source reachable
        let just_source = reachable_within(&dual, 0, 0.0);
        assert_eq!(just_source.len(), 1);
        assert!(just_source.contains(&0));
    }

    #[test]
    fn test_transmissibility_harmonic_mean() {
        let units = vec![
            RockUnit {
                id: 0,
                lithology: "a".into(),
                permeability: 1.0,
                boundary_vertices: vec![0, 1],
            },
            RockUnit {
                id: 1,
                lithology: "b".into(),
                permeability: 1.0,
                boundary_vertices: vec![1, 2],
            },
        ];
        let contacts = detect_contacts(&units);
        assert_eq!(contacts.len(), 1);
        // Harmonic mean of (1, 1) = 1.0, times 1 shared vertex = 1.0
        assert!((contacts[0].transmissibility - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l426_adjacency_topology_gis__adjacency_pathfinder.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__adjacency_pathfinder.rs bytes=13473 sha256=c356d5bddbed40bb804e8f91c4733bfc311297801c7d4cbb75063c6f086c8f4a

use serde::{Deserialize, Serialize};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RockUnit {
    pub id: usize,
    pub lithology: String,
    pub permeability: f64,
    pub boundary_vertices: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GeologicalContact {
    pub unit_a: usize,
    pub unit_b: usize,
    pub shared_boundary: Vec<usize>,
    pub transmissibility: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GeologicalMap {
    pub units: Vec<RockUnit>,
    pub contacts: Vec<GeologicalContact>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DualGraph {
    pub vertex_count: usize,
    pub adjacency: BTreeMap<usize, Vec<(usize, f64)>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HydrothermalConduit {
    pub path: Vec<usize>,
    pub total_resistance: f64,
    pub segment_resistances: Vec<f64>,
}

pub fn detect_contacts(units: &[RockUnit]) -> Vec<GeologicalContact> {
    let n = units.len();
    (0..n)
        .flat_map(|i| {
            (i + 1..n).filter_map(move |j| {
                let boundary_i: BTreeSet<usize> =
                    units[i].boundary_vertices.iter().copied().collect();
                let boundary_j: BTreeSet<usize> =
                    units[j].boundary_vertices.iter().copied().collect();
                let shared: Vec<usize> = boundary_i.intersection(&boundary_j).copied().collect();

                match shared.is_empty() {
                    true => None,
                    false => {
                        let k_i = units[i].permeability;
                        let k_j = units[j].permeability;
                        let transmissibility = match (k_i + k_j).abs() > 1e-15 {
                            true => 2.0 * k_i * k_j / (k_i + k_j) * shared.len() as f64,
                            false => 0.0,
                        };
                        Some(GeologicalContact {
                            unit_a: units[i].id,
                            unit_b: units[j].id,
                            shared_boundary: shared,
                            transmissibility,
                        })
                    }
                }
            })
        })
        .collect()
}

pub fn dualize(map: &GeologicalMap) -> DualGraph {
    let vertex_count = map.units.len();
    let mut adjacency: BTreeMap<usize, Vec<(usize, f64)>> = BTreeMap::new();

    map.units.iter().for_each(|u| {
        adjacency.entry(u.id).or_insert_with(Vec::new);
    });

    map.contacts.iter().for_each(|c| {
        let resistance = match c.transmissibility > 1e-15 {
            true => 1.0 / c.transmissibility,
            false => f64::INFINITY,
        };

        adjacency
            .entry(c.unit_a)
            .or_insert_with(Vec::new)
            .push((c.unit_b, resistance));
        adjacency
            .entry(c.unit_b)
            .or_insert_with(Vec::new)
            .push((c.unit_a, resistance));
    });

    DualGraph {
        vertex_count,
        adjacency,
    }
}

pub fn l1_geodesic(graph: &DualGraph, source: usize, target: usize) -> Option<HydrothermalConduit> {
    let mut dist: BTreeMap<usize, f64> = BTreeMap::new();
    let mut prev: BTreeMap<usize, usize> = BTreeMap::new();
    let mut heap: BinaryHeap<Reverse<OrdF64Entry>> = BinaryHeap::new();

    dist.insert(source, 0.0);
    heap.push(Reverse(OrdF64Entry {
        cost: 0.0,
        node: source,
    }));

    #[allow(clippy::while_let_loop)]
    loop {
        match heap.pop() {
            None => break,
            Some(Reverse(entry)) => {
                match entry.node == target {
                    true => break,
                    false => {}
                }

                let current_dist = *dist.get(&entry.node).unwrap_or(&f64::INFINITY);
                match entry.cost > current_dist {
                    true => {} // stale entry, skip
                    false => {
                        graph
                            .adjacency
                            .get(&entry.node)
                            .unwrap_or(&vec![])
                            .iter()
                            .for_each(|&(neighbor, weight)| {
                                let new_dist = current_dist + weight;
                                let old_dist = *dist.get(&neighbor).unwrap_or(&f64::INFINITY);
                                match new_dist < old_dist {
                                    true => {
                                        dist.insert(neighbor, new_dist);
                                        prev.insert(neighbor, entry.node);
                                        heap.push(Reverse(OrdF64Entry {
                                            cost: new_dist,
                                            node: neighbor,
                                        }));
                                    }
                                    false => {}
                                }
                            });
                    }
                }
            }
        }
    }

    match dist.contains_key(&target) {
        false => None,
        true => {
            let total_resistance = dist[&target];
            match total_resistance.is_infinite() {
                true => None,
                false => {
                    let mut path = vec![target];
                    let mut current = target;
                    #[allow(unused_assignments)]
                    {
                        let mut done = false;
                        while current != source {
                            match prev.get(&current) {
                                Some(&p) => {
                                    path.push(p);
                                    current = p;
                                }
                                None => {
                                    done = true;
                                    break;
                                }
                            }
                        }
                        let _ = done;
                    }
                    path.reverse();

                    let segment_resistances: Vec<f64> = path
                        .windows(2)
                        .filter_map(|w| {
                            let from = w[0];
                            let to = w[1];
                            graph.adjacency.get(&from).and_then(|neighbors| {
                                neighbors.iter().find(|&&(n, _)| n == to).map(|&(_, r)| r)
                            })
                        })
                        .collect();

                    Some(HydrothermalConduit {
                        path,
                        total_resistance,
                        segment_resistances,
                    })
                }
            }
        }
    }
}

pub fn l1_norm(conduit: &HydrothermalConduit) -> f64 {
    conduit
        .segment_resistances
        .iter()
        .fold(0.0, |acc, &r| acc + r)
}

pub fn reachable_within(graph: &DualGraph, source: usize, budget: f64) -> BTreeSet<usize> {
    let mut dist: BTreeMap<usize, f64> = BTreeMap::new();
    let mut heap: BinaryHeap<Reverse<OrdF64Entry>> = BinaryHeap::new();

    dist.insert(source, 0.0);
    heap.push(Reverse(OrdF64Entry {
        cost: 0.0,
        node: source,
    }));

    loop {
        match heap.pop() {
            None => break,
            Some(Reverse(entry)) => {
                let current_dist = *dist.get(&entry.node).unwrap_or(&f64::INFINITY);
                match entry.cost > current_dist {
                    true => {}
                    false => {
                        graph
                            .adjacency
                            .get(&entry.node)
                            .unwrap_or(&vec![])
                            .iter()
                            .for_each(|&(neighbor, weight)| {
                                let new_dist = current_dist + weight;
                                match new_dist <= budget {
                                    true => {
                                        let old_dist =
                                            *dist.get(&neighbor).unwrap_or(&f64::INFINITY);
                                        match new_dist < old_dist {
                                            true => {
                                                dist.insert(neighbor, new_dist);
                                                heap.push(Reverse(OrdF64Entry {
                                                    cost: new_dist,
                                                    node: neighbor,
                                                }));
                                            }
                                            false => {}
                                        }
                                    }
                                    false => {}
                                }
                            });
                    }
                }
            }
        }
    }

    dist.keys().copied().collect()
}

#[derive(Debug, Clone, PartialEq)]
struct OrdF64Entry {
    cost: f64,
    node: usize,
}

impl Eq for OrdF64Entry {}

impl PartialOrd for OrdF64Entry {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OrdF64Entry {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.cost
            .partial_cmp(&other.cost)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| self.node.cmp(&other.node))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn three_unit_map() -> GeologicalMap {
        let units = vec![
            RockUnit {
                id: 0,
                lithology: "granite".into(),
                permeability: 0.001,
                boundary_vertices: vec![0, 1, 2, 3],
            },
            RockUnit {
                id: 1,
                lithology: "sandstone".into(),
                permeability: 1.0,
                boundary_vertices: vec![2, 3, 4, 5],
            },
            RockUnit {
                id: 2,
                lithology: "basalt".into(),
                permeability: 0.01,
                boundary_vertices: vec![4, 5, 6, 7],
            },
        ];
        let contacts = detect_contacts(&units);
        GeologicalMap { units, contacts }
    }

    #[test]
    fn test_contact_detection() {
        let map = three_unit_map();
        assert_eq!(map.contacts.len(), 2);
    }

    #[test]
    fn test_dual_graph_structure() {
        let map = three_unit_map();
        let dual = dualize(&map);
        assert_eq!(dual.vertex_count, 3);
        assert!(dual.adjacency.get(&0).unwrap().len() == 1); // granite → sandstone
        assert!(dual.adjacency.get(&1).unwrap().len() == 2); // sandstone → granite, basalt
        assert!(dual.adjacency.get(&2).unwrap().len() == 1); // basalt → sandstone
    }

    #[test]
    fn test_l1_geodesic_exists() {
        let map = three_unit_map();
        let dual = dualize(&map);
        let conduit = l1_geodesic(&dual, 0, 2);
        assert!(conduit.is_some());
        let c = conduit.unwrap();
        assert_eq!(*c.path.first().unwrap(), 0);
        assert_eq!(*c.path.last().unwrap(), 2);
        assert!(c.total_resistance > 0.0);
    }

    #[test]
    fn test_l1_geodesic_self() {
        let map = three_unit_map();
        let dual = dualize(&map);
        let conduit = l1_geodesic(&dual, 1, 1);
        assert!(conduit.is_some());
        let c = conduit.unwrap();
        assert_eq!(c.path, vec![1]);
        assert!(c.total_resistance.abs() < 1e-10);
    }

    #[test]
    fn test_l1_norm_matches_total() {
        let map = three_unit_map();
        let dual = dualize(&map);
        let conduit = l1_geodesic(&dual, 0, 2).unwrap();
        let norm = l1_norm(&conduit);
        assert!((norm - conduit.total_resistance).abs() < 1e-10);
    }

    #[test]
    fn test_reachable_within_budget() {
        let map = three_unit_map();
        let dual = dualize(&map);
        let all = reachable_within(&dual, 0, f64::INFINITY);
        assert_eq!(all.len(), 3);
        let just_source = reachable_within(&dual, 0, 0.0);
        assert_eq!(just_source.len(), 1);
        assert!(just_source.contains(&0));
    }

    #[test]
    fn test_transmissibility_harmonic_mean() {
        let units = vec![
            RockUnit {
                id: 0,
                lithology: "a".into(),
                permeability: 1.0,
                boundary_vertices: vec![0, 1],
            },
            RockUnit {
                id: 1,
                lithology: "b".into(),
                permeability: 1.0,
                boundary_vertices: vec![1, 2],
            },
        ];
        let contacts = detect_contacts(&units);
        assert_eq!(contacts.len(), 1);
        assert!((contacts[0].transmissibility - 1.0).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__adjacency_pathfinder.rs
