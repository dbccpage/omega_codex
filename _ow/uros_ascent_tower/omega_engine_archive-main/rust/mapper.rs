// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l339__mapper.rs bytes=11163 sha256=4c956615e3fa69b97a2b9b06d4f3d3d441ec8b9449928db19034102fef589c3f
//! # L339 — Mapper Algorithm
//!
//! **Operator:** `(X, f, cover, cluster) → nerve graph`
//!
//! The Mapper algorithm (Carlsson–Mémoli–Singh, 2007) constructs a
//! combinatorial summary of a high-dimensional dataset X by:
//!
//! 1. Apply a lens function f: X → ℝ (or ℝᵈ)
//! 2. Pull back a covering of the codomain to get overlapping subsets of X
//! 3. Cluster within each pullback set
//! 4. Take the nerve of the resulting cover
//!
//! ```text
//! Mapper(X, f, U, δ) = N( { cluster(f⁻¹(Uᵢ), δ) } )
//! ```
//!
//! ## Tower bridges
//! ```text
//! down → L337 (Vietoris-Rips — can use as clustering substrate)
//!        L003 (Comparison — distance/metric for clustering)
//! up   → L340 (Reeb Graph — Mapper converges to Reeb as cover refines)
//!        L350 (Atlas Nerve — nerve construction)
//! ```

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

// ============================================================================
// Types
// ============================================================================

/// A data point in the Mapper pipeline.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DataPoint {
    /// Unique identifier.
    pub id: usize,
    /// Feature vector.
    pub features: Vec<f64>,
    /// Lens (filter) value computed by the lens function.
    pub lens_value: f64,
}

/// An interval in the covering of the lens range.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoverInterval {
    pub lower: f64,
    pub upper: f64,
}

impl CoverInterval {
    pub fn contains(&self, x: f64) -> bool {
        x >= self.lower && x <= self.upper
    }

    pub fn midpoint(&self) -> f64 {
        (self.lower + self.upper) / 2.0
    }
}

/// A node in the Mapper graph, representing a cluster within a pullback set.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MapperNode {
    /// Unique node ID.
    pub id: usize,
    /// The cover interval this node belongs to.
    pub interval_index: usize,
    /// The data point IDs in this cluster.
    pub members: Vec<usize>,
    /// Average lens value of members.
    pub avg_lens: f64,
}

/// An edge in the Mapper graph, connecting nodes with shared data points.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MapperEdge {
    pub source: usize,
    pub target: usize,
    /// Number of shared data points.
    pub weight: usize,
}

/// The Mapper graph output.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MapperGraph {
    pub nodes: Vec<MapperNode>,
    pub edges: Vec<MapperEdge>,
}

/// Configuration for the Mapper algorithm.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MapperConfig {
    /// Number of intervals in the covering.
    pub num_intervals: usize,
    /// Overlap fraction ∈ (0, 1). Typical: 0.3–0.5.
    pub overlap_fraction: f64,
    /// Distance threshold for single-linkage clustering.
    pub cluster_threshold: f64,
}

// ============================================================================
// Operator
// ============================================================================

/// Run the Mapper algorithm.
///
/// This is the core SEARCH operator:
/// ```text
/// mapper: (Vec<DataPoint>, MapperConfig) → MapperGraph
/// ```
pub fn compute_mapper(data: &[DataPoint], config: &MapperConfig) -> MapperGraph {
    if data.is_empty() || config.num_intervals == 0 {
        return MapperGraph {
            nodes: vec![],
            edges: vec![],
        };
    }

    // Step 1: Determine the covering of the lens range
    let min_lens = data
        .iter()
        .map(|p| p.lens_value)
        .fold(f64::INFINITY, f64::min);
    let max_lens = data
        .iter()
        .map(|p| p.lens_value)
        .fold(f64::NEG_INFINITY, f64::max);

    let range = max_lens - min_lens;
    if range < 1e-15 {
        // All points have the same lens value — single node
        let node = MapperNode {
            id: 0,
            interval_index: 0,
            members: data.iter().map(|p| p.id).collect(),
            avg_lens: min_lens,
        };
        return MapperGraph {
            nodes: vec![node],
            edges: vec![],
        };
    }

    let intervals = build_cover(
        min_lens,
        max_lens,
        config.num_intervals,
        config.overlap_fraction,
    );

    // Step 2: Pullback and cluster
    let mut all_nodes: Vec<MapperNode> = Vec::new();
    let mut node_id = 0;

    // Map: data point id → set of nodes containing it
    let mut point_to_nodes: HashMap<usize, Vec<usize>> = HashMap::new();

    for (interval_idx, interval) in intervals.iter().enumerate() {
        // Points in this pullback
        let pullback: Vec<&DataPoint> = data
            .iter()
            .filter(|p| interval.contains(p.lens_value))
            .collect();

        if pullback.is_empty() {
            continue;
        }

        // Single-linkage clustering within the pullback
        let clusters = single_linkage_cluster(&pullback, config.cluster_threshold);

        for cluster in clusters {
            let members: Vec<usize> = cluster.iter().map(|p| p.id).collect();
            let avg_lens = cluster.iter().map(|p| p.lens_value).sum::<f64>() / cluster.len() as f64;

            let node = MapperNode {
                id: node_id,
                interval_index: interval_idx,
                members: members.clone(),
                avg_lens,
            };

            for &m in &members {
                point_to_nodes.entry(m).or_default().push(node_id);
            }

            all_nodes.push(node);
            node_id += 1;
        }
    }

    // Step 3: Build nerve (edges from shared membership)
    let mut edge_set: HashSet<(usize, usize)> = HashSet::new();
    let mut edges: Vec<MapperEdge> = Vec::new();

    for nodes in point_to_nodes.values() {
        for i in 0..nodes.len() {
            for j in (i + 1)..nodes.len() {
                let (a, b) = if nodes[i] < nodes[j] {
                    (nodes[i], nodes[j])
                } else {
                    (nodes[j], nodes[i])
                };
                if edge_set.insert((a, b)) {
                    // Count shared members
                    let shared = count_shared(&all_nodes[a].members, &all_nodes[b].members);
                    if shared > 0 {
                        edges.push(MapperEdge {
                            source: a,
                            target: b,
                            weight: shared,
                        });
                    }
                }
            }
        }
    }

    MapperGraph {
        nodes: all_nodes,
        edges,
    }
}

/// Build overlapping cover intervals.
fn build_cover(min_val: f64, max_val: f64, n: usize, overlap: f64) -> Vec<CoverInterval> {
    let range = max_val - min_val;
    let step = range / n as f64;
    let extension = step * overlap;

    (0..n)
        .map(|i| {
            let base_lower = min_val + i as f64 * step;
            let base_upper = base_lower + step;
            CoverInterval {
                lower: (base_lower - extension).max(min_val),
                upper: (base_upper + extension).min(max_val),
            }
        })
        .collect()
}

/// Simple single-linkage clustering using distance threshold.
fn single_linkage_cluster<'a>(points: &[&'a DataPoint], threshold: f64) -> Vec<Vec<&'a DataPoint>> {
    let n = points.len();
    let mut parent: Vec<usize> = (0..n).collect();

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    fn union(parent: &mut [usize], x: usize, y: usize) {
        let rx = find(parent, x);
        let ry = find(parent, y);
        if rx != ry {
            parent[rx] = ry;
        }
    }

    for i in 0..n {
        for j in (i + 1)..n {
            let dist = euclidean_dist(&points[i].features, &points[j].features);
            if dist <= threshold {
                union(&mut parent, i, j);
            }
        }
    }

    let mut clusters: HashMap<usize, Vec<&'a DataPoint>> = HashMap::new();
    for i in 0..n {
        let root = find(&mut parent, i);
        clusters.entry(root).or_default().push(points[i]);
    }

    clusters.into_values().collect()
}

fn euclidean_dist(a: &[f64], b: &[f64]) -> f64 {
    a.iter()
        .zip(b.iter())
        .map(|(x, y)| (x - y).powi(2))
        .sum::<f64>()
        .sqrt()
}

fn count_shared(a: &[usize], b: &[usize]) -> usize {
    let set_b: HashSet<usize> = b.iter().copied().collect();
    a.iter().filter(|x| set_b.contains(x)).count()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn make_data(id: usize, features: &[f64], lens: f64) -> DataPoint {
        DataPoint {
            id,
            features: features.to_vec(),
            lens_value: lens,
        }
    }

    #[test]
    fn test_mapper_basic() {
        // Two clusters separated in lens space
        let data = vec![
            make_data(0, &[0.0, 0.0], 0.0),
            make_data(1, &[0.1, 0.0], 0.1),
            make_data(2, &[0.2, 0.0], 0.2),
            make_data(3, &[5.0, 0.0], 0.8),
            make_data(4, &[5.1, 0.0], 0.9),
            make_data(5, &[5.2, 0.0], 1.0),
        ];
        let config = MapperConfig {
            num_intervals: 3,
            overlap_fraction: 0.3,
            cluster_threshold: 1.0,
        };
        let graph = compute_mapper(&data, &config);
        // Should have at least 2 nodes (two clusters)
        assert!(graph.nodes.len() >= 2);
    }

    #[test]
    fn test_mapper_empty() {
        let graph = compute_mapper(
            &[],
            &MapperConfig {
                num_intervals: 5,
                overlap_fraction: 0.3,
                cluster_threshold: 1.0,
            },
        );
        assert!(graph.nodes.is_empty());
        assert!(graph.edges.is_empty());
    }

    #[test]
    fn test_cover_intervals_overlap() {
        let intervals = build_cover(0.0, 10.0, 3, 0.3);
        assert_eq!(intervals.len(), 3);
        // Adjacent intervals should overlap
        assert!(intervals[0].upper > intervals[1].lower);
        assert!(intervals[1].upper > intervals[2].lower);
    }

    #[test]
    fn test_single_point() {
        let data = vec![make_data(0, &[1.0], 0.5)];
        let config = MapperConfig {
            num_intervals: 2,
            overlap_fraction: 0.3,
            cluster_threshold: 1.0,
        };
        let graph = compute_mapper(&data, &config);
        assert!(!graph.nodes.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l339__mapper.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__mapper.rs bytes=8143 sha256=15ce7bf4fc858353ab33dd7bc33871995327cd14d2cce7b14b52c20aa0e87311

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DataPoint {
    pub id: usize,
    pub features: Vec<f64>,
    pub lens_value: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoverInterval {
    pub lower: f64,
    pub upper: f64,
}

impl CoverInterval {
    pub fn contains(&self, x: f64) -> bool {
        x >= self.lower && x <= self.upper
    }

    pub fn midpoint(&self) -> f64 {
        (self.lower + self.upper) / 2.0
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MapperNode {
    pub id: usize,
    pub interval_index: usize,
    pub members: Vec<usize>,
    pub avg_lens: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MapperEdge {
    pub source: usize,
    pub target: usize,
    pub weight: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MapperGraph {
    pub nodes: Vec<MapperNode>,
    pub edges: Vec<MapperEdge>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MapperConfig {
    pub num_intervals: usize,
    pub overlap_fraction: f64,
    pub cluster_threshold: f64,
}

pub fn compute_mapper(data: &[DataPoint], config: &MapperConfig) -> MapperGraph {
    if data.is_empty() || config.num_intervals == 0 {
        return MapperGraph {
            nodes: vec![],
            edges: vec![],
        };
    }

    let min_lens = data
        .iter()
        .map(|p| p.lens_value)
        .fold(f64::INFINITY, f64::min);
    let max_lens = data
        .iter()
        .map(|p| p.lens_value)
        .fold(f64::NEG_INFINITY, f64::max);

    let range = max_lens - min_lens;
    if range < 1e-15 {
        let node = MapperNode {
            id: 0,
            interval_index: 0,
            members: data.iter().map(|p| p.id).collect(),
            avg_lens: min_lens,
        };
        return MapperGraph {
            nodes: vec![node],
            edges: vec![],
        };
    }

    let intervals = build_cover(
        min_lens,
        max_lens,
        config.num_intervals,
        config.overlap_fraction,
    );

    let mut all_nodes: Vec<MapperNode> = Vec::new();
    let mut node_id = 0;

    let mut point_to_nodes: HashMap<usize, Vec<usize>> = HashMap::new();

    for (interval_idx, interval) in intervals.iter().enumerate() {
        let pullback: Vec<&DataPoint> = data
            .iter()
            .filter(|p| interval.contains(p.lens_value))
            .collect();

        if pullback.is_empty() {
            continue;
        }

        let clusters = single_linkage_cluster(&pullback, config.cluster_threshold);

        for cluster in clusters {
            let members: Vec<usize> = cluster.iter().map(|p| p.id).collect();
            let avg_lens = cluster.iter().map(|p| p.lens_value).sum::<f64>() / cluster.len() as f64;

            let node = MapperNode {
                id: node_id,
                interval_index: interval_idx,
                members: members.clone(),
                avg_lens,
            };

            for &m in &members {
                point_to_nodes.entry(m).or_default().push(node_id);
            }

            all_nodes.push(node);
            node_id += 1;
        }
    }

    let mut edge_set: HashSet<(usize, usize)> = HashSet::new();
    let mut edges: Vec<MapperEdge> = Vec::new();

    for nodes in point_to_nodes.values() {
        for i in 0..nodes.len() {
            for j in (i + 1)..nodes.len() {
                let (a, b) = if nodes[i] < nodes[j] {
                    (nodes[i], nodes[j])
                } else {
                    (nodes[j], nodes[i])
                };
                if edge_set.insert((a, b)) {
                    let shared = count_shared(&all_nodes[a].members, &all_nodes[b].members);
                    if shared > 0 {
                        edges.push(MapperEdge {
                            source: a,
                            target: b,
                            weight: shared,
                        });
                    }
                }
            }
        }
    }

    MapperGraph {
        nodes: all_nodes,
        edges,
    }
}

fn build_cover(min_val: f64, max_val: f64, n: usize, overlap: f64) -> Vec<CoverInterval> {
    let range = max_val - min_val;
    let step = range / n as f64;
    let extension = step * overlap;

    (0..n)
        .map(|i| {
            let base_lower = min_val + i as f64 * step;
            let base_upper = base_lower + step;
            CoverInterval {
                lower: (base_lower - extension).max(min_val),
                upper: (base_upper + extension).min(max_val),
            }
        })
        .collect()
}

fn single_linkage_cluster<'a>(points: &[&'a DataPoint], threshold: f64) -> Vec<Vec<&'a DataPoint>> {
    let n = points.len();
    let mut parent: Vec<usize> = (0..n).collect();

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    fn union(parent: &mut [usize], x: usize, y: usize) {
        let rx = find(parent, x);
        let ry = find(parent, y);
        if rx != ry {
            parent[rx] = ry;
        }
    }

    for i in 0..n {
        for j in (i + 1)..n {
            let dist = euclidean_dist(&points[i].features, &points[j].features);
            if dist <= threshold {
                union(&mut parent, i, j);
            }
        }
    }

    let mut clusters: HashMap<usize, Vec<&'a DataPoint>> = HashMap::new();
    for i in 0..n {
        let root = find(&mut parent, i);
        clusters.entry(root).or_default().push(points[i]);
    }

    clusters.into_values().collect()
}

fn euclidean_dist(a: &[f64], b: &[f64]) -> f64 {
    a.iter()
        .zip(b.iter())
        .map(|(x, y)| (x - y).powi(2))
        .sum::<f64>()
        .sqrt()
}

fn count_shared(a: &[usize], b: &[usize]) -> usize {
    let set_b: HashSet<usize> = b.iter().copied().collect();
    a.iter().filter(|x| set_b.contains(x)).count()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_data(id: usize, features: &[f64], lens: f64) -> DataPoint {
        DataPoint {
            id,
            features: features.to_vec(),
            lens_value: lens,
        }
    }

    #[test]
    fn test_mapper_basic() {
        let data = vec![
            make_data(0, &[0.0, 0.0], 0.0),
            make_data(1, &[0.1, 0.0], 0.1),
            make_data(2, &[0.2, 0.0], 0.2),
            make_data(3, &[5.0, 0.0], 0.8),
            make_data(4, &[5.1, 0.0], 0.9),
            make_data(5, &[5.2, 0.0], 1.0),
        ];
        let config = MapperConfig {
            num_intervals: 3,
            overlap_fraction: 0.3,
            cluster_threshold: 1.0,
        };
        let graph = compute_mapper(&data, &config);
        assert!(graph.nodes.len() >= 2);
    }

    #[test]
    fn test_mapper_empty() {
        let graph = compute_mapper(
            &[],
            &MapperConfig {
                num_intervals: 5,
                overlap_fraction: 0.3,
                cluster_threshold: 1.0,
            },
        );
        assert!(graph.nodes.is_empty());
        assert!(graph.edges.is_empty());
    }

    #[test]
    fn test_cover_intervals_overlap() {
        let intervals = build_cover(0.0, 10.0, 3, 0.3);
        assert_eq!(intervals.len(), 3);
        assert!(intervals[0].upper > intervals[1].lower);
        assert!(intervals[1].upper > intervals[2].lower);
    }

    #[test]
    fn test_single_point() {
        let data = vec![make_data(0, &[1.0], 0.5)];
        let config = MapperConfig {
            num_intervals: 2,
            overlap_fraction: 0.3,
            cluster_threshold: 1.0,
        };
        let graph = compute_mapper(&data, &config);
        assert!(!graph.nodes.is_empty());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__mapper.rs
