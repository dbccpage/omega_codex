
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
