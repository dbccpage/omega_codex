
use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub struct ReggeTriangle {
    pub vertices: [usize; 3],
    pub edge_lengths: [f64; 3],
}

#[derive(Debug, Clone)]
pub struct ReggeDeficit {
    pub vertex: usize,
    pub deficit_angle_rad: f64,
}

#[derive(Debug, Clone)]
pub struct WellLogEntry {
    pub depth: f64,
    pub gamma_ray: f64,
    pub resistivity: f64,
}

#[derive(Debug, Clone)]
pub struct WellLog {
    pub well_id: usize,
    pub entries: Vec<WellLogEntry>,
}

#[derive(Debug, Clone)]
pub struct StratigraphicCorrelation {
    pub well_a: usize,
    pub well_b: usize,
    pub cosine_similarity: f64,
    pub is_compatible: bool,
}

fn triangle_angle_at(edge_lengths: &[f64; 3], vertex_pos: usize) -> f64 {
    let (opp, adj1, adj2) = match vertex_pos {
        0 => (edge_lengths[1], edge_lengths[0], edge_lengths[2]),
        1 => (edge_lengths[2], edge_lengths[0], edge_lengths[1]),
        _ => (edge_lengths[0], edge_lengths[1], edge_lengths[2]),
    };
    let cos_angle = (adj1 * adj1 + adj2 * adj2 - opp * opp) / (2.0 * adj1 * adj2);
    cos_angle.clamp(-1.0, 1.0).acos()
}

pub fn regge_curvature(triangles: &[ReggeTriangle]) -> Vec<ReggeDeficit> {
    let angle_contributions: Vec<(usize, f64)> = triangles
        .iter()
        .flat_map(|t| (0..3).map(move |i| (t.vertices[i], triangle_angle_at(&t.edge_lengths, i))))
        .collect();

    let mut vertex_angles: std::collections::BTreeMap<usize, f64> =
        std::collections::BTreeMap::new();
    angle_contributions.iter().for_each(|&(v, a)| {
        *vertex_angles.entry(v).or_insert(0.0) += a;
    });

    vertex_angles
        .iter()
        .map(|(&vertex, &total_angle)| ReggeDeficit {
            vertex,
            deficit_angle_rad: 2.0 * PI - total_angle,
        })
        .collect()
}

pub fn total_regge_curvature(deficits: &[ReggeDeficit]) -> f64 {
    deficits.iter().map(|d| d.deficit_angle_rad).sum()
}

fn well_log_feature_vector(log: &WellLog) -> Vec<f64> {
    log.entries
        .iter()
        .flat_map(|e| [e.gamma_ray, e.resistivity])
        .collect()
}

fn cosine_similarity(a: &[f64], b: &[f64]) -> f64 {
    let dot: f64 = a.iter().zip(b.iter()).map(|(x, y)| x * y).sum();
    let norm_a: f64 = a.iter().map(|x| x * x).sum::<f64>().sqrt();
    let norm_b: f64 = b.iter().map(|x| x * x).sum::<f64>().sqrt();
    match norm_a * norm_b > 1e-12 {
        true => dot / (norm_a * norm_b),
        false => 0.0,
    }
}

pub fn correlate_wells(
    log_a: &WellLog,
    log_b: &WellLog,
    compatibility_threshold: f64,
) -> StratigraphicCorrelation {
    let va = well_log_feature_vector(log_a);
    let vb = well_log_feature_vector(log_b);
    let sim = cosine_similarity(&va, &vb);

    StratigraphicCorrelation {
        well_a: log_a.well_id,
        well_b: log_b.well_id,
        cosine_similarity: sim,
        is_compatible: sim >= compatibility_threshold,
    }
}

pub fn correlate_all(logs: &[WellLog], threshold: f64) -> Vec<StratigraphicCorrelation> {
    logs.iter()
        .enumerate()
        .flat_map(|(i, a)| {
            logs.iter()
                .skip(i + 1)
                .map(move |b| correlate_wells(a, b, threshold))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_regge_curvature_flat_triangle() {
        let triangles = vec![ReggeTriangle {
            vertices: [0, 1, 2],
            edge_lengths: [1.0, 1.0, 1.0],
        }];
        let deficits = regge_curvature(&triangles);
        assert_eq!(deficits.len(), 3);
        for d in &deficits {
            assert!((d.deficit_angle_rad - (2.0 * PI - PI / 3.0)).abs() < 1e-10);
        }
    }

    #[test]
    fn test_correlate_wells_similar() {
        let log_a = WellLog {
            well_id: 1,
            entries: vec![
                WellLogEntry {
                    depth: 100.0,
                    gamma_ray: 50.0,
                    resistivity: 10.0,
                },
                WellLogEntry {
                    depth: 110.0,
                    gamma_ray: 55.0,
                    resistivity: 12.0,
                },
            ],
        };
        let log_b = WellLog {
            well_id: 2,
            entries: vec![
                WellLogEntry {
                    depth: 100.0,
                    gamma_ray: 52.0,
                    resistivity: 11.0,
                },
                WellLogEntry {
                    depth: 110.0,
                    gamma_ray: 57.0,
                    resistivity: 13.0,
                },
            ],
        };
        let corr = correlate_wells(&log_a, &log_b, 0.9);
        assert!(
            corr.cosine_similarity > 0.99,
            "Similar logs should have high similarity"
        );
        assert!(corr.is_compatible);
    }

    #[test]
    fn test_correlate_wells_dissimilar() {
        let log_a = WellLog {
            well_id: 1,
            entries: vec![WellLogEntry {
                depth: 100.0,
                gamma_ray: 100.0,
                resistivity: 1.0,
            }],
        };
        let log_b = WellLog {
            well_id: 2,
            entries: vec![WellLogEntry {
                depth: 100.0,
                gamma_ray: 1.0,
                resistivity: 100.0,
            }],
        };
        let corr = correlate_wells(&log_a, &log_b, 0.9);
        assert!(
            corr.cosine_similarity < 0.5,
            "Orthogonal logs should have low similarity"
        );
        assert!(!corr.is_compatible);
    }
}
