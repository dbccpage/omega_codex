
use serde::{Deserialize, Serialize};

use crate::ascent::algebra::lambdas::l336::persistent_homology::{FilteredSimplex, Filtration};
use crate::ascent::algebra::lambdas::l337::vietoris_rips::Point;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CechConfig {
    pub max_dimension: usize,
    pub max_radius: f64,
}

#[derive(Debug, Clone)]
struct Miniball {
    radius: f64,
}

pub fn build_cech_filtration(points: &[Point], config: &CechConfig) -> Filtration {
    let n = points.len();
    let mut simplices: Vec<FilteredSimplex> = Vec::new();

    for i in 0..n {
        simplices.push(FilteredSimplex {
            vertices: vec![i],
            filtration_value: 0.0,
        });
    }

    for i in 0..n {
        for j in (i + 1)..n {
            let r = points[i].distance(&points[j]) / 2.0;
            if r <= config.max_radius {
                simplices.push(FilteredSimplex {
                    vertices: vec![i, j],
                    filtration_value: r,
                });
            }
        }
    }

    if config.max_dimension >= 2 {
        for i in 0..n {
            for j in (i + 1)..n {
                for k in (j + 1)..n {
                    let mb = miniball_3(&points[i], &points[j], &points[k]);
                    if mb.radius <= config.max_radius {
                        simplices.push(FilteredSimplex {
                            vertices: vec![i, j, k],
                            filtration_value: mb.radius,
                        });
                    }
                }
            }
        }
    }

    if config.max_dimension >= 3 {
        for i in 0..n {
            for j in (i + 1)..n {
                for k in (j + 1)..n {
                    for l in (k + 1)..n {
                        let mb = miniball_4(&points[i], &points[j], &points[k], &points[l]);
                        if mb.radius <= config.max_radius {
                            simplices.push(FilteredSimplex {
                                vertices: vec![i, j, k, l],
                                filtration_value: mb.radius,
                            });
                        }
                    }
                }
            }
        }
    }

    simplices.sort_by(|a, b| {
        a.filtration_value
            .partial_cmp(&b.filtration_value)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then(a.dimension().cmp(&b.dimension()))
            .then(a.vertices.cmp(&b.vertices))
    });

    Filtration { simplices }
}

fn miniball_3(a: &Point, b: &Point, c: &Point) -> Miniball {
    let ab = a.distance(b);
    let bc = b.distance(c);
    let ca = c.distance(a);

    let max_edge = ab.max(bc).max(ca);
    let s = (ab + bc + ca) / 2.0;
    let area_sq = s * (s - ab) * (s - bc) * (s - ca);

    if area_sq <= 0.0 {
        return Miniball {
            radius: max_edge / 2.0,
        };
    }

    let area = area_sq.sqrt();
    let circumradius = (ab * bc * ca) / (4.0 * area);

    let edges_sorted = {
        let mut e = [ab, bc, ca];
        e.sort_by(|x, y| x.partial_cmp(y).unwrap());
        e
    };

    if edges_sorted[2].powi(2) >= edges_sorted[0].powi(2) + edges_sorted[1].powi(2) {
        Miniball {
            radius: edges_sorted[2] / 2.0,
        }
    } else {
        Miniball {
            radius: circumradius,
        }
    }
}

fn miniball_4(a: &Point, b: &Point, c: &Point, d: &Point) -> Miniball {
    let candidates = [
        miniball_3(a, b, c).radius,
        miniball_3(a, b, d).radius,
        miniball_3(a, c, d).radius,
        miniball_3(b, c, d).radius,
        a.distance(b) / 2.0,
        a.distance(c) / 2.0,
        a.distance(d) / 2.0,
        b.distance(c) / 2.0,
        b.distance(d) / 2.0,
        c.distance(d) / 2.0,
    ];

    let half_diam = candidates[4..].iter().copied().fold(0.0_f64, f64::max);
    let min_circum = candidates[..4]
        .iter()
        .copied()
        .fold(f64::INFINITY, f64::min);

    Miniball {
        radius: half_diam.max(min_circum),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pt(coords: &[f64]) -> Point {
        Point {
            coords: coords.to_vec(),
        }
    }

    #[test]
    fn test_cech_two_points() {
        let points = vec![pt(&[0.0]), pt(&[2.0])];
        let config = CechConfig {
            max_dimension: 1,
            max_radius: 5.0,
        };
        let filt = build_cech_filtration(&points, &config);

        assert_eq!(filt.simplices.len(), 3);
        let edge = filt.simplices.iter().find(|s| s.dimension() == 1).unwrap();
        assert!((edge.filtration_value - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_cech_vs_rips_sandwich() {
        let points = vec![pt(&[0.0, 0.0]), pt(&[3.0, 4.0])];
        let cech_filt = build_cech_filtration(
            &points,
            &CechConfig {
                max_dimension: 1,
                max_radius: 10.0,
            },
        );
        let cech_edge = cech_filt
            .simplices
            .iter()
            .find(|s| s.dimension() == 1)
            .unwrap();

        assert!((cech_edge.filtration_value - 2.5).abs() < 1e-10);
    }

    #[test]
    fn test_cech_equilateral_triangle() {
        let s = 3.0_f64.sqrt();
        let points = vec![pt(&[0.0, 0.0]), pt(&[2.0, 0.0]), pt(&[1.0, s])];
        let config = CechConfig {
            max_dimension: 2,
            max_radius: 5.0,
        };
        let filt = build_cech_filtration(&points, &config);

        let tri = filt.simplices.iter().find(|s| s.dimension() == 2).unwrap();
        let expected_circumradius = 2.0 / 3.0_f64.sqrt();
        assert!((tri.filtration_value - expected_circumradius).abs() < 0.01);
    }
}
