

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PoincarePoint {
    pub x: f64,
    pub y: f64,
}

impl PoincarePoint {
    pub fn new(x: f64, y: f64) -> Self {
        let r2 = x * x + y * y;
        match r2 < 1.0 {
            true => Self { x, y },
            false => {
                let scale = 0.999 / r2.sqrt();
                Self {
                    x: x * scale,
                    y: y * scale,
                }
            }
        }
    }

    pub fn origin() -> Self {
        Self { x: 0.0, y: 0.0 }
    }

    pub fn norm_sq(&self) -> f64 {
        self.x * self.x + self.y * self.y
    }

    pub fn norm(&self) -> f64 {
        self.norm_sq().sqrt()
    }

    pub fn conformal_factor(&self) -> f64 {
        2.0 / (1.0 - self.norm_sq()).max(1e-15)
    }
}

pub fn poincare_distance(u: &PoincarePoint, v: &PoincarePoint) -> f64 {
    let diff_sq = (u.x - v.x).powi(2) + (u.y - v.y).powi(2);
    let denom = (1.0 - u.norm_sq()).max(1e-15) * (1.0 - v.norm_sq()).max(1e-15);
    let arg = 1.0 + 2.0 * diff_sq / denom;
    (arg + (arg * arg - 1.0).max(0.0).sqrt()).ln()
}

#[derive(Debug, Clone)]
pub struct TaxonomyNode {
    pub label: String,
    pub embedding: PoincarePoint,
    pub children: Vec<usize>,
}

#[derive(Debug, Clone)]
pub struct HyperbolicTaxonomy {
    pub nodes: Vec<TaxonomyNode>,
    pub root: usize,
}

impl HyperbolicTaxonomy {
    pub fn verify_depth_ordering(&self) -> bool {
        self.nodes.iter().enumerate().all(|(i, node)| {
            node.children.iter().all(|&child| {
                self.nodes[i].embedding.norm() <= self.nodes[child].embedding.norm() + 1e-10
            })
        })
    }

    pub fn mean_edge_length(&self) -> f64 {
        let (sum, count) = self
            .nodes
            .iter()
            .flat_map(|node| {
                node.children.iter().map(move |&child| {
                    poincare_distance(&node.embedding, &self.nodes[child].embedding)
                })
            })
            .fold((0.0, 0usize), |(s, c), d| (s + d, c + 1));
        match count > 0 {
            true => sum / count as f64,
            false => 0.0,
        }
    }
}

pub fn mobius_add(u: &PoincarePoint, v: &PoincarePoint) -> PoincarePoint {
    let uv = u.x * v.x + u.y * v.y; // <u,v>
    let u2 = u.norm_sq();
    let v2 = v.norm_sq();

    let num_coeff_u = 1.0 + 2.0 * uv + v2;
    let num_coeff_v = 1.0 - u2;
    let denom = (1.0 + 2.0 * uv + u2 * v2).max(1e-15);

    PoincarePoint::new(
        (num_coeff_u * u.x + num_coeff_v * v.x) / denom,
        (num_coeff_u * u.y + num_coeff_v * v.y) / denom,
    )
}

pub fn exp_map_origin(v: &PoincarePoint) -> PoincarePoint {
    let norm = v.norm();
    match norm < 1e-15 {
        true => PoincarePoint::origin(),
        false => {
            let scale = (norm / 2.0).tanh() / norm;
            PoincarePoint::new(v.x * scale, v.y * scale)
        }
    }
}

pub fn log_map_origin(p: &PoincarePoint) -> PoincarePoint {
    let norm = p.norm();
    match norm < 1e-15 {
        true => PoincarePoint::origin(),
        false => {
            let scale = 2.0 * norm.atanh() / norm;
            PoincarePoint {
                x: p.x * scale,
                y: p.y * scale,
            }
        }
    }
}

pub fn sectional_curvature(p: &PoincarePoint) -> f64 {
    let r2 = p.norm_sq();
    match r2 < 1.0 {
        true => -1.0,
        false => f64::NAN, // Outside the disk
    }
}

pub fn curvature_distortion(embeddings: &[PoincarePoint]) -> f64 {
    let deviations: Vec<f64> = embeddings
        .iter()
        .map(|p| (sectional_curvature(p) - (-1.0)).abs())
        .collect();
    match deviations.is_empty() {
        true => 0.0,
        false => deviations.iter().sum::<f64>() / deviations.len() as f64,
    }
}

#[derive(Debug, Clone)]
pub struct MeaningVector {
    pub label: String,
    pub components: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct MeaningMatrix {
    pub label: String,
    pub rows: usize,
    pub cols: usize,
    pub data: Vec<f64>, // Row-major
}

impl MeaningMatrix {
    pub fn apply(&self, v: &MeaningVector) -> MeaningVector {
        let result = (0..self.rows)
            .map(|i| {
                (0..self.cols)
                    .map(|j| {
                        self.data[i * self.cols + j] * v.components.get(j).copied().unwrap_or(0.0)
                    })
                    .sum()
            })
            .collect();

        MeaningVector {
            label: format!("{}({})", self.label, v.label),
            components: result,
        }
    }
}

pub fn discocat_intransitive(verb: &MeaningMatrix, subject: &MeaningVector) -> MeaningVector {
    verb.apply(subject)
}

pub fn discocat_transitive(
    verb: &MeaningMatrix,
    subject: &MeaningVector,
    object: &MeaningVector,
) -> MeaningVector {
    let vs = verb.apply(subject);
    let vo = verb.apply(object);

    let components = vs
        .components
        .iter()
        .zip(vo.components.iter())
        .map(|(&a, &b)| (a + b) / 2.0)
        .collect();

    MeaningVector {
        label: format!("{} {} {}", subject.label, verb.label, object.label),
        components,
    }
}

pub fn meaning_similarity(a: &MeaningVector, b: &MeaningVector) -> f64 {
    let dot: f64 = a
        .components
        .iter()
        .zip(b.components.iter())
        .map(|(x, y)| x * y)
        .sum();
    let na: f64 = a.components.iter().map(|x| x * x).sum::<f64>().sqrt();
    let nb: f64 = b.components.iter().map(|x| x * x).sum::<f64>().sqrt();
    match na > 1e-15 && nb > 1e-15 {
        true => dot / (na * nb),
        false => 0.0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_poincare_distance_to_self_is_zero() {
        let p = PoincarePoint::new(0.3, 0.4);
        assert!((poincare_distance(&p, &p)).abs() < 1e-10);
    }

    #[test]
    fn test_poincare_distance_symmetric() {
        let u = PoincarePoint::new(0.1, 0.2);
        let v = PoincarePoint::new(-0.3, 0.4);
        assert!(
            (poincare_distance(&u, &v) - poincare_distance(&v, &u)).abs() < 1e-10,
            "Hyperbolic distance must be symmetric"
        );
    }

    #[test]
    fn test_poincare_distance_triangle_inequality() {
        let u = PoincarePoint::new(0.1, 0.0);
        let v = PoincarePoint::new(0.0, 0.3);
        let w = PoincarePoint::new(-0.2, -0.1);

        let duv = poincare_distance(&u, &v);
        let dvw = poincare_distance(&v, &w);
        let duw = poincare_distance(&u, &w);

        assert!(
            duw <= duv + dvw + 1e-10,
            "Triangle inequality must hold: d(u,w) ≤ d(u,v) + d(v,w)"
        );
    }

    #[test]
    fn test_poincare_distance_grows_near_boundary() {
        let origin = PoincarePoint::origin();
        let near = PoincarePoint::new(0.5, 0.0);
        let far = PoincarePoint::new(0.9, 0.0);
        let very_far = PoincarePoint::new(0.99, 0.0);

        let d1 = poincare_distance(&origin, &near);
        let d2 = poincare_distance(&origin, &far);
        let d3 = poincare_distance(&origin, &very_far);

        assert!(d1 < d2, "Distance grows with Euclidean distance");
        assert!(d2 < d3, "Distance grows even faster near boundary");
        assert!(
            d3 > 2.0 * d1,
            "Boundary distances grow faster than linearly"
        );
    }

    #[test]
    fn test_taxonomy_depth_ordering() {
        let taxonomy = HyperbolicTaxonomy {
            nodes: vec![
                TaxonomyNode {
                    label: "entity".into(),
                    embedding: PoincarePoint::new(0.0, 0.0),
                    children: vec![1, 2],
                },
                TaxonomyNode {
                    label: "animal".into(),
                    embedding: PoincarePoint::new(0.3, 0.0),
                    children: vec![],
                },
                TaxonomyNode {
                    label: "plant".into(),
                    embedding: PoincarePoint::new(-0.3, 0.1),
                    children: vec![],
                },
            ],
            root: 0,
        };

        assert!(
            taxonomy.verify_depth_ordering(),
            "Root must be closer to origin than children"
        );
    }

    #[test]
    fn test_mobius_add_identity() {
        let p = PoincarePoint::new(0.3, 0.4);
        let zero = PoincarePoint::origin();
        let result = mobius_add(&p, &zero);
        assert!((result.x - p.x).abs() < 1e-10, "p ⊕ 0 = p");
        assert!((result.y - p.y).abs() < 1e-10, "p ⊕ 0 = p");
    }

    #[test]
    fn test_exp_log_roundtrip() {
        let v = PoincarePoint { x: 0.5, y: 0.3 }; // tangent vector
        let p = exp_map_origin(&v);
        let v_back = log_map_origin(&p);
        assert!(
            (v.x - v_back.x).abs() < 1e-10 && (v.y - v_back.y).abs() < 1e-10,
            "log ∘ exp = id at origin"
        );
    }

    #[test]
    fn test_poincare_constant_curvature() {
        let points = [
            PoincarePoint::new(0.0, 0.0),
            PoincarePoint::new(0.5, 0.3),
            PoincarePoint::new(-0.2, 0.7),
            PoincarePoint::new(0.9, 0.0),
        ];
        let distortion = curvature_distortion(&points);
        assert!(
            distortion < 1e-10,
            "Poincaré disk has constant curvature K = -1, distortion = {}",
            distortion
        );
    }

    #[test]
    fn test_sectional_curvature_minus_one() {
        let p = PoincarePoint::new(0.3, 0.4);
        assert!(
            (sectional_curvature(&p) - (-1.0)).abs() < 1e-10,
            "K = -1 at every interior point"
        );
    }

    #[test]
    fn test_discocat_intransitive() {
        let cat = MeaningVector {
            label: "cat".into(),
            components: vec![1.0, 0.0, 0.5],
        };
        let runs = MeaningMatrix {
            label: "runs".into(),
            rows: 3,
            cols: 3,
            data: vec![1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.5],
        };
        let result = discocat_intransitive(&runs, &cat);
        assert_eq!(result.components.len(), 3);
        assert!((result.components[0] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_discocat_transitive_similarity() {
        let cat = MeaningVector {
            label: "cat".into(),
            components: vec![1.0, 0.0],
        };
        let mouse = MeaningVector {
            label: "mouse".into(),
            components: vec![0.8, 0.2],
        };
        let chases = MeaningMatrix {
            label: "chases".into(),
            rows: 2,
            cols: 2,
            data: vec![0.5, 0.5, 0.0, 1.0],
        };

        let s1 = discocat_transitive(&chases, &cat, &mouse);
        let s2 = discocat_transitive(&chases, &mouse, &cat);

        let sim = meaning_similarity(&s1, &s2);
        assert!(sim > 0.5, "Similar sentences should have high similarity");
        assert!(sim < 1.0 - 1e-10, "Different argument orders should differ");
    }

    #[test]
    fn test_meaning_similarity_bounds() {
        let a = MeaningVector {
            label: "a".into(),
            components: vec![1.0, 0.0],
        };
        let b = MeaningVector {
            label: "b".into(),
            components: vec![0.0, 1.0],
        };
        let c = MeaningVector {
            label: "c".into(),
            components: vec![1.0, 0.0],
        };

        assert!((meaning_similarity(&a, &b)).abs() < 1e-10, "Orthogonal = 0");
        assert!(
            (meaning_similarity(&a, &c) - 1.0).abs() < 1e-10,
            "Parallel = 1"
        );
    }
}
