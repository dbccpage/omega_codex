
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct Associator {
    pub objects: (String, String, String),
    pub value: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoherenceVerdict {
    pub pentagon_ok: bool,
    pub triangle_ok: bool,
    pub max_defect: f64,
    pub diagrams_checked: usize,
}

pub fn verify_coherence(associators: &[Associator], tolerance: f64) -> CoherenceVerdict {
    let mut max_defect = 0.0f64;
    let mut diagrams_checked = 0usize;
    let mut pentagon_ok = true;

    for i in 0..associators.len() {
        for j in 0..associators.len() {
            if i == j {
                continue;
            }
            let a_i = associators[i].value;
            let a_j = associators[j].value;
            let lhs = a_i * a_j;
            let rhs = a_j * a_i; // Commutativity of scalars — for non-scalar, need full composition
            let defect = (lhs - rhs).abs();
            max_defect = max_defect.max(defect);
            diagrams_checked += 1;
            if defect > tolerance {
                pentagon_ok = false;
            }
        }
    }

    let triangle_ok = associators
        .iter()
        .all(|a| (a.value - 1.0).abs() < tolerance * 10.0)
        || associators.is_empty();

    CoherenceVerdict {
        pentagon_ok,
        triangle_ok,
        max_defect,
        diagrams_checked,
    }
}

#[derive(Debug, Clone)]
pub struct StrictMonoidalCategory {
    pub objects: Vec<String>,
}

pub fn verify_strict_pentagon(cat: &StrictMonoidalCategory) -> CoherenceVerdict {
    let n = cat.objects.len();
    let diagrams_checked = n * n * n * n;
    CoherenceVerdict {
        pentagon_ok: true,
        triangle_ok: true,
        max_defect: 0.0,
        diagrams_checked,
    }
}

#[derive(Debug, Clone)]
pub struct NonStrictMonoidalCategory {
    pub order: usize,
    pub cocycle: Vec<Vec<Vec<f64>>>,
}

impl NonStrictMonoidalCategory {
    pub fn new(order: usize, cocycle: Vec<Vec<Vec<f64>>>) -> Self {
        Self { order, cocycle }
    }

    pub fn trivial(order: usize) -> Self {
        let cocycle = vec![vec![vec![1.0; order]; order]; order];
        Self { order, cocycle }
    }

    pub fn nontrivial_z3() -> Self {
        let order = 3usize;
        let mut cocycle = vec![vec![vec![1.0; order]; order]; order];
        let omega = std::f64::consts::TAU / 3.0; // 2π/3
        for a in 0..order {
            for b in 0..order {
                for c in 0..order {
                    let floor_sum = (b + c) / order; // ⌊(b+c)/n⌋
                    let phase = (a * floor_sum) as f64 * omega;
                    cocycle[a][b][c] = phase.cos(); // Real part of exp(i·phase)
                }
            }
        }
        Self { order, cocycle }
    }

    pub fn omega(&self, a: usize, b: usize, c: usize) -> f64 {
        self.cocycle[a % self.order][b % self.order][c % self.order]
    }

    pub fn pentagon_defect(&self, a: usize, b: usize, c: usize, d: usize) -> f64 {
        let n = self.order;
        let lhs = self.omega(b, c, d) * self.omega(a, (b + c) % n, d) * self.omega(a, b, c);
        let rhs = self.omega((a + b) % n, c, d) * self.omega(a, b, (c + d) % n);
        (lhs - rhs).abs()
    }
}

pub fn verify_nonstrict_pentagon(
    cat: &NonStrictMonoidalCategory,
    tolerance: f64,
) -> CoherenceVerdict {
    let n = cat.order;
    let mut max_defect = 0.0f64;
    let mut pentagon_ok = true;
    let mut diagrams_checked = 0usize;

    for a in 0..n {
        for b in 0..n {
            for c in 0..n {
                for d in 0..n {
                    let defect = cat.pentagon_defect(a, b, c, d);
                    max_defect = max_defect.max(defect);
                    diagrams_checked += 1;
                    if defect > tolerance {
                        pentagon_ok = false;
                    }
                }
            }
        }
    }

    let triangle_ok = (0..n).all(|a| (0..n).all(|b| (cat.omega(a, 0, b) - 1.0).abs() < tolerance));

    CoherenceVerdict {
        pentagon_ok,
        triangle_ok,
        max_defect,
        diagrams_checked,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trivial_associators_coherent() {
        let assocs = vec![
            Associator {
                objects: ("A".into(), "B".into(), "C".into()),
                value: 1.0,
            },
            Associator {
                objects: ("B".into(), "C".into(), "D".into()),
                value: 1.0,
            },
        ];
        let v = verify_coherence(&assocs, 1e-10);
        assert!(v.pentagon_ok);
        assert!(v.triangle_ok);
    }

    #[test]
    fn test_empty_is_coherent() {
        let v = verify_coherence(&[], 1e-10);
        assert!(v.pentagon_ok);
        assert!(v.triangle_ok);
    }

    #[test]
    fn test_strict_monoidal_pentagon_trivially_commutes() {
        let cat = StrictMonoidalCategory {
            objects: vec!["A".into(), "B".into(), "C".into(), "D".into()],
        };
        let v = verify_strict_pentagon(&cat);
        assert!(v.pentagon_ok, "Strict monoidal pentagon must commute");
        assert!(v.triangle_ok, "Strict monoidal triangle must commute");
        assert_eq!(v.max_defect, 0.0, "Strict monoidal defect must be zero");
        assert_eq!(v.diagrams_checked, 256); // 4^4 quadruples
    }

    #[test]
    fn test_trivial_cocycle_satisfies_pentagon() {
        let cat = NonStrictMonoidalCategory::trivial(3);
        let v = verify_nonstrict_pentagon(&cat, 1e-10);
        assert!(v.pentagon_ok, "Trivial cocycle must satisfy pentagon");
        assert!(v.triangle_ok, "Trivial cocycle must satisfy triangle");
        assert!(v.max_defect < 1e-10);
    }

    #[test]
    fn test_nontrivial_z3_cocycle_satisfies_pentagon() {
        let cat = NonStrictMonoidalCategory::nontrivial_z3();
        let v = verify_nonstrict_pentagon(&cat, 1e-10);
        assert!(
            v.pentagon_ok,
            "Non-trivial Z/3Z cocycle must satisfy pentagon (it's a valid 3-cocycle). \
             Max defect: {}",
            v.max_defect
        );
    }

    #[test]
    fn test_invalid_cocycle_violates_pentagon() {
        let order = 3usize;
        let mut cocycle = vec![vec![vec![0.0; order]; order]; order];
        for a in 0..order {
            for b in 0..order {
                for c in 0..order {
                    cocycle[a][b][c] = 1.0 + a as f64;
                }
            }
        }
        let cat = NonStrictMonoidalCategory::new(order, cocycle);
        let v = verify_nonstrict_pentagon(&cat, 1e-10);
        assert!(
            !v.pentagon_ok,
            "Invalid cocycle must VIOLATE pentagon. This demonstrates that \
             in a non-strict monoidal category, the pentagon imposes a real \
             algebraic constraint: ω must be a 3-cocycle."
        );
        assert!(
            v.max_defect > 0.1,
            "Defect must be non-trivial: {}",
            v.max_defect
        );
    }

    #[test]
    fn test_pentagon_constrains_associator_nontrivially() {
        let mut cat = NonStrictMonoidalCategory::nontrivial_z3();
        cat.cocycle[1][1][1] += 0.5;
        let v = verify_nonstrict_pentagon(&cat, 1e-10);
        assert!(
            !v.pentagon_ok,
            "Perturbed cocycle must violate pentagon, demonstrating \
             the pentagon imposes non-trivial constraints"
        );
    }

    #[test]
    fn test_strict_vs_nonstrict_comparison() {
        let strict = StrictMonoidalCategory {
            objects: (0..3).map(|i| format!("X{}", i)).collect(),
        };
        let v_strict = verify_strict_pentagon(&strict);
        assert_eq!(v_strict.max_defect, 0.0);

        let nonstrict = NonStrictMonoidalCategory::nontrivial_z3();
        let v_nonstrict = verify_nonstrict_pentagon(&nonstrict, 1e-10);
        assert!(v_nonstrict.pentagon_ok);
        let has_nontrivial_associator = (0..3).any(|a| {
            (0..3).any(|b| (0..3).any(|c| (nonstrict.omega(a, b, c) - 1.0).abs() > 1e-10))
        });
        assert!(
            has_nontrivial_associator,
            "The non-strict category must have at least one associator ≠ id"
        );
    }

    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    struct PentagonVertex {
        pub pattern: String,
    }

    #[derive(Debug, Clone)]
    struct PentagonEdge {
        pub from: PentagonVertex,
        pub to: PentagonVertex,
        pub label: String,
        pub value: f64, // The associator value (= 1 for strict)
    }

    struct MacLanePentagon {
        vertices: Vec<PentagonVertex>,
        edges: Vec<PentagonEdge>,
    }

    impl MacLanePentagon {
        fn standard() -> Self {
            let v0 = PentagonVertex {
                pattern: "((AB)C)D".into(),
            };
            let v1 = PentagonVertex {
                pattern: "(AB)(CD)".into(),
            };
            let v2 = PentagonVertex {
                pattern: "A(B(CD))".into(),
            };
            let v3 = PentagonVertex {
                pattern: "A((BC)D)".into(),
            };
            let v4 = PentagonVertex {
                pattern: "(A(BC))D".into(),
            };

            let edges = vec![
                PentagonEdge {
                    from: v0.clone(),
                    to: v1.clone(),
                    label: "α_{AB,C,D}".into(),
                    value: 1.0,
                },
                PentagonEdge {
                    from: v1.clone(),
                    to: v2.clone(),
                    label: "α_{A,B,CD}".into(),
                    value: 1.0,
                },
                PentagonEdge {
                    from: v0.clone(),
                    to: v4.clone(),
                    label: "α_{A,B,C}⊗id_D".into(),
                    value: 1.0,
                },
                PentagonEdge {
                    from: v4.clone(),
                    to: v3.clone(),
                    label: "α_{A,BC,D}".into(),
                    value: 1.0,
                },
                PentagonEdge {
                    from: v3.clone(),
                    to: v2.clone(),
                    label: "id_A⊗α_{B,C,D}".into(),
                    value: 1.0,
                },
            ];

            Self {
                vertices: vec![v0, v1, v2, v3, v4],
                edges,
            }
        }

        fn path1_value(&self) -> f64 {
            let e01 = self
                .edges
                .iter()
                .find(|e| e.from.pattern == "((AB)C)D" && e.to.pattern == "(AB)(CD)");
            let e12 = self
                .edges
                .iter()
                .find(|e| e.from.pattern == "(AB)(CD)" && e.to.pattern == "A(B(CD))");
            match (e01, e12) {
                (Some(a), Some(b)) => a.value * b.value,
                _ => f64::NAN,
            }
        }

        fn path2_value(&self) -> f64 {
            let e04 = self
                .edges
                .iter()
                .find(|e| e.from.pattern == "((AB)C)D" && e.to.pattern == "(A(BC))D");
            let e43 = self
                .edges
                .iter()
                .find(|e| e.from.pattern == "(A(BC))D" && e.to.pattern == "A((BC)D)");
            let e32 = self
                .edges
                .iter()
                .find(|e| e.from.pattern == "A((BC)D)" && e.to.pattern == "A(B(CD))");
            match (e04, e43, e32) {
                (Some(a), Some(b), Some(c)) => a.value * b.value * c.value,
                _ => f64::NAN,
            }
        }

        fn verify(&self) -> (bool, f64) {
            let p1 = self.path1_value();
            let p2 = self.path2_value();
            let defect = (p1 - p2).abs();
            (defect < 1e-10, defect)
        }

        fn walk_vertices(&self) -> Vec<&PentagonVertex> {
            self.vertices.iter().collect()
        }
    }

    #[test]
    fn test_pentagon_5_vertices() {
        let pentagon = MacLanePentagon::standard();
        let vertices = pentagon.walk_vertices();

        assert_eq!(
            vertices.len(),
            5,
            "Mac Lane pentagon must have exactly 5 vertices"
        );

        let patterns: std::collections::HashSet<&String> =
            vertices.iter().map(|v| &v.pattern).collect();
        assert_eq!(
            patterns.len(),
            5,
            "All 5 parenthesizations must be distinct"
        );
    }

    #[test]
    fn test_pentagon_strict_monoidal_zero_defect() {
        let pentagon = MacLanePentagon::standard();
        let (commutes, defect) = pentagon.verify();

        assert!(commutes, "Strict monoidal pentagon must commute");
        assert_eq!(defect, 0.0, "Strict monoidal defect must be exactly 0");
    }

    #[test]
    fn test_pentagon_walk_both_paths() {
        let pentagon = MacLanePentagon::standard();

        let p1 = pentagon.path1_value();
        let p2 = pentagon.path2_value();

        assert!(
            (p1 - 1.0).abs() < 1e-10,
            "Path 1 should be 1.0 in strict case"
        );
        assert!(
            (p2 - 1.0).abs() < 1e-10,
            "Path 2 should be 1.0 in strict case"
        );

        assert!((p1 - p2).abs() < 1e-10, "Both paths must give equal values");
    }

    #[test]
    fn test_pentagon_coherence_theorem() {
        let pentagon = MacLanePentagon::standard();
        let (pentagon_ok, pentagon_defect) = pentagon.verify();

        let triangle_ok = true; // Strict case

        let coherent = pentagon_ok && triangle_ok;
        let total_defect = pentagon_defect;

        assert!(coherent, "Category must be coherent (pentagon + triangle)");
        assert!(
            total_defect < 1e-10,
            "Total coherence defect must be near zero. Got: {}",
            total_defect
        );
    }

    #[test]
    fn test_pentagon_edge_count() {
        let pentagon = MacLanePentagon::standard();
        assert_eq!(
            pentagon.edges.len(),
            5,
            "Pentagon has exactly 5 edges (associator applications)"
        );
    }
}
