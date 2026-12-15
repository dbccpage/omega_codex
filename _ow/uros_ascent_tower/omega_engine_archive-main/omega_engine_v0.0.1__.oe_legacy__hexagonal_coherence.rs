
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct BraidedMonoidalCategory {
    pub order: usize,
    pub associator: Vec<Vec<Vec<f64>>>,
    pub braiding: Vec<Vec<f64>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BraidedCoherenceVerdict {
    pub pentagon_ok: bool,
    pub hexagon_i_ok: bool,
    pub hexagon_ii_ok: bool,
    pub fully_coherent: bool,
    pub max_defect: f64,
    pub diagrams_checked: usize,
}

impl BraidedMonoidalCategory {
    pub fn new(order: usize, associator: Vec<Vec<Vec<f64>>>, braiding: Vec<Vec<f64>>) -> Self {
        Self {
            order,
            associator,
            braiding,
        }
    }

    pub fn symmetric(order: usize, associator: Vec<Vec<Vec<f64>>>) -> Self {
        let braiding = vec![vec![1.0; order]; order];
        Self {
            order,
            associator,
            braiding,
        }
    }

    pub fn trivial(order: usize) -> Self {
        let associator = vec![vec![vec![1.0; order]; order]; order];
        let braiding = vec![vec![1.0; order]; order];
        Self {
            order,
            associator,
            braiding,
        }
    }

    pub fn fermionic_z2() -> Self {
        let order = 2usize;
        let associator = vec![vec![vec![1.0; order]; order]; order];
        let mut braiding = vec![vec![1.0; order]; order];
        braiding[1][1] = -1.0; // σ(1,1) = -1: exchanging two fermions gives -1
        Self {
            order,
            associator,
            braiding,
        }
    }

    fn omega(&self, a: usize, b: usize, c: usize) -> f64 {
        self.associator[a % self.order][b % self.order][c % self.order]
    }

    fn sigma(&self, a: usize, b: usize) -> f64 {
        self.braiding[a % self.order][b % self.order]
    }

    pub fn pentagon_defect(&self, a: usize, b: usize, c: usize, d: usize) -> f64 {
        let n = self.order;
        let lhs = self.omega(b, c, d) * self.omega(a, (b + c) % n, d) * self.omega(a, b, c);
        let rhs = self.omega((a + b) % n, c, d) * self.omega(a, b, (c + d) % n);
        (lhs - rhs).abs()
    }

    pub fn hexagon_i_defect(&self, a: usize, b: usize, c: usize) -> f64 {
        let n = self.order;
        let lhs = self.sigma(a, (b + c) % n) * self.omega(b, c, a);
        let rhs = self.omega(b, a, c) * self.sigma(a, c) * self.omega(a, b, c);
        (lhs - rhs).abs()
    }

    pub fn hexagon_ii_defect(&self, a: usize, b: usize, c: usize) -> f64 {
        let n = self.order;
        let lhs = self.sigma((b + c) % n, a) * self.omega(a, b, c);
        let rhs = self.omega(a, c, b) * self.sigma(c, a) * self.omega(c, a, b);
        (lhs - rhs).abs()
    }
}

pub fn verify_braided_coherence(
    cat: &BraidedMonoidalCategory,
    tolerance: f64,
) -> BraidedCoherenceVerdict {
    let n = cat.order;
    let mut max_defect = 0.0f64;
    let mut pentagon_ok = true;
    let mut hexagon_i_ok = true;
    let mut hexagon_ii_ok = true;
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

    for a in 0..n {
        for b in 0..n {
            for c in 0..n {
                let defect = cat.hexagon_i_defect(a, b, c);
                max_defect = max_defect.max(defect);
                diagrams_checked += 1;
                if defect > tolerance {
                    hexagon_i_ok = false;
                }
            }
        }
    }

    for a in 0..n {
        for b in 0..n {
            for c in 0..n {
                let defect = cat.hexagon_ii_defect(a, b, c);
                max_defect = max_defect.max(defect);
                diagrams_checked += 1;
                if defect > tolerance {
                    hexagon_ii_ok = false;
                }
            }
        }
    }

    let fully_coherent = pentagon_ok && hexagon_i_ok && hexagon_ii_ok;

    BraidedCoherenceVerdict {
        pentagon_ok,
        hexagon_i_ok,
        hexagon_ii_ok,
        fully_coherent,
        max_defect,
        diagrams_checked,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trivial_braided_coherent() {
        let cat = BraidedMonoidalCategory::trivial(3);
        let v = verify_braided_coherence(&cat, 1e-10);
        assert!(
            v.fully_coherent,
            "Trivial braided monoidal must be coherent. Max defect: {}",
            v.max_defect
        );
    }

    #[test]
    fn test_fermionic_z2_coherent() {
        let cat = BraidedMonoidalCategory::fermionic_z2();
        let v = verify_braided_coherence(&cat, 1e-10);
        assert!(v.pentagon_ok, "Trivial associator must satisfy pentagon");
        assert!(
            v.hexagon_i_ok,
            "Fermionic Z/2Z must satisfy hexagon I. Max defect: {}",
            v.max_defect
        );
        assert!(
            v.hexagon_ii_ok,
            "Fermionic Z/2Z must satisfy hexagon II. Max defect: {}",
            v.max_defect
        );
        assert!(v.fully_coherent);
    }

    #[test]
    fn test_invalid_braiding_fails_hexagon() {
        let order = 3;
        let associator = vec![vec![vec![1.0; order]; order]; order];
        let braiding = vec![
            vec![1.0, 0.5, 0.7],
            vec![0.3, 1.0, 0.9],
            vec![0.8, 0.6, 1.0],
        ];
        let cat = BraidedMonoidalCategory::new(order, associator, braiding);
        let v = verify_braided_coherence(&cat, 1e-10);
        assert!(
            v.pentagon_ok,
            "Trivial associator always satisfies pentagon"
        );
        assert!(
            !v.hexagon_i_ok || !v.hexagon_ii_ok,
            "Random braiding should fail at least one hexagon. Defect: {}",
            v.max_defect
        );
    }

    #[test]
    fn test_symmetric_braiding_coherent() {
        let order = 4;
        let associator = vec![vec![vec![1.0; order]; order]; order];
        let cat = BraidedMonoidalCategory::symmetric(order, associator);
        let v = verify_braided_coherence(&cat, 1e-10);
        assert!(
            v.fully_coherent,
            "Symmetric braiding with trivial associator must be coherent"
        );
    }

    #[test]
    fn test_diagram_count() {
        let cat = BraidedMonoidalCategory::trivial(2);
        let v = verify_braided_coherence(&cat, 1e-10);
        assert_eq!(v.diagrams_checked, 16 + 8 + 8);
    }

    #[test]
    fn test_z3_multiplicative_braiding() {
        let order = 3;
        let associator = vec![vec![vec![1.0; order]; order]; order];
        let w = std::f64::consts::TAU / 3.0;
        let mut braiding = vec![vec![0.0; order]; order];
        for a in 0..order {
            for b in 0..order {
                braiding[a][b] = ((a * b) as f64 * w).cos();
            }
        }
        let cat = BraidedMonoidalCategory::new(order, associator, braiding);
        let v = verify_braided_coherence(&cat, 1e-10);
        assert!(v.pentagon_ok, "Trivial associator must satisfy pentagon");
    }
}
