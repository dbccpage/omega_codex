
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fmt;

#[derive(Debug, Clone)]
pub struct Covering {
    pub n_elements: usize,
    pub patches: Vec<BTreeSet<usize>>,
}

impl Covering {
    pub fn new(n_elements: usize, patches: Vec<BTreeSet<usize>>) -> Self {
        Self {
            n_elements,
            patches,
        }
    }

    pub fn is_cover(&self) -> bool {
        let union: BTreeSet<usize> = self.patches.iter().flatten().copied().collect();
        union.len() == self.n_elements && union.iter().all(|&x| x < self.n_elements)
    }

    pub fn intersections(&self, p: usize) -> Vec<(Vec<usize>, BTreeSet<usize>)> {
        if p == 0 || p > self.patches.len() {
            return Vec::new();
        }

        let n = self.patches.len();
        let mut result = Vec::new();
        let mut indices = vec![0usize; p];

        for (i, idx) in indices.iter_mut().enumerate() {
            *idx = i;
        }

        loop {
            let mut inter = self.patches[indices[0]].clone();
            for &idx in &indices[1..] {
                inter = inter.intersection(&self.patches[idx]).copied().collect();
            }
            if !inter.is_empty() {
                result.push((indices.clone(), inter));
            }

            let mut k = p;
            loop {
                if k == 0 {
                    return result;
                }
                k -= 1;
                indices[k] += 1;
                if indices[k] <= n - (p - k) {
                    break;
                }
            }
            for i in (k + 1)..p {
                indices[i] = indices[i - 1] + 1;
            }
        }
    }

    pub fn n_patches(&self) -> usize {
        self.patches.len()
    }
}

#[derive(Debug, Clone)]
pub struct CechNerve {
    pub covering: Covering,
    pub level_0: Vec<(Vec<usize>, BTreeSet<usize>)>,
    pub level_1: Vec<(Vec<usize>, BTreeSet<usize>)>,
    pub level_2: Vec<(Vec<usize>, BTreeSet<usize>)>,
}

impl CechNerve {
    pub fn build(covering: Covering) -> Self {
        let level_0 = covering
            .patches
            .iter()
            .enumerate()
            .map(|(i, p)| (vec![i], p.clone()))
            .collect();
        let level_1 = covering.intersections(2);
        let level_2 = covering.intersections(3);

        Self {
            covering,
            level_0,
            level_1,
            level_2,
        }
    }

    pub fn betti_numbers(&self) -> (usize, usize) {
        let n_vertices = self.level_0.len();
        let n_edges = self.level_1.len();

        if n_vertices == 0 {
            return (0, 0);
        }

        let mut parent: Vec<usize> = (0..n_vertices).collect();
        let mut rank: Vec<u8> = vec![0; n_vertices];
        let mut components = n_vertices;

        for (indices, _) in &self.level_1 {
            let u = indices[0];
            let v = indices[1];
            let ru = uf_find(&mut parent, u);
            let rv = uf_find(&mut parent, v);
            if ru != rv {
                if rank[ru] < rank[rv] {
                    parent[ru] = rv;
                } else if rank[ru] > rank[rv] {
                    parent[rv] = ru;
                } else {
                    parent[rv] = ru;
                    rank[ru] += 1;
                }
                components -= 1;
            }
        }

        let beta_0 = components;
        let beta_1 = (n_edges + beta_0).saturating_sub(n_vertices);

        (beta_0, beta_1)
    }
}

fn uf_find(parent: &mut [usize], i: usize) -> usize {
    if parent[i] != i {
        parent[i] = uf_find(parent, parent[i]);
    }
    parent[i]
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CoefficientSystem {
    Z2,
    Z,
    Zn(usize),
    Abstract(String),
}

#[derive(Debug, Clone)]
pub struct DescentData {
    pub nerve: CechNerve,
    pub coefficients: CoefficientSystem,
    pub cocycle_values: Vec<i64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DescentResult {
    pub is_coboundary: bool,
    pub cohomology_dim: usize,
    pub beta_1: usize,
    pub n_sectors: u64,
    pub coefficients: CoefficientSystem,
    pub description: String,
}

impl DescentData {
    pub fn check_descent(&self) -> DescentResult {
        let (_beta_0, beta_1) = self.nerve.betti_numbers();

        match &self.coefficients {
            CoefficientSystem::Z2 => self.check_descent_z2(beta_1),
            CoefficientSystem::Z => self.check_descent_z(beta_1),
            CoefficientSystem::Zn(n) => self.check_descent_zn(*n, beta_1),
            CoefficientSystem::Abstract(name) => DescentResult {
                is_coboundary: false,
                cohomology_dim: beta_1,
                beta_1,
                n_sectors: 0,
                coefficients: self.coefficients.clone(),
                description: format!(
                    "Abstract coefficients '{}': β₁={}, formal obstruction space dim={}",
                    name, beta_1, beta_1
                ),
            },
        }
    }

    fn check_descent_z2(&self, beta_1: usize) -> DescentResult {
        let mut n_violations = 0;
        let _level_1 = &self.nerve.level_1;

        for (tri_indices, _) in &self.nerve.level_2 {
            let a = tri_indices[0];
            let b = tri_indices[1];
            let c = tri_indices[2];

            let c_ab = self.find_cocycle_value(a, b);
            let c_bc = self.find_cocycle_value(b, c);
            let c_ac = self.find_cocycle_value(a, c);

            if (c_ab + c_bc + c_ac) % 2 != 0 {
                n_violations += 1;
            }
        }

        let is_cocycle = n_violations == 0;

        let n_sign_cycles = if is_cocycle {
            self.cocycle_values.iter().filter(|&&v| v % 2 != 0).count()
        } else {
            0
        };

        let is_coboundary = is_cocycle && n_sign_cycles == 0;
        let n_sectors = 1u64 << (beta_1 as u64).min(62);

        DescentResult {
            is_coboundary,
            cohomology_dim: if is_coboundary { 0 } else { beta_1 },
            beta_1,
            n_sectors,
            coefficients: CoefficientSystem::Z2,
            description: format!(
                "Z₂ descent: β₁={}, cocycle_ok={}, sign_cycles={}, sectors={}",
                beta_1, is_cocycle, n_sign_cycles, n_sectors
            ),
        }
    }

    fn check_descent_z(&self, beta_1: usize) -> DescentResult {
        let total: i64 = self.cocycle_values.iter().sum();
        let is_coboundary = total == 0;

        DescentResult {
            is_coboundary,
            cohomology_dim: if is_coboundary { 0 } else { 1 },
            beta_1,
            n_sectors: (total.unsigned_abs() + 1),
            coefficients: CoefficientSystem::Z,
            description: format!(
                "Z descent: β₁={}, total_winding={}, coboundary={}",
                beta_1, total, is_coboundary
            ),
        }
    }

    fn check_descent_zn(&self, n: usize, beta_1: usize) -> DescentResult {
        let mut n_violations = 0;
        for (tri_indices, _) in &self.nerve.level_2 {
            let a = tri_indices[0];
            let b = tri_indices[1];
            let c = tri_indices[2];

            let c_ab = self.find_cocycle_value(a, b).rem_euclid(n as i64);
            let c_bc = self.find_cocycle_value(b, c).rem_euclid(n as i64);
            let c_ac = self.find_cocycle_value(a, c).rem_euclid(n as i64);

            if (c_ab + c_bc - c_ac).rem_euclid(n as i64) != 0 {
                n_violations += 1;
            }
        }

        let is_cocycle = n_violations == 0;
        let all_zero = self
            .cocycle_values
            .iter()
            .all(|v| v.rem_euclid(n as i64) == 0);
        let is_coboundary = is_cocycle && all_zero;
        let n_sectors = (n as u64).pow(beta_1 as u32);

        DescentResult {
            is_coboundary,
            cohomology_dim: if is_coboundary { 0 } else { beta_1 },
            beta_1,
            n_sectors,
            coefficients: CoefficientSystem::Zn(n),
            description: format!(
                "Z_{} descent: β₁={}, cocycle_ok={}, sectors={}",
                n, beta_1, is_cocycle, n_sectors
            ),
        }
    }

    fn find_cocycle_value(&self, a: usize, b: usize) -> i64 {
        let target = if a < b { vec![a, b] } else { vec![b, a] };
        for (i, (indices, _)) in self.nerve.level_1.iter().enumerate() {
            if *indices == target {
                return self.cocycle_values.get(i).copied().unwrap_or(0);
            }
        }
        0
    }
}

impl fmt::Display for DescentResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_coboundary {
            write!(f, "Descent: TRIVIAL (coboundary)")
        } else {
            write!(
                f,
                "Descent: OBSTRUCTED (H¹ dim={}, {} sectors)",
                self.cohomology_dim, self.n_sectors
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_cover_triangle() -> Covering {
        Covering::new(
            6,
            vec![
                [0, 1, 2, 3].into_iter().collect(),
                [2, 3, 4, 5].into_iter().collect(),
                [0, 1, 4, 5].into_iter().collect(),
            ],
        )
    }

    fn make_cover_disjoint() -> Covering {
        Covering::new(
            6,
            vec![
                [0, 1].into_iter().collect(),
                [2, 3].into_iter().collect(),
                [4, 5].into_iter().collect(),
            ],
        )
    }

    #[test]
    fn test_covering_is_cover() {
        assert!(make_cover_triangle().is_cover());
        assert!(make_cover_disjoint().is_cover());

        let incomplete = Covering::new(
            6,
            vec![[0, 1].into_iter().collect(), [2, 3].into_iter().collect()],
        );
        assert!(!incomplete.is_cover());
    }

    #[test]
    fn test_intersections() {
        let cover = make_cover_triangle();
        let pairs = cover.intersections(2);
        assert_eq!(pairs.len(), 3); // All pairs overlap

        let triples = cover.intersections(3);
        assert_eq!(triples.len(), 0);
    }

    #[test]
    fn test_intersections_disjoint() {
        let cover = make_cover_disjoint();
        let pairs = cover.intersections(2);
        assert_eq!(pairs.len(), 0); // No overlaps
    }

    #[test]
    fn test_cech_nerve_betti() {
        let nerve = CechNerve::build(make_cover_triangle());
        let (b0, b1) = nerve.betti_numbers();
        assert_eq!(b0, 1); // Connected
        assert_eq!(b1, 1); // One cycle (triangle)
    }

    #[test]
    fn test_cech_nerve_disjoint() {
        let nerve = CechNerve::build(make_cover_disjoint());
        let (b0, b1) = nerve.betti_numbers();
        assert_eq!(b0, 3); // Three components
        assert_eq!(b1, 0); // No cycles
    }

    #[test]
    fn test_descent_z2_trivial() {
        let nerve = CechNerve::build(make_cover_triangle());
        let data = DescentData {
            nerve,
            coefficients: CoefficientSystem::Z2,
            cocycle_values: vec![0, 0, 0],
        };
        let result = data.check_descent();
        assert!(result.is_coboundary);
        assert_eq!(result.cohomology_dim, 0);
    }

    #[test]
    fn test_descent_z2_nontrivial() {
        let nerve = CechNerve::build(make_cover_triangle());
        let data = DescentData {
            nerve,
            coefficients: CoefficientSystem::Z2,
            cocycle_values: vec![1, 0, 1],
        };
        let result = data.check_descent();
        assert!(!result.is_coboundary);
        assert!(result.cohomology_dim > 0);
    }

    #[test]
    fn test_descent_z_trivial() {
        let nerve = CechNerve::build(make_cover_triangle());
        let data = DescentData {
            nerve,
            coefficients: CoefficientSystem::Z,
            cocycle_values: vec![0, 0, 0],
        };
        let result = data.check_descent();
        assert!(result.is_coboundary);
    }

    #[test]
    fn test_descent_z_nontrivial() {
        let nerve = CechNerve::build(make_cover_triangle());
        let data = DescentData {
            nerve,
            coefficients: CoefficientSystem::Z,
            cocycle_values: vec![1, -1, 3],
        };
        let result = data.check_descent();
        assert!(!result.is_coboundary);
    }

    #[test]
    fn test_descent_display() {
        let result = DescentResult {
            is_coboundary: false,
            cohomology_dim: 2,
            beta_1: 2,
            n_sectors: 4,
            coefficients: CoefficientSystem::Z2,
            description: String::new(),
        };
        let s = format!("{}", result);
        assert!(s.contains("OBSTRUCTED"));
        assert!(s.contains("4 sectors"));
    }

    #[test]
    fn test_descent_zn() {
        let nerve = CechNerve::build(make_cover_triangle());
        let data = DescentData {
            nerve,
            coefficients: CoefficientSystem::Zn(3),
            cocycle_values: vec![0, 0, 0],
        };
        let result = data.check_descent();
        assert!(result.is_coboundary);
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BasePoset {
    pub name: String,
    pub elements: Vec<String>,
}

pub struct PosetFunctor;

impl PosetFunctor {
    pub fn lattice_to_cech(lattice: &BasePoset) -> BasePoset {
        BasePoset {
            name: format!("CechCover_from_{}", lattice.name),
            elements: lattice
                .elements
                .iter()
                .map(|e| format!("U_{}", e))
                .collect(),
        }
    }

    pub fn pullback_obstruction(
        source_obstruction_value: f64,
        source_poset: &BasePoset,
        target_poset: &BasePoset,
    ) -> f64 {
        if source_poset.elements.len() <= target_poset.elements.len() {
            source_obstruction_value
        } else {
            f64::INFINITY
        }
    }
}

#[cfg(test)]
mod tests_l165_descent_base_space {
    use super::*;

    fn lattice_poset() -> BasePoset {
        BasePoset {
            name: "Lattice_4x4".to_string(),
            elements: vec!["v0".into(), "v1".into(), "v2".into(), "v3".into()],
        }
    }

    #[test]
    fn test_lattice_to_cech_preserves_element_count() {
        let lattice = lattice_poset();
        let cech = PosetFunctor::lattice_to_cech(&lattice);
        assert_eq!(cech.elements.len(), lattice.elements.len());
    }

    #[test]
    fn test_lattice_to_cech_names_prefixed() {
        let lattice = lattice_poset();
        let cech = PosetFunctor::lattice_to_cech(&lattice);
        for elem in &cech.elements {
            assert!(
                elem.starts_with("U_"),
                "Cech element should start with U_ prefix"
            );
        }
        assert!(cech.name.contains("Lattice_4x4"));
    }

    #[test]
    fn test_pullback_obstruction_preserves_value() {
        let source = lattice_poset();
        let target = PosetFunctor::lattice_to_cech(&source);
        let obs = PosetFunctor::pullback_obstruction(0.75, &source, &target);
        assert_eq!(
            obs, 0.75,
            "Obstruction should transport exactly when sizes match"
        );
    }

    #[test]
    fn test_pullback_obstruction_pathological_returns_infinity() {
        let big = BasePoset {
            name: "big".into(),
            elements: vec!["a".into(), "b".into(), "c".into(), "d".into(), "e".into()],
        };
        let small = BasePoset {
            name: "small".into(),
            elements: vec!["x".into()],
        };
        let obs = PosetFunctor::pullback_obstruction(1.0, &big, &small);
        assert!(
            obs.is_infinite(),
            "Should return infinity for pathological scaling"
        );
    }

    #[test]
    fn test_base_poset_equality() {
        let a = BasePoset {
            name: "A".into(),
            elements: vec!["x".into()],
        };
        let b = BasePoset {
            name: "A".into(),
            elements: vec!["x".into()],
        };
        let c = BasePoset {
            name: "B".into(),
            elements: vec!["x".into()],
        };
        assert_eq!(a, b);
        assert_ne!(a, c);
    }
}
