
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Simplex {
    pub vertices: Vec<usize>,
    pub degenerate: bool,
}

impl Simplex {
    pub fn new(vertices: Vec<usize>) -> Self {
        Self {
            vertices,
            degenerate: false,
        }
    }

    pub fn degenerate(vertices: Vec<usize>) -> Self {
        Self {
            vertices,
            degenerate: true,
        }
    }

    pub fn dim(&self) -> usize {
        if self.vertices.is_empty() {
            0
        } else {
            self.vertices.len() - 1
        }
    }

    pub fn face(&self, i: usize) -> Option<Self> {
        if i > self.dim() || self.vertices.len() <= 1 {
            return None;
        }
        let mut verts = self.vertices.clone();
        verts.remove(i);
        Some(Self::new(verts))
    }

    pub fn degeneracy(&self, j: usize) -> Option<Self> {
        if j > self.dim() {
            return None;
        }
        let mut verts = self.vertices.clone();
        verts.insert(j + 1, self.vertices[j]);
        Some(Self::degenerate(verts))
    }

    pub fn boundary(&self) -> Vec<(i8, Simplex)> {
        (0..=self.dim())
            .filter_map(|i| {
                let sign = if i % 2 == 0 { 1i8 } else { -1i8 };
                self.face(i).map(|f| (sign, f))
            })
            .collect()
    }
}

impl fmt::Display for Simplex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "[{}]",
            self.vertices
                .iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(",")
        )
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SimplicialSet {
    pub name: String,
    pub max_dim: usize,
    simplices: HashMap<usize, Vec<Simplex>>,
}

impl SimplicialSet {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            max_dim: 0,
            simplices: HashMap::new(),
        }
    }

    pub fn add_simplex(&mut self, sigma: Simplex) {
        let d = sigma.dim();
        if d > self.max_dim {
            self.max_dim = d;
        }
        self.simplices.entry(d).or_default().push(sigma);
    }

    pub fn simplices_of_dim(&self, n: usize) -> &[Simplex] {
        self.simplices.get(&n).map(|v| v.as_slice()).unwrap_or(&[])
    }

    pub fn total_simplices(&self) -> usize {
        self.simplices.values().map(|v| v.len()).sum()
    }

    pub fn nondegenerate_count(&self) -> usize {
        self.simplices
            .values()
            .flat_map(|v| v.iter())
            .filter(|s| !s.degenerate)
            .count()
    }

    pub fn euler_characteristic(&self) -> i64 {
        let mut chi = 0i64;
        for n in 0..=self.max_dim {
            let count = self
                .simplices_of_dim(n)
                .iter()
                .filter(|s| !s.degenerate)
                .count() as i64;
            if n % 2 == 0 {
                chi += count;
            } else {
                chi -= count;
            }
        }
        chi
    }

    pub fn verify_simplicial_identities(&self) -> Result<(), String> {
        for n in 2..=self.max_dim {
            for sigma in self.simplices_of_dim(n) {
                for j in 1..=sigma.dim() {
                    for i in 0..j {
                        let lhs = sigma.face(j).and_then(|f| f.face(i));
                        let rhs = sigma.face(i).and_then(|f| f.face(j - 1));
                        if lhs != rhs {
                            return Err(format!(
                                "Simplicial identity d_{}∘d_{} ≠ d_{}∘d_{} on {}",
                                i,
                                j,
                                j - 1,
                                i,
                                sigma
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub fn f_vector(&self) -> Vec<usize> {
        (0..=self.max_dim)
            .map(|n| {
                self.simplices_of_dim(n)
                    .iter()
                    .filter(|s| !s.degenerate)
                    .count()
            })
            .collect()
    }
}

impl fmt::Display for SimplicialSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "sSet({}; f=({}))",
            self.name,
            self.f_vector()
                .iter()
                .map(|n| n.to_string())
                .collect::<Vec<_>>()
                .join(",")
        )
    }
}

pub fn standard_simplex(n: usize) -> SimplicialSet {
    let mut sset = SimplicialSet::new(&format!("Δ[{}]", n));
    add_subsimplices(&mut sset, &(0..=n).collect::<Vec<_>>());
    sset
}

fn add_subsimplices(sset: &mut SimplicialSet, vertices: &[usize]) {
    if vertices.is_empty() {
        return;
    }
    let sigma = Simplex::new(vertices.to_vec());
    let d = sigma.dim();
    if sset.simplices_of_dim(d).contains(&sigma) {
        return;
    }
    sset.add_simplex(sigma.clone());
    for i in 0..vertices.len() {
        let mut face_verts = vertices.to_vec();
        face_verts.remove(i);
        if !face_verts.is_empty() {
            add_subsimplices(sset, &face_verts);
        }
    }
}

pub fn boundary_simplex(n: usize) -> SimplicialSet {
    let mut sset = SimplicialSet::new(&format!("∂Δ[{}]", n));
    let top = (0..=n).collect::<Vec<_>>();
    for i in 0..=n {
        let mut face = top.clone();
        face.remove(i);
        add_subsimplices(&mut sset, &face);
    }
    sset
}

pub fn horn(n: usize, k: usize) -> Option<SimplicialSet> {
    if k > n || n == 0 {
        return None;
    }
    let mut sset = SimplicialSet::new(&format!("Λ^{}_{{{}}}", n, k));
    let top = (0..=n).collect::<Vec<_>>();
    for i in 0..=n {
        if i == k {
            continue;
        }
        let mut face = top.clone();
        face.remove(i);
        add_subsimplices(&mut sset, &face);
    }
    Some(sset)
}

pub fn is_inner_horn(n: usize, k: usize) -> bool {
    n >= 2 && k > 0 && k < n
}

pub fn simplicial_circle() -> SimplicialSet {
    let mut sset = SimplicialSet::new("S¹");
    sset.add_simplex(Simplex::new(vec![0])); // basepoint
    sset.add_simplex(Simplex::new(vec![0, 0])); // the loop (both ends identified)
    sset
}

pub fn simplicial_sphere(n: usize) -> SimplicialSet {
    let mut sset = SimplicialSet::new(&format!("S^{}", n));
    sset.add_simplex(Simplex::new(vec![0])); // basepoint
    if n > 0 {
        let cell = Simplex::new(vec![0; n + 1]);
        sset.add_simplex(cell);
    }
    sset
}

pub fn coboundary_norm(sset: &SimplicialSet) -> f64 {
    let fvec = sset.f_vector();
    if fvec.is_empty() {
        return 0.0;
    }
    let mut norm = 0.0;
    for n in 1..fvec.len() {
        let expected_faces = fvec[n] as f64 * (n + 1) as f64;
        let actual = fvec[n - 1] as f64;
        if actual > 0.0 {
            norm += (expected_faces / actual - 1.0).abs();
        }
    }
    norm
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_standard_simplex_delta_0() {
        let d0 = standard_simplex(0);
        assert_eq!(d0.f_vector(), vec![1]);
        assert_eq!(d0.euler_characteristic(), 1);
    }

    #[test]
    fn test_standard_simplex_delta_1() {
        let d1 = standard_simplex(1);
        assert_eq!(d1.f_vector(), vec![2, 1]);
        assert_eq!(d1.euler_characteristic(), 1);
    }

    #[test]
    fn test_standard_simplex_delta_2() {
        let d2 = standard_simplex(2);
        assert_eq!(d2.f_vector(), vec![3, 3, 1]);
        assert_eq!(d2.euler_characteristic(), 1);
        assert!(d2.verify_simplicial_identities().is_ok());
    }

    #[test]
    fn test_standard_simplex_delta_3() {
        let d3 = standard_simplex(3);
        assert_eq!(d3.f_vector(), vec![4, 6, 4, 1]);
        assert_eq!(d3.euler_characteristic(), 1);
    }

    #[test]
    fn test_boundary_simplex() {
        let bd2 = boundary_simplex(2);
        assert_eq!(bd2.f_vector(), vec![3, 3]);
        assert_eq!(bd2.euler_characteristic(), 0); // S¹
    }

    #[test]
    fn test_horn() {
        let h = horn(2, 1).unwrap();
        assert_eq!(h.simplices_of_dim(0).len(), 3);
        assert_eq!(h.simplices_of_dim(1).len(), 2);
    }

    #[test]
    fn test_inner_horn_classification() {
        assert!(!is_inner_horn(2, 0)); // outer
        assert!(is_inner_horn(2, 1)); // inner
        assert!(!is_inner_horn(2, 2)); // outer
        assert!(is_inner_horn(3, 1)); // inner
        assert!(is_inner_horn(3, 2)); // inner
    }

    #[test]
    fn test_face_operators() {
        let sigma = Simplex::new(vec![0, 1, 2]);
        assert_eq!(sigma.face(0), Some(Simplex::new(vec![1, 2])));
        assert_eq!(sigma.face(1), Some(Simplex::new(vec![0, 2])));
        assert_eq!(sigma.face(2), Some(Simplex::new(vec![0, 1])));
    }

    #[test]
    fn test_simplicial_identity() {
        let sigma = Simplex::new(vec![0, 1, 2, 3]);
        for j in 1..=3 {
            for i in 0..j {
                let lhs = sigma.face(j).and_then(|f| f.face(i));
                let rhs = sigma.face(i).and_then(|f| f.face(j - 1));
                assert_eq!(
                    lhs,
                    rhs,
                    "d_{}∘d_{} ≠ d_{}∘d_{} on [0,1,2,3]",
                    i,
                    j,
                    j - 1,
                    i
                );
            }
        }
    }

    #[test]
    fn test_boundary_is_alternating_sum() {
        let sigma = Simplex::new(vec![0, 1, 2]);
        let bd = sigma.boundary();
        assert_eq!(bd.len(), 3);
        assert_eq!(bd[0].0, 1); // +d_0 = [1,2]
        assert_eq!(bd[1].0, -1); // -d_1 = [0,2]
        assert_eq!(bd[2].0, 1); // +d_2 = [0,1]
    }

    #[test]
    fn test_degeneracy() {
        let sigma = Simplex::new(vec![0, 1]);
        let s0 = sigma.degeneracy(0).unwrap();
        assert_eq!(s0.vertices, vec![0, 0, 1]);
        assert!(s0.degenerate);
    }
}
