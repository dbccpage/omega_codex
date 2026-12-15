
use crate::ascent::lambdas::l176::simplicial_set::{Simplex, SimplicialSet};
use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct SimplicialMap {
    pub name: String,
    pub vertex_map: HashMap<usize, usize>,
}

impl SimplicialMap {
    pub fn new(name: &str, vertex_map: HashMap<usize, usize>) -> Self {
        Self {
            name: name.to_string(),
            vertex_map,
        }
    }

    pub fn identity(n: usize) -> Self {
        let map: HashMap<usize, usize> = (0..=n).map(|i| (i, i)).collect();
        Self::new("id", map)
    }

    pub fn apply(&self, sigma: &Simplex) -> Option<Simplex> {
        let mapped: Vec<usize> = sigma
            .vertices
            .iter()
            .map(|v| self.vertex_map.get(v).copied())
            .collect::<Option<Vec<_>>>()?;

        let is_degen = mapped.windows(2).any(|w| w[0] == w[1]);
        Some(if is_degen {
            Simplex::degenerate(mapped)
        } else {
            Simplex::new(mapped)
        })
    }

    pub fn verify_naturality(&self, sigma: &Simplex) -> bool {
        for i in 0..=sigma.dim() {
            let lhs = sigma.face(i).and_then(|f| self.apply(&f));
            let rhs = self.apply(sigma).and_then(|f| f.face(i));
            if lhs != rhs {
                return false;
            }
        }
        true
    }

    pub fn compose(&self, other: &SimplicialMap) -> SimplicialMap {
        let composed: HashMap<usize, usize> = self
            .vertex_map
            .iter()
            .filter_map(|(&v, &fv)| other.vertex_map.get(&fv).map(|&gfv| (v, gfv)))
            .collect();
        SimplicialMap::new(&format!("{} ∘ {}", other.name, self.name), composed)
    }

    pub fn coface(n: usize, i: usize) -> Self {
        let map: HashMap<usize, usize> =
            (0..n).map(|j| (j, if j < i { j } else { j + 1 })).collect();
        Self::new(&format!("δ_{}", i), map)
    }

    pub fn codegeneracy(n: usize, j: usize) -> Self {
        let map: HashMap<usize, usize> = (0..=n + 1)
            .map(|k| (k, if k <= j { k } else { k - 1 }))
            .collect();
        Self::new(&format!("σ_{}", j), map)
    }
}

pub fn image_dimension(f: &SimplicialMap, source: &SimplicialSet) -> usize {
    let mut max_dim = 0;
    for n in 0..=source.max_dim {
        for sigma in source.simplices_of_dim(n) {
            if let Some(img) = f.apply(sigma) {
                if !img.degenerate && img.dim() > max_dim {
                    max_dim = img.dim();
                }
            }
        }
    }
    max_dim
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l176::simplicial_set::standard_simplex;

    #[test]
    fn test_identity_map() {
        let id = SimplicialMap::identity(2);
        let sigma = Simplex::new(vec![0, 1, 2]);
        assert_eq!(id.apply(&sigma).unwrap().vertices, vec![0, 1, 2]);
    }

    #[test]
    fn test_face_map_naturality() {
        let id = SimplicialMap::identity(2);
        let sigma = Simplex::new(vec![0, 1, 2]);
        assert!(id.verify_naturality(&sigma));
    }

    #[test]
    fn test_coface_map() {
        let delta = SimplicialMap::coface(2, 1);
        assert_eq!(
            delta.apply(&Simplex::new(vec![0])).unwrap().vertices,
            vec![0]
        );
        assert_eq!(
            delta.apply(&Simplex::new(vec![1])).unwrap().vertices,
            vec![2]
        );
    }

    #[test]
    fn test_codegeneracy_collapses() {
        let sigma = SimplicialMap::codegeneracy(1, 0);
        let edge = Simplex::new(vec![0, 1]);
        let img = sigma.apply(&edge).unwrap();
        assert_eq!(img.vertices, vec![0, 0]);
        assert!(img.degenerate);
    }

    #[test]
    fn test_composition() {
        let f = SimplicialMap::coface(2, 0); // 0→1, 1→2
        let g = SimplicialMap::coface(3, 0); // 0→1, 1→2, 2→3
        let gf = f.compose(&g);
        assert_eq!(gf.vertex_map.get(&0), Some(&2));
        assert_eq!(gf.vertex_map.get(&1), Some(&3));
    }
}
