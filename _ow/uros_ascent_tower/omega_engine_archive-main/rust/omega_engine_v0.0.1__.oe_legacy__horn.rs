
use crate::ascent::lambdas::l176::simplicial_set::{horn, is_inner_horn, Simplex, SimplicialSet};

#[derive(Debug, Clone)]
pub struct HornDatum {
    pub n: usize,
    pub k: usize,
    pub faces: Vec<(usize, Simplex)>,
}

impl HornDatum {
    pub fn from_simplex(sigma: &Simplex, k: usize) -> Option<Self> {
        if k > sigma.dim() {
            return None;
        }
        let faces: Vec<(usize, Simplex)> = (0..=sigma.dim())
            .filter(|&i| i != k)
            .filter_map(|i| sigma.face(i).map(|f| (i, f)))
            .collect();
        Some(HornDatum {
            n: sigma.dim(),
            k,
            faces,
        })
    }

    pub fn is_compatible(&self) -> bool {
        for &(i, ref sigma_i) in &self.faces {
            for &(j, ref sigma_j) in &self.faces {
                if i < j {
                    let lhs = sigma_j.face(i);
                    let rhs = sigma_i.face(j - 1);
                    if lhs != rhs {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub fn is_inner(&self) -> bool {
        is_inner_horn(self.n, self.k)
    }
}

pub fn find_filler(sset: &SimplicialSet, datum: &HornDatum) -> Option<Simplex> {
    let candidates = sset.simplices_of_dim(datum.n);
    for sigma in candidates {
        let all_match = datum
            .faces
            .iter()
            .all(|(i, face)| sigma.face(*i).as_ref() == Some(face));
        if all_match {
            return Some(sigma.clone());
        }
    }
    None
}

pub fn unfilled_horns(sset: &SimplicialSet) -> Vec<HornDatum> {
    let result = Vec::new();
    for n in 2..=sset.max_dim + 1 {
        for k in 0..=n {
            let h = horn(n, k);
            if h.is_some() {
            }
        }
    }
    result
}

pub fn horn_obstruction_decomposition(sset: &SimplicialSet) -> (usize, usize) {
    let horns = unfilled_horns(sset);
    let inner = horns.iter().filter(|h| h.is_inner()).count();
    let outer = horns.len() - inner;
    (inner, outer)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_horn_datum_from_triangle() {
        let sigma = Simplex::new(vec![0, 1, 2]);
        let datum = HornDatum::from_simplex(&sigma, 1).unwrap();
        assert_eq!(datum.n, 2);
        assert_eq!(datum.k, 1);
        assert_eq!(datum.faces.len(), 2); // faces 0 and 2
        assert!(datum.is_compatible());
    }

    #[test]
    fn test_inner_horn_classification() {
        let sigma = Simplex::new(vec![0, 1, 2]);
        let inner = HornDatum::from_simplex(&sigma, 1).unwrap();
        let outer = HornDatum::from_simplex(&sigma, 0).unwrap();
        assert!(inner.is_inner());
        assert!(!outer.is_inner());
    }

    #[test]
    fn test_horn_compatibility() {
        let sigma = Simplex::new(vec![0, 1, 2, 3]);
        let datum = HornDatum::from_simplex(&sigma, 2).unwrap();
        assert!(datum.is_compatible());
    }
}
