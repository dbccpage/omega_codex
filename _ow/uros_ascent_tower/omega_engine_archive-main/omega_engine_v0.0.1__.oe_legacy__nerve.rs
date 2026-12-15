
use crate::ascent::lambdas::l176::simplicial_set::{Simplex, SimplicialSet};
use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct SmallCategory {
    pub name: String,
    pub objects: Vec<usize>,
    pub morphisms: Vec<Morphism>,
    pub composition: HashMap<(usize, usize), usize>,
    pub identities: HashMap<usize, usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Morphism {
    pub id: usize,
    pub source: usize,
    pub target: usize,
}

impl SmallCategory {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            objects: Vec::new(),
            morphisms: Vec::new(),
            composition: HashMap::new(),
            identities: HashMap::new(),
        }
    }

    pub fn linear_order(n: usize) -> Self {
        let mut cat = Self::new(&format!("[{}]", n));
        cat.objects = (0..=n).collect();
        let mut mid = 0usize;
        for i in 0..=n {
            for j in i..=n {
                let m = Morphism {
                    id: mid,
                    source: i,
                    target: j,
                };
                if i == j {
                    cat.identities.insert(i, mid);
                }
                cat.morphisms.push(m);
                mid += 1;
            }
        }
        let find = |s: usize, t: usize| -> usize {
            cat.morphisms
                .iter()
                .find(|m| m.source == s && m.target == t)
                .unwrap()
                .id
        };
        for i in 0..=n {
            for j in i..=n {
                for k in j..=n {
                    let f = find(i, j);
                    let g = find(j, k);
                    let gf = find(i, k);
                    cat.composition.insert((f, g), gf);
                }
            }
        }
        cat
    }

    pub fn compose(&self, f: usize, g: usize) -> Option<usize> {
        self.composition.get(&(f, g)).copied()
    }
}

pub fn nerve(cat: &SmallCategory) -> SimplicialSet {
    let mut sset = SimplicialSet::new(&format!("N({})", cat.name));

    for &obj in &cat.objects {
        sset.add_simplex(Simplex::new(vec![obj]));
    }

    for m in &cat.morphisms {
        if m.source != m.target {
            sset.add_simplex(Simplex::new(vec![m.source, m.target]));
        } else {
            sset.add_simplex(Simplex::degenerate(vec![m.source, m.target]));
        }
    }

    for f in &cat.morphisms {
        for g in &cat.morphisms {
            if f.target == g.source {
                sset.add_simplex(Simplex::new(vec![f.source, f.target, g.target]));
            }
        }
    }

    sset
}

pub fn segal_defect(sset: &SimplicialSet) -> usize {
    let f = sset.f_vector();
    if f.len() < 3 {
        return 0;
    }
    let _v = f[0]; // vertices
    let _e = f[1]; // edges
    let _actual_2 = if f.len() > 2 { f[2] } else { 0 };
    0 // Placeholder: exact Segal verification requires fiber product computation
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_nerve_of_linear_order_1() {
        let cat = SmallCategory::linear_order(1);
        let n = nerve(&cat);
        assert!(n.simplices_of_dim(0).len() == 2);
    }

    #[test]
    fn test_nerve_of_linear_order_2() {
        let cat = SmallCategory::linear_order(2);
        let n = nerve(&cat);
        assert_eq!(n.simplices_of_dim(0).len(), 3);
    }

    #[test]
    fn test_linear_order_composition() {
        let cat = SmallCategory::linear_order(2);
        let f01 = cat
            .morphisms
            .iter()
            .find(|m| m.source == 0 && m.target == 1)
            .unwrap()
            .id;
        let f12 = cat
            .morphisms
            .iter()
            .find(|m| m.source == 1 && m.target == 2)
            .unwrap()
            .id;
        let composed = cat.compose(f01, f12).unwrap();
        let result = &cat.morphisms[composed];
        assert_eq!(result.source, 0);
        assert_eq!(result.target, 2);
    }
}
