
use crate::ascent::lambdas::l176::simplicial_set::Simplex;
use crate::ascent::lambdas::l182::infinity_functor::InfinityFunctor;

#[derive(Debug, Clone)]
pub struct InfinityNatTrans {
    pub name: String,
    pub components: Vec<(usize, Simplex)>,
}

impl InfinityNatTrans {
    pub fn new(name: &str, components: Vec<(usize, Simplex)>) -> Self {
        Self {
            name: name.to_string(),
            components,
        }
    }

    pub fn identity(f: &InfinityFunctor, objects: &[usize]) -> Self {
        let components = objects
            .iter()
            .map(|&x| {
                let fx = f.map.vertex_map.get(&x).copied().unwrap_or(x);
                (x, Simplex::degenerate(vec![fx, fx]))
            })
            .collect();
        Self::new(&format!("id_{}", f.name), components)
    }

    pub fn vertical_compose(&self, other: &InfinityNatTrans) -> InfinityNatTrans {
        InfinityNatTrans::new(
            &format!("{} ∘ {}", other.name, self.name),
            self.components.clone(), // Simplified
        )
    }

    pub fn is_isomorphism(&self) -> bool {
        self.components.iter().all(|(_, sigma)| !sigma.degenerate)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l182::infinity_functor::InfinityFunctor;

    #[test]
    fn test_identity_nat_trans() {
        let f = InfinityFunctor::identity(2);
        let alpha = InfinityNatTrans::identity(&f, &[0, 1, 2]);
        assert_eq!(alpha.components.len(), 3);
    }
}
