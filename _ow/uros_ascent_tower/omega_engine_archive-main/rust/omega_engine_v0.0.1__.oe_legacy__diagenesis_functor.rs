
use crate::ascent::algebra::lambdas::l020::functor::FiniteFunctor;
use std::collections::BTreeSet;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GranularGraph {
    pub name: String,
    pub n_grains: usize,
    pub contacts: BTreeSet<(usize, usize)>,
}

impl GranularGraph {
    pub fn new(name: &str, n_grains: usize, contacts: &[(usize, usize)]) -> Self {
        Self {
            name: name.into(),
            n_grains,
            contacts: contacts
                .iter()
                .map(|&(a, b)| (a.min(b), a.max(b)))
                .collect(),
        }
    }

    pub fn betti_1_contact(&self) -> usize {
        let components = connected_components(self.n_grains, &self.contacts);
        let e = self.contacts.len();
        let v = self.n_grains;
        e.saturating_sub(v.saturating_sub(components))
    }

    fn max_edges(&self) -> usize {
        self.n_grains * (self.n_grains.saturating_sub(1)) / 2
    }

    pub fn porosity(&self) -> f64 {
        let max_e = self.max_edges();
        match max_e {
            0 => 1.0,
            _ => 1.0 - (self.contacts.len() as f64 / max_e as f64),
        }
    }
}

fn connected_components(n: usize, edges: &BTreeSet<(usize, usize)>) -> usize {
    let mut parent: Vec<usize> = (0..n).collect();
    let find = |parent: &mut Vec<usize>, mut x: usize| -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    };
    edges.iter().for_each(|&(a, b)| {
        let ra = find(&mut parent, a);
        let rb = find(&mut parent, b);
        parent[ra] = rb;
    });
    (0..n)
        .map(|i| find(&mut parent, i))
        .collect::<BTreeSet<_>>()
        .len()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LithifiedRock {
    pub name: String,
    pub graph: GranularGraph,
}

#[derive(Debug, Clone)]
pub struct CementationMorphism {
    pub name: String,
    pub added_contacts: BTreeSet<(usize, usize)>,
}

impl CementationMorphism {
    pub fn apply(&self, sed: &GranularGraph) -> LithifiedRock {
        let new_contacts: BTreeSet<(usize, usize)> = sed
            .contacts
            .iter()
            .copied()
            .chain(
                self.added_contacts
                    .iter()
                    .filter(|&&(a, b)| a < sed.n_grains && b < sed.n_grains)
                    .copied(),
            )
            .collect();
        LithifiedRock {
            name: format!("D({})", sed.name),
            graph: GranularGraph {
                name: format!("D({})", sed.name),
                n_grains: sed.n_grains,
                contacts: new_contacts,
            },
        }
    }
}

#[derive(Debug, Clone)]
pub struct DiagenesiFunctor {
    pub name: String,
    pub percolation_threshold: usize,
    pub cementation: CementationMorphism,
    pub l020_functor: FiniteFunctor,
}

#[derive(Debug, Clone)]
pub struct ExactnessVerdict {
    pub source_betti_1: usize,
    pub target_betti_1: usize,
    pub betti_change: usize,
    pub threshold: usize,
    pub is_exact: bool,
    pub source_porosity: f64,
    pub target_porosity: f64,
}

impl DiagenesiFunctor {
    pub fn new(name: &str, threshold: usize, cementation: CementationMorphism) -> Self {
        Self {
            name: name.into(),
            percolation_threshold: threshold,
            cementation,
            l020_functor: FiniteFunctor::new(name),
        }
    }

    pub fn register_object(&mut self, sed_name: &str) {
        let lith_name = format!("D({})", sed_name);
        self.l020_functor.map_object(sed_name, &lith_name);
    }

    pub fn map_object(&self, sed: &GranularGraph) -> LithifiedRock {
        self.cementation.apply(sed)
    }

    pub fn check_exactness(&self, sed: &GranularGraph) -> ExactnessVerdict {
        let lith = self.map_object(sed);
        let b1_before = sed.betti_1_contact();
        let b1_after = lith.graph.betti_1_contact();
        let change = b1_before.abs_diff(b1_after);

        ExactnessVerdict {
            source_betti_1: b1_before,
            target_betti_1: b1_after,
            betti_change: change,
            threshold: self.percolation_threshold,
            is_exact: change <= self.percolation_threshold,
            source_porosity: sed.porosity(),
            target_porosity: lith.graph.porosity(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_sediment() -> GranularGraph {
        GranularGraph::new("sand", 5, &[(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])
    }

    #[test]
    fn test_betti_1_ring() {
        let g = sample_sediment();
        assert_eq!(g.betti_1_contact(), 1, "ring graph has β₁ = 1");
    }

    #[test]
    fn test_betti_1_tree() {
        let g = GranularGraph::new("tree", 4, &[(0, 1), (1, 2), (1, 3)]);
        assert_eq!(g.betti_1_contact(), 0, "tree has β₁ = 0");
    }

    #[test]
    fn test_connected_components() {
        let edges: BTreeSet<(usize, usize)> = [(0, 1), (2, 3)].into_iter().collect();
        assert_eq!(connected_components(4, &edges), 2);
    }

    #[test]
    fn test_porosity() {
        let g = GranularGraph::new(
            "dense",
            4,
            &[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
        );
        assert!(
            (g.porosity() - 0.0).abs() < 1e-10,
            "complete graph has zero porosity"
        );

        let g2 = GranularGraph::new("porous", 4, &[]);
        assert!(
            (g2.porosity() - 1.0).abs() < 1e-10,
            "empty graph has max porosity"
        );
    }

    #[test]
    fn test_cementation_adds_edges() {
        let sed = sample_sediment();
        let cement = CementationMorphism {
            name: "cement".into(),
            added_contacts: [(1, 3), (0, 2)].into_iter().collect(),
        };
        let lith = cement.apply(&sed);
        assert_eq!(lith.graph.contacts.len(), 7);
    }

    #[test]
    fn test_exact_functor_preserves_topology() {
        let sed = sample_sediment(); // β₁ = 1
        let cement = CementationMorphism {
            name: "mild_cement".into(),
            added_contacts: [(1, 3)].into_iter().collect(),
        };
        let functor = DiagenesiFunctor::new("D_mild", 1, cement);
        let verdict = functor.check_exactness(&sed);

        assert!(
            verdict.is_exact,
            "With threshold 1, change of {} should be exact",
            verdict.betti_change
        );
        assert!(verdict.target_porosity < verdict.source_porosity);
    }

    #[test]
    fn test_strict_exactness_violation() {
        let sed = sample_sediment(); // β₁ = 1
        let cement = CementationMorphism {
            name: "heavy_cement".into(),
            added_contacts: [(1, 3), (0, 2)].into_iter().collect(),
        };
        let functor = DiagenesiFunctor::new("D_strict", 0, cement);
        let verdict = functor.check_exactness(&sed);
        assert!(
            !verdict.is_exact,
            "Strict exactness should fail: β₁ changed by {}",
            verdict.betti_change
        );
    }

    #[test]
    fn test_empty_cementation_preserves_everything() {
        let sed = sample_sediment();
        let cement = CementationMorphism {
            name: "noop".into(),
            added_contacts: BTreeSet::new(),
        };
        let functor = DiagenesiFunctor::new("D_noop", 0, cement);
        let verdict = functor.check_exactness(&sed);
        assert!(verdict.is_exact);
        assert_eq!(verdict.betti_change, 0);
        assert!((verdict.source_porosity - verdict.target_porosity).abs() < 1e-10);
    }

    #[test]
    fn test_l020_functor_registration() {
        let cement = CementationMorphism {
            name: "cement".into(),
            added_contacts: BTreeSet::new(),
        };
        let mut functor = DiagenesiFunctor::new("D", 0, cement);
        functor.register_object("sand");
        assert_eq!(functor.l020_functor.on_object("sand"), Some("D(sand)"));
    }
}
