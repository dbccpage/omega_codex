

use crate::ascent::lambdas::l079::profunctor::Profunctor2;

#[derive(Debug, Clone)]
pub struct GrVect {
    pub dimensions: Vec<usize>,
}

#[derive(Debug, Clone)]
pub struct TraceClassOperator {
    pub trace_norm: f64,
}

pub struct CodeHilbProfunctor;

impl Profunctor2 for CodeHilbProfunctor {
    type Wrap<A, B> = Box<dyn Fn(A) -> B>;

    fn dimap<A, B: 'static, C: 'static, D, Pre, Post>(
        pbc: Self::Wrap<B, C>,
        pre: Pre,
        post: Post,
    ) -> Self::Wrap<A, D>
    where
        Pre: Fn(A) -> B + 'static,
        Post: Fn(C) -> D + 'static,
    {
        Box::new(move |a: A| {
            let c = pbc(pre(a));
            post(c)
        })
    }
}

#[derive(Debug, Clone)]
pub struct CodeDependencyGraph {
    pub file_count: usize,
    pub max_import_depth: usize,
    pub cyclomatic_complexity: usize,
}

#[derive(Debug, Clone)]
pub struct PhysicalObservation {
    pub correlation_energy: f64,
    pub von_neumann_entropy: f64,
}

impl CodeHilbProfunctor {
    pub fn build_domain_bridge(
        core_correlation: Box<dyn Fn(GrVect) -> TraceClassOperator>,
    ) -> Box<dyn Fn(CodeDependencyGraph) -> PhysicalObservation> {
        let pre = |code: CodeDependencyGraph| -> GrVect {
            GrVect {
                dimensions: vec![
                    code.file_count,
                    code.max_import_depth,
                    code.cyclomatic_complexity,
                ],
            }
        };

        let post = |op: TraceClassOperator| -> PhysicalObservation {
            PhysicalObservation {
                correlation_energy: op.trace_norm,
                von_neumann_entropy: if op.trace_norm > 1e-12 {
                    -op.trace_norm * op.trace_norm.ln() // Simplified strict boundary scalar
                } else {
                    0.0
                },
            }
        };

        Self::dimap(core_correlation, pre, post)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_dimap_identity_law() {
        let f: Box<dyn Fn(i32) -> i32> = Box::new(|x| x + 1);
        let dimapped = CodeHilbProfunctor::dimap(f, |x: i32| x, |x: i32| x);
        assert_eq!(dimapped(10), 11);
        assert_eq!(dimapped(0), 1);
    }

    #[test]
    fn test_dimap_composition() {
        let core: Box<dyn Fn(String) -> usize> = Box::new(|s: String| s.len());
        let dimapped = CodeHilbProfunctor::dimap(core, |x: i32| x.to_string(), |n: usize| n * 10);
        assert_eq!(dimapped(42), 20); // "42".len() = 2, 2*10 = 20
        assert_eq!(dimapped(12345), 50); // "12345".len() = 5, 5*10 = 50
    }

    #[test]
    fn test_build_domain_bridge() {
        let core_correlation: Box<dyn Fn(GrVect) -> TraceClassOperator> = Box::new(|gv| {
            let total_dim: usize = gv.dimensions.iter().sum();
            TraceClassOperator {
                trace_norm: total_dim as f64 * 0.1,
            }
        });

        let bridge = CodeHilbProfunctor::build_domain_bridge(core_correlation);

        let code = CodeDependencyGraph {
            file_count: 10,
            max_import_depth: 3,
            cyclomatic_complexity: 7,
        };

        let obs = bridge(code);
        assert!((obs.correlation_energy - 2.0).abs() < 1e-10);
        assert!(
            obs.von_neumann_entropy < 0.0,
            "Entropy formula should produce negative value with this simplified formula"
        );
    }

    #[test]
    fn test_grvect_clone() {
        let gv = GrVect {
            dimensions: vec![1, 2, 3],
        };
        let cloned = gv.clone();
        assert_eq!(cloned.dimensions, vec![1, 2, 3]);
    }

    #[test]
    fn test_trace_class_operator_clone() {
        let op = TraceClassOperator { trace_norm: 0.42 };
        let cloned = op.clone();
        assert!((cloned.trace_norm - 0.42).abs() < 1e-10);
    }
}
