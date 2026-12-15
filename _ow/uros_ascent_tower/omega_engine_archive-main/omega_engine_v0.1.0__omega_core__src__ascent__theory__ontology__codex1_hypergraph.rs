//! CODEX-1: Structural / Hypergraph Base (Analyst Role)
//!
//! The Analyst's structural foundation. Bridges the Lambda Tower (Λ171–Λ420)
//! to hypergraph-based structural analysis.
//!
//! Builds a hypergraph representation of an ATP module where nodes are
//! declarations and hyperedges connect declarations that share types.

use crate::compiler::parser::{AtpModule, Declaration};
use std::collections::{HashMap, HashSet};

/// A hypergraph node representing a declaration.
#[derive(Debug, Clone)]
pub struct HypergraphNode {
    /// Index of the declaration.
    pub index: usize,
    /// Name of the declaration.
    pub name: String,
    /// Kind of declaration.
    pub kind: &'static str,
    /// Types referenced by this declaration.
    pub referenced_types: Vec<String>,
}

/// A hyperedge connecting declarations that share a type.
#[derive(Debug, Clone)]
pub struct Hyperedge {
    /// The shared type name.
    pub shared_type: String,
    /// Indices of declarations connected by this edge.
    pub connected_nodes: Vec<usize>,
}

/// Structural hypergraph of an ATP module.
#[derive(Debug, Clone, Default)]
pub struct StructuralHypergraph {
    /// Nodes (one per declaration).
    pub nodes: Vec<HypergraphNode>,
    /// Hyperedges (one per shared type).
    pub edges: Vec<Hyperedge>,
    /// Number of connected components in the hypergraph.
    pub connected_components: usize,
    /// Maximum hyperedge degree (most-shared type).
    pub max_edge_degree: usize,
    /// Density: edges / nodes.
    pub density: f64,
}

/// Extract referenced types from a declaration.
fn extract_types(decl: &Declaration) -> Vec<String> {
    match decl {
        Declaration::Manifold(m) => vec![m.name.clone()],
        Declaration::Morphism(m) => vec![
            m.source.base_name().to_string(),
            m.target.base_name().to_string(),
        ],
        Declaration::Sheaf(s) => vec![s.name.clone()],
        Declaration::Adjunction(a) => vec![
            a.left.source.base_name().to_string(),
            a.left.target.base_name().to_string(),
            a.right.source.base_name().to_string(),
            a.right.target.base_name().to_string(),
        ],
        Declaration::Orbit(o) => vec![
            o.source.base_name().to_string(),
            o.target.base_name().to_string(),
        ],
        Declaration::Functor(f) => vec![f.source_cat.clone(), f.target_cat.clone()],
        Declaration::NaturalTransformation(nt) => {
            vec![nt.source_functor.clone(), nt.target_functor.clone()]
        }
        Declaration::Category(c) => c.objects.clone(),
        Declaration::Operator(op) => vec![
            op.source.base_name().to_string(),
            op.target.base_name().to_string(),
        ],
        Declaration::Cohomology(ch) => vec![
            ch.source.base_name().to_string(),
            ch.target.base_name().to_string(),
        ],
        Declaration::Bundle(b) => vec![
            b.fiber.base_name().to_string(),
            b.base.base_name().to_string(),
        ],
        Declaration::Tensor(t) => t.params.clone(),
        Declaration::Topos(t) => t.objects.clone(),
        Declaration::Presheaf(p) => vec![p.name.clone()],
        Declaration::Operad(o) => vec![o.name.clone()],
        Declaration::Network(n) => n.nodes.clone(),
        Declaration::Deploy(d) => vec![d.morphism.clone(), d.target_node.clone()],
    }
}

/// Build a structural hypergraph from an ATP module.
///
/// CODEX-1 (Analyst): structural / hypergraph base.
/// Nodes = declarations, hyperedges = shared type references.
pub fn build_structural_hypergraph(module: &AtpModule) -> StructuralHypergraph {
    let mut nodes = Vec::new();
    let mut type_to_nodes: HashMap<String, Vec<usize>> = HashMap::new();

    module
        .declarations
        .iter()
        .enumerate()
        .for_each(|(i, decl)| {
            let (kind, name) = match decl {
                Declaration::Manifold(m) => ("manifold", m.name.clone()),
                Declaration::Morphism(m) => ("morphism", m.name.clone()),
                Declaration::Sheaf(s) => ("sheaf", s.name.clone()),
                Declaration::Adjunction(a) => ("adjunction", a.name.clone()),
                Declaration::Orbit(o) => ("orbit", o.name.clone()),
                Declaration::Functor(f) => ("functor", f.name.clone()),
                Declaration::NaturalTransformation(nt) => {
                    ("natural_transformation", nt.name.clone())
                }
                Declaration::Category(c) => ("category", c.name.clone()),
                Declaration::Operator(op) => ("operator", op.name.clone()),
                Declaration::Cohomology(ch) => ("cohomology", ch.name.clone()),
                Declaration::Bundle(b) => ("bundle", b.name.clone()),
                Declaration::Tensor(t) => ("tensor", t.name.clone()),
                Declaration::Topos(t) => ("topos", t.name.clone()),
                Declaration::Presheaf(p) => ("presheaf", p.name.clone()),
                Declaration::Operad(o) => ("operad", o.name.clone()),
                Declaration::Network(n) => ("network", n.name.clone()),
                Declaration::Deploy(d) => ("deploy", d.morphism.clone()),
            };

            let referenced_types = extract_types(decl);
            referenced_types.iter().for_each(|ty| {
                type_to_nodes.entry(ty.clone()).or_default().push(i);
            });

            nodes.push(HypergraphNode {
                index: i,
                name,
                kind,
                referenced_types,
            });
        });

    // Build hyperedges for types shared by 2+ declarations.
    let edges: Vec<Hyperedge> = type_to_nodes
        .into_iter()
        .filter(|(_, indices)| indices.len() >= 2)
        .map(|(shared_type, connected_nodes)| Hyperedge {
            shared_type,
            connected_nodes,
        })
        .collect();

    let max_edge_degree = edges
        .iter()
        .map(|e| e.connected_nodes.len())
        .max()
        .unwrap_or(0);

    // Connected components via union-find on edges.
    let n = nodes.len();
    let connected_components = if n == 0 {
        0
    } else {
        let mut parent: Vec<usize> = (0..n).collect();
        fn find(p: &mut [usize], x: usize) -> usize {
            if p[x] != x {
                p[x] = find(p, p[x]);
            }
            p[x]
        }
        edges.iter().for_each(|edge| {
            if edge.connected_nodes.len() >= 2 {
                let root = find(&mut parent, edge.connected_nodes[0]);
                edge.connected_nodes[1..].iter().for_each(|&idx| {
                    let r = find(&mut parent, idx);
                    if root != r {
                        parent[r] = root;
                    }
                });
            }
        });
        let mut roots = HashSet::new();
        (0..n).for_each(|i| {
            roots.insert(find(&mut parent, i));
        });
        roots.len()
    };

    let density = if n > 0 {
        edges.len() as f64 / n as f64
    } else {
        0.0
    };

    StructuralHypergraph {
        nodes,
        edges,
        connected_components,
        max_edge_degree,
        density,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let hg = build_structural_hypergraph(&module);
        assert_eq!(hg.nodes.len(), 0);
        assert_eq!(hg.edges.len(), 0);
    }

    #[test]
    fn test_shared_type_creates_edge() {
        let src = "\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof p : ok\n\
            morphism g : B -> C where\n  g(x) = h(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let hg = build_structural_hypergraph(&module);
        assert_eq!(hg.nodes.len(), 2);
        // B is shared between both morphisms.
        assert!(!hg.edges.is_empty());
    }
}
