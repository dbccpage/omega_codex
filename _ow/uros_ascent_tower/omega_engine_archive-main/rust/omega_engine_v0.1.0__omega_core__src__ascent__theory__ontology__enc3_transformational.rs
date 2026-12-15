//! ENC-3: Transformational Systems
//!
//! Domain: functors, natural transformations, dualities, lifts,
//! collapses, structural rewrites.
//! Wires to kernels k08-k12.
//!
//! Analyzes the transformational structure of an ATP module —
//! counting structure-preserving maps, dualities, and rewrite potential.
//! Also accepts a `Diagram` (string diagram) for rewrite analysis.

use crate::compiler::parser::{AtpModule, Declaration};
use crate::compiler::string_diagram::Diagram;

/// Transformational profile of an ATP module.
#[derive(Debug, Clone, Default)]
pub struct TransformationalProfile {
    /// k08: Number of functors (structure-preserving maps).
    pub functor_count: usize,
    /// k09: Number of natural transformations (systematic functor transforms).
    pub natural_transformation_count: usize,
    /// k10: Number of adjunctions (dualities / paired transformations).
    pub duality_count: usize,
    /// Total object mappings across all functors.
    pub total_object_maps: usize,
    /// Total morphism mappings across all functors.
    pub total_morphism_maps: usize,
    /// Whether the module has any transformational structure at all.
    pub has_transformations: bool,
}

/// Diagram rewrite analysis (string diagram level).
#[derive(Debug, Clone, Default)]
pub struct DiagramRewriteProfile {
    /// Number of nodes (morphisms) in the diagram.
    pub node_count: usize,
    /// Number of wires (objects/resources) in the diagram.
    pub wire_count: usize,
    /// Number of self-loops (trace operations).
    pub loop_count: usize,
    /// Genus of the diagram as a surface.
    pub genus: usize,
    /// Euler characteristic.
    pub euler_characteristic: i32,
    /// Number of connected components.
    pub connected_components: usize,
    /// Whether the diagram is closed (no free boundary wires).
    pub is_closed: bool,
}

/// Analyze the transformational structure of an ATP module.
///
/// Corresponds to ENC-3 (functors, natural transformations, dualities,
/// lifts, collapses, structural rewrites). Wires to k08-k12 kernels.
pub fn analyze_transformations(module: &AtpModule) -> TransformationalProfile {
    let mut tp = TransformationalProfile::default();

    module.declarations.iter().for_each(|decl| match decl {
        Declaration::Functor(f) => {
            tp.functor_count += 1;
            tp.total_object_maps += f.object_map.len();
            tp.total_morphism_maps += f.morphism_map.len();
        }
        Declaration::NaturalTransformation(_) => {
            tp.natural_transformation_count += 1;
        }
        Declaration::Adjunction(_) => {
            tp.duality_count += 1;
        }
        _ => {}
    });

    tp.has_transformations =
        tp.functor_count > 0 || tp.natural_transformation_count > 0 || tp.duality_count > 0;

    tp
}

/// Analyze a string diagram for rewrite potential.
///
/// Extracts topological metrics from a compiler-level `Diagram` that
/// indicate how much structural rewriting is possible.
pub fn analyze_diagram(diagram: &Diagram) -> DiagramRewriteProfile {
    DiagramRewriteProfile {
        node_count: diagram.nodes.len(),
        wire_count: diagram.wires.len(),
        loop_count: diagram.loop_count(),
        genus: diagram.genus(),
        euler_characteristic: diagram.euler_characteristic(),
        connected_components: diagram.connected_components(),
        is_closed: diagram.is_closed(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_no_transformations() {
        let src = "manifold M : Dim(3) where\n  section x : M\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let tp = analyze_transformations(&module);
        assert!(!tp.has_transformations);
        assert_eq!(tp.functor_count, 0);
    }

    #[test]
    fn test_functor_detected() {
        let src = "functor F : C -> D where\n  object A -> B\n  morphism f -> g";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let tp = analyze_transformations(&module);
        assert_eq!(tp.functor_count, 1);
        assert!(tp.has_transformations);
        assert!(tp.total_object_maps + tp.total_morphism_maps > 0);
    }

    #[test]
    fn test_diagram_analysis() {
        let diagram = Diagram::new();
        let profile = analyze_diagram(&diagram);
        assert_eq!(profile.node_count, 0);
        assert_eq!(profile.wire_count, 0);
        assert!(profile.is_closed);
    }
}
