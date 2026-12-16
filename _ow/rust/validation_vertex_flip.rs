// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_vertex_flip.rs bytes=696 sha256=1c536739b9ded8446872b7432decc9bdde3fb6371bab391d2eca232137caac86
use crate::obstruction_engine::engine::action_vertex_flip::VertexFlipTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VertexFlipAdmissibilityViolation {
    /// The target vertex index exceeds the graph's node count.
    VertexOutOfBounds,
}

/// Validates that the VertexFlipTransform targets a vertex that exists
/// within the graph topology it will be applied to.
pub fn validate_vertex_flip_structural_admissibility(
    op: &VertexFlipTransform,
    graph_node_count: usize,
) -> Result<(), VertexFlipAdmissibilityViolation> {
    if op.vertex >= graph_node_count {
        return Err(VertexFlipAdmissibilityViolation::VertexOutOfBounds);
    }

    Ok(())
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__operators__transforms__validation_vertex_flip.rs
// --- begin source: omega_engine_v0.0.1__validation__operators__transforms__validation_vertex_flip.rs bytes=676 sha256=52916c727153d4b8e34bf500c0ed3bd72fb31e14ab5a8b5c5048ebd6d2746945
use crate::engine::action_vertex_flip::VertexFlipTransform;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VertexFlipAdmissibilityViolation {
    /// The target vertex index exceeds the graph's node count.
    VertexOutOfBounds,
}

/// Validates that the VertexFlipTransform targets a vertex that exists
/// within the graph topology it will be applied to.
pub fn validate_vertex_flip_structural_admissibility(
    op: &VertexFlipTransform,
    graph_node_count: usize,
) -> Result<(), VertexFlipAdmissibilityViolation> {
    if op.vertex >= graph_node_count {
        return Err(VertexFlipAdmissibilityViolation::VertexOutOfBounds);
    }

    Ok(())
}
// --- end source: omega_engine_v0.0.1__validation__operators__transforms__validation_vertex_flip.rs
