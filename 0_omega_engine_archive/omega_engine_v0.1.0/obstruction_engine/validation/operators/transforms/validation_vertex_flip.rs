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
