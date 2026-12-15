use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

/// Validation error for SimplicialComplex2 construction.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SimplicialComplex2Error {
    #[error("face vertex {0} is out of range (graph has {1} nodes)")]
    VertexOutOfRange(usize, usize),
    #[error("degenerate face: vertices must be distinct, got ({0}, {1}, {2})")]
    DegenerateFace(usize, usize, usize),
    #[error("face ({0}, {1}, {2}) requires edge ({3}, {4}) not present in graph")]
    MissingEdge(usize, usize, usize, usize, usize),
    #[error("duplicate face ({0}, {1}, {2})")]
    DuplicateFace(usize, usize, usize),
}

/// Orientation-signed edge index within a face.
/// Positive = edge runs in the graph's stored direction.
/// Negative (bitwise, stored as index + sign) = edge runs reversed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct OrientedEdge {
    /// Index into the graph's edge list.
    pub edge_index: usize,
    /// +1.0 if edge runs in stored direction, -1.0 if reversed.
    pub sign: i8,
}

/// A 2-dimensional simplicial complex built over a FinitePosetGraph.
///
/// Stores the 1-skeleton (graph) plus a list of triangular 2-cells.
/// Each face records its three oriented edges for boundary/coboundary computation.
///
/// This is the structure the autopoietic iterator builds when it inserts
/// 2-cells to reduce β₁ (Paper 005 §7.7).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SimplicialComplex2 {
    /// The underlying graph (0- and 1-skeleton).
    graph: FinitePosetGraph,
    /// Triangular 2-cells as ordered vertex triples [v0, v1, v2].
    /// Orientation: boundary traverses v0→v1→v2→v0.
    faces: Vec<[usize; 3]>,
    /// For each face, the three oriented edges forming its boundary.
    /// face_edges[i] = [e01, e12, e20] where eXY is the oriented edge vX→vY.
    face_edges: Vec<[OrientedEdge; 3]>,
}

impl Sealed for SimplicialComplex2 {}
impl BaseType for SimplicialComplex2 {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl SimplicialComplex2 {
    /// Construct a 2-complex from a graph and a list of triangular faces.
    ///
    /// Each face is [v0, v1, v2] with boundary orientation v0→v1→v2→v0.
    /// Validates that all vertices are in range, faces are non-degenerate,
    /// and all required edges exist in the graph.
    pub fn new(
        graph: FinitePosetGraph,
        faces: Vec<[usize; 3]>,
    ) -> Result<Self, SimplicialComplex2Error> {
        let n = graph.num_nodes();
        let edge_lookup = Self::build_edge_lookup(&graph);
        let mut seen_faces = std::collections::HashSet::new();

        let face_edges: Result<Vec<[OrientedEdge; 3]>, SimplicialComplex2Error> = faces
            .iter()
            .map(|&[v0, v1, v2]| {
                // Validate vertices in range
                [v0, v1, v2].iter().try_for_each(|&v| {
                    if v >= n {
                        Err(SimplicialComplex2Error::VertexOutOfRange(v, n))
                    } else {
                        Ok(())
                    }
                })?;

                // Validate non-degenerate
                if v0 == v1 || v1 == v2 || v0 == v2 {
                    return Err(SimplicialComplex2Error::DegenerateFace(v0, v1, v2));
                }

                // Canonical form for dedup
                let mut canonical = [v0, v1, v2];
                canonical.sort();
                if !seen_faces.insert(canonical) {
                    return Err(SimplicialComplex2Error::DuplicateFace(v0, v1, v2));
                }

                // Resolve edges: v0→v1, v1→v2, v2→v0
                let e01 = Self::resolve_edge(&edge_lookup, v0, v1, v2)?;
                let e12 = Self::resolve_edge(&edge_lookup, v1, v2, v0)?;
                let e20 = Self::resolve_edge(&edge_lookup, v2, v0, v1)?;

                Ok([e01, e12, e20])
            })
            .collect();

        Ok(Self {
            graph,
            faces,
            face_edges: face_edges?,
        })
    }

    /// Construct a trivial 2-complex (no faces) from a graph.
    pub fn from_graph(graph: FinitePosetGraph) -> Self {
        Self {
            graph,
            faces: Vec::new(),
            face_edges: Vec::new(),
        }
    }

    /// Build edge lookup: (u, v) → edge_index for both directions.
    fn build_edge_lookup(graph: &FinitePosetGraph) -> HashMap<(usize, usize), (usize, i8)> {
        let mut lookup = HashMap::new();
        graph.edges().iter().enumerate().for_each(|(idx, &(u, v))| {
            lookup.insert((u, v), (idx, 1i8)); // forward
            lookup.insert((v, u), (idx, -1i8)); // reverse
        });
        lookup
    }

    /// Resolve an edge between two vertices of a face.
    fn resolve_edge(
        edge_lookup: &HashMap<(usize, usize), (usize, i8)>,
        from: usize,
        to: usize,
        third: usize,
    ) -> Result<OrientedEdge, SimplicialComplex2Error> {
        edge_lookup
            .get(&(from, to))
            .map(|&(edge_index, sign)| OrientedEdge { edge_index, sign })
            .ok_or_else(|| {
                let mut face = [from, to, third];
                face.sort();
                SimplicialComplex2Error::MissingEdge(face[0], face[1], face[2], from, to)
            })
    }

    // ---- Accessors ----

    pub fn graph(&self) -> &FinitePosetGraph {
        &self.graph
    }

    pub fn faces(&self) -> &[[usize; 3]] {
        &self.faces
    }

    pub fn face_edges(&self) -> &[[OrientedEdge; 3]] {
        &self.face_edges
    }

    pub fn num_faces(&self) -> usize {
        self.faces.len()
    }

    pub fn num_nodes(&self) -> usize {
        self.graph.num_nodes()
    }

    pub fn num_edges(&self) -> usize {
        self.graph.num_edges()
    }
}
