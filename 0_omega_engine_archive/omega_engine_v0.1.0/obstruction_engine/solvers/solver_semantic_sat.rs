use crate::obstruction_engine::types::coherence_structures::{
    GenerationContext, StructuralCandidate, TypeSystem,
};

#[derive(Debug, Clone, PartialEq)]
pub enum SemanticRejection {
    ZombieTerm,
    TypeInferenceFailed,
    DimensionOverflow,
    TautologicalLoop,
    UninhabitedPath,
    /// Axiom set is contradictory — the listed axioms participated in
    /// the proof of unsatisfiability (extracted via CaDiCaL unsat core).
    ContradictoryAxiomSet {
        blamed_axioms: Vec<String>,
    },
    Unknown,
}

pub struct SemanticSatGate;

impl SemanticSatGate {
    pub fn explain_semantics(
        candidate: &StructuralCandidate,
        ctx: &GenerationContext,
        type_system: Option<&dyn TypeSystem>,
    ) -> Result<(), SemanticRejection> {
        match candidate {
            StructuralCandidate::Term(term) => {
                if term.is_zombie() {
                    return Err(SemanticRejection::ZombieTerm);
                }
                if let Some(ts) = type_system {
                    ts.infer_type(term)
                        .map_err(|_| SemanticRejection::TypeInferenceFailed)?;
                } else if !term.is_wellformed() {
                    return Err(SemanticRejection::Unknown);
                }
                Ok(())
            }
            StructuralCandidate::Path(path) => {
                if path.dimension > ctx.dimension + 1 {
                    return Err(SemanticRejection::DimensionOverflow);
                }
                if path.is_reflexive() && !path.has_witness() {
                    return Err(SemanticRejection::TautologicalLoop);
                }
                if !path.is_connected() {
                    return Err(SemanticRejection::UninhabitedPath);
                }
                Self::explain_semantics(&path.source.clone().into(), ctx, type_system)?;
                Self::explain_semantics(&path.target.clone().into(), ctx, type_system)?;
                Ok(())
            }
            StructuralCandidate::Boundary(boundary) => {
                for face in &boundary.faces {
                    Self::explain_semantics(&face.clone().into(), ctx, type_system)?;
                }
                Ok(())
            }
            StructuralCandidate::Topology(paths) => {
                for path in paths {
                    Self::explain_semantics(&path.clone().into(), ctx, type_system)?;
                }
                Ok(())
            }
            StructuralCandidate::TypeUniverse => Ok(()),
        }
    }

    pub fn check_semantics_valid(
        candidate: &StructuralCandidate,
        ctx: &GenerationContext,
        type_system: Option<&dyn TypeSystem>,
    ) -> bool {
        Self::explain_semantics(candidate, ctx, type_system).is_ok()
    }
}
