use crate::obstruction_engine::types::coherence_structures::GenerationContext;
use crate::obstruction_engine::types::coherence_world::World;

#[derive(Debug, Clone, PartialEq)]
pub enum CoherenceViolation {
    ContradictoryAssignment { term: String },
    IncompatibleUniverse,
    ModalConflict,
}

pub struct CoherencePolicy {
    pub strict_contradiction: bool,
    pub allowed_inconsistencies: Vec<String>,
}

impl CoherencePolicy {
    pub fn new_strict() -> Self {
        Self {
            strict_contradiction: true,
            allowed_inconsistencies: vec![],
        }
    }

    pub fn allows_sibling(
        &self,
        new_world: &World,
        sibling_worlds: &[&World],
        _ctx: &GenerationContext,
    ) -> Result<(), CoherenceViolation> {
        let new_assertions = new_world.extract_logical_assertions();

        for other in sibling_worlds {
            let other_assertions = other.extract_logical_assertions();

            for (term, val) in new_assertions {
                if let Some(other_val) = other_assertions.get(term) {
                    if self.strict_contradiction && val.conflicts_with(other_val) {
                        return Err(CoherenceViolation::ContradictoryAssignment {
                            term: term.clone(),
                        });
                    }
                }
            }
        }

        Ok(())
    }
}
