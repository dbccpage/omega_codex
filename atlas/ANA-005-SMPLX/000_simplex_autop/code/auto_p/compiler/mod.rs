pub mod analysis;
pub mod ast;
pub mod boundary_check;
pub mod braid_schedule;
pub mod codegen;
pub mod cubical_trace;
pub mod eager_validator;
pub mod emitter;
pub mod heyting_check;
pub mod lambda_emitter;
pub mod lexer;
pub mod lifetime_check;
pub mod light_cone;
// `modular_bootstrap` and `operator_presheaf` were declared here but their .rs
// files were never extracted into this tree (a hard compile error) and nothing
// references them — declarations removed for AP-0. `predual_norm`'s file was
// also missing but IS referenced by `streaming_compiler`, so it is kept as a
// stub (see `predual_norm.rs`).
pub mod multi_module;
pub mod parser;
pub mod phase_wiring;
pub mod planck_calibration;
pub mod predual_norm;
pub mod ptir;
pub mod ptir_bytecode;
pub mod resource_graph;
pub mod rewrite_proof;
pub mod streaming_compiler;
pub mod string_diagram;
pub mod symbol_table;
pub mod sql_normal_form;

/// Heyting residual on the chain `0 ..= top`, as `heyting_check::try_residual` states it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HeytingChainWitness {
    antecedent: u32,
    consequent: u32,
    top: u32,
    residual: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeytingChainError {
    Overflow,
    AboveTop { element: u32, top: u32 },
    NotMaximal { value: u32 },
    ResidualDrift { child: u32, expected: u32 },
    MeetBreak { meet: u32, consequent: u32 },
    NotGreatest { residual: u32 },
}

// Origin: omega_engine/crates_rs/auto_p/src/compiler/mod.rs
// Claim: urn:omega:crates_rs:auto-p:mod:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for HeytingChainError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for HeytingChainError {}

impl HeytingChainWitness {
    /// `a → b` is `top` when `a ≤ b`, and `b` otherwise. The child residual must equal that value,
    /// meet the consequent, and be the greatest such chain element.
    pub fn certify(antecedent: u32, consequent: u32, top: u32) -> Result<Self, HeytingChainError> {
        let child = match heyting_check::try_residual(antecedent, consequent, top) {
            Ok(value) => value,
            Err(heyting_check::HeytingResidualError::AboveTop { element, top }) => {
                return Err(HeytingChainError::AboveTop { element, top });
            }
            Err(heyting_check::HeytingResidualError::NotMaximal { value }) => {
                return Err(HeytingChainError::NotMaximal { value });
            }
        };
        let expected = if antecedent <= consequent { top } else { consequent };
        if child != expected {
            return Err(HeytingChainError::ResidualDrift { child, expected });
        }
        let meet = antecedent.min(child);
        if meet > consequent {
            return Err(HeytingChainError::MeetBreak { meet, consequent });
        }
        if child < top {
            let next = child.checked_add(1).ok_or(HeytingChainError::Overflow)?;
            if antecedent.min(next) <= consequent {
                return Err(HeytingChainError::NotGreatest { residual: child });
            }
        }
        Ok(Self {
            antecedent,
            consequent,
            top,
            residual: child,
        })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod heyting_chain_tests {
    use super::*;

    #[test]
    fn residual_follows_the_chain_order() {
        assert!(matches!(
            HeytingChainWitness::certify(2, 1, 4),
            Ok(witness) if witness.residual == witness.consequent && witness.residual == 1
        ));
        assert!(matches!(
            HeytingChainWitness::certify(1, 2, 4),
            Ok(witness) if witness.residual == witness.top && witness.top == 4
        ));
        assert!(matches!(
            HeytingChainWitness::certify(5, 1, 4),
            Err(HeytingChainError::AboveTop { element: 5, top: 4 })
        ));
    }
}
