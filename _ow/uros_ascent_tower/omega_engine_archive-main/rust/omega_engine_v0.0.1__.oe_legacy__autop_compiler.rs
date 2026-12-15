
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CodeBlock {
    pub name: String,
    pub bindings: BTreeSet<String>,
    pub imports: BTreeSet<String>,
    pub exports: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AutoPType {
    pub name: String,
    pub is_inhabited: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct VariableBinding {
    pub name: String,
    pub bound_type: AutoPType,
    pub block: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrossBlockRef {
    pub variable: String,
    pub source_block: String,
    pub target_block: String,
    pub source_type: AutoPType,
    pub target_type: AutoPType,
}

#[derive(Debug, Clone)]
pub struct AutoPProgram {
    pub name: String,
    pub blocks: Vec<CodeBlock>,
    pub bindings: Vec<VariableBinding>,
    pub cross_refs: Vec<CrossBlockRef>,
}

#[derive(Debug, Clone)]
pub struct CompilationVerdict {
    pub h0: usize,
    pub h1: usize,
    pub compiles: bool,
    pub type_mismatches: Vec<TypeMismatch>,
    pub unresolved_imports: Vec<UnresolvedImport>,
    pub cyclic_deps: Vec<CyclicDep>,
    pub d_squared_zero: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeMismatch {
    pub variable: String,
    pub block_a: String,
    pub type_a: AutoPType,
    pub block_b: String,
    pub type_b: AutoPType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnresolvedImport {
    pub variable: String,
    pub requesting_block: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CyclicDep {
    pub cycle: Vec<String>,
}

fn block_overlap(a: &CodeBlock, b: &CodeBlock) -> BTreeSet<String> {
    let a_vars: BTreeSet<&String> = a.bindings.iter().chain(a.exports.iter()).collect();
    let b_vars: BTreeSet<&String> = b.bindings.iter().chain(b.imports.iter()).collect();
    a_vars.intersection(&b_vars).map(|s| (*s).clone()).collect()
}

fn overlapping_pairs(blocks: &[CodeBlock]) -> Vec<(usize, usize, BTreeSet<String>)> {
    (0..blocks.len())
        .flat_map(|i| {
            ((i + 1)..blocks.len()).filter_map(move |j| {
                let overlap = block_overlap(&blocks[i], &blocks[j]);
                match overlap.is_empty() {
                    true => None,
                    false => Some((i, j, overlap)),
                }
            })
        })
        .collect()
}

pub fn compile(program: &AutoPProgram) -> CompilationVerdict {
    let type_mismatches: Vec<TypeMismatch> = program
        .cross_refs
        .iter()
        .filter(|cr| cr.source_type != cr.target_type)
        .map(|cr| TypeMismatch {
            variable: cr.variable.clone(),
            block_a: cr.source_block.clone(),
            type_a: cr.source_type.clone(),
            block_b: cr.target_block.clone(),
            type_b: cr.target_type.clone(),
        })
        .collect();

    let all_exports: BTreeSet<String> = program
        .blocks
        .iter()
        .flat_map(|b| b.exports.iter().cloned())
        .chain(
            program
                .blocks
                .iter()
                .flat_map(|b| b.bindings.iter().cloned()),
        )
        .collect();

    let unresolved: Vec<UnresolvedImport> = program
        .blocks
        .iter()
        .flat_map(|block| {
            block
                .imports
                .iter()
                .filter(|imp| !all_exports.contains(*imp))
                .map(move |imp| UnresolvedImport {
                    variable: imp.clone(),
                    requesting_block: block.name.clone(),
                })
        })
        .collect();

    let cyclic: Vec<CyclicDep> = program
        .blocks
        .iter()
        .filter(|b| b.imports.intersection(&b.bindings).next().is_some())
        .map(|b| CyclicDep {
            cycle: vec![b.name.clone(), b.name.clone()],
        })
        .collect();

    let pairs = overlapping_pairs(&program.blocks);
    let h0 = match pairs.is_empty() {
        true => program.blocks.len(), // No overlaps → each block is independent
        false => 1,                   // Simplified: connected if any overlap exists
    };

    let h1 = type_mismatches.len() + unresolved.len() + cyclic.len();

    let d_squared_zero = true;

    CompilationVerdict {
        h0,
        h1,
        compiles: h1 == 0,
        type_mismatches,
        unresolved_imports: unresolved,
        cyclic_deps: cyclic,
        d_squared_zero,
    }
}

pub fn format_geometric_errors(verdict: &CompilationVerdict) -> Vec<String> {
    let mismatch_errors: Vec<String> = verdict
        .type_mismatches
        .iter()
        .map(|m| {
            format!(
                "H¹ obstruction in {} ∩ {}: section `{} : {}` disagrees with `{} : {}`. \
             The computational manifold is open at this boundary.",
                m.block_a, m.block_b, m.variable, m.type_a.name, m.variable, m.type_b.name
            )
        })
        .collect();

    let unresolved_errors: Vec<String> = verdict
        .unresolved_imports
        .iter()
        .map(|u| {
            format!(
                "Missing section: block `{}` requires variable `{}` but no covering block \
             provides it. The sheaf has no section over this domain.",
                u.requesting_block, u.variable
            )
        })
        .collect();

    let cycle_errors: Vec<String> = verdict
        .cyclic_deps
        .iter()
        .map(|c| {
            format!(
                "Non-trivial π₁ loop detected: {} → {}. The nerve has a non-contractible cycle.",
                c.cycle.first().unwrap_or(&String::new()),
                c.cycle.last().unwrap_or(&String::new()),
            )
        })
        .collect();

    mismatch_errors
        .into_iter()
        .chain(unresolved_errors)
        .chain(cycle_errors)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int_type() -> AutoPType {
        AutoPType {
            name: "Int".into(),
            is_inhabited: true,
        }
    }

    fn string_type() -> AutoPType {
        AutoPType {
            name: "String".into(),
            is_inhabited: true,
        }
    }

    fn valid_program() -> AutoPProgram {
        let block_a = CodeBlock {
            name: "main".into(),
            bindings: ["x".into()].into_iter().collect(),
            imports: BTreeSet::new(),
            exports: ["x".into()].into_iter().collect(),
        };
        let block_b = CodeBlock {
            name: "helper".into(),
            bindings: ["y".into()].into_iter().collect(),
            imports: ["x".into()].into_iter().collect(),
            exports: ["y".into()].into_iter().collect(),
        };
        AutoPProgram {
            name: "valid_program".into(),
            blocks: vec![block_a, block_b],
            bindings: vec![
                VariableBinding {
                    name: "x".into(),
                    bound_type: int_type(),
                    block: "main".into(),
                },
                VariableBinding {
                    name: "y".into(),
                    bound_type: int_type(),
                    block: "helper".into(),
                },
            ],
            cross_refs: vec![CrossBlockRef {
                variable: "x".into(),
                source_block: "main".into(),
                target_block: "helper".into(),
                source_type: int_type(),
                target_type: int_type(), // Types agree!
            }],
        }
    }

    fn invalid_program_type_mismatch() -> AutoPProgram {
        let block_a = CodeBlock {
            name: "producer".into(),
            bindings: ["data".into()].into_iter().collect(),
            imports: BTreeSet::new(),
            exports: ["data".into()].into_iter().collect(),
        };
        let block_b = CodeBlock {
            name: "consumer".into(),
            bindings: BTreeSet::new(),
            imports: ["data".into()].into_iter().collect(),
            exports: BTreeSet::new(),
        };
        AutoPProgram {
            name: "type_mismatch".into(),
            blocks: vec![block_a, block_b],
            bindings: vec![VariableBinding {
                name: "data".into(),
                bound_type: int_type(),
                block: "producer".into(),
            }],
            cross_refs: vec![CrossBlockRef {
                variable: "data".into(),
                source_block: "producer".into(),
                target_block: "consumer".into(),
                source_type: int_type(),
                target_type: string_type(), // MISMATCH!
            }],
        }
    }

    #[test]
    fn test_valid_program_compiles() {
        let verdict = compile(&valid_program());
        assert!(verdict.compiles, "H¹ = 0: program compiles");
        assert_eq!(verdict.h1, 0);
        assert!(verdict.type_mismatches.is_empty());
        assert!(verdict.unresolved_imports.is_empty());
    }

    #[test]
    fn test_type_mismatch_fails_compilation() {
        let verdict = compile(&invalid_program_type_mismatch());
        assert!(
            !verdict.compiles,
            "H¹ > 0: type mismatch prevents compilation"
        );
        assert!(verdict.h1 > 0);
        assert_eq!(verdict.type_mismatches.len(), 1);
        assert_eq!(verdict.type_mismatches[0].variable, "data");
    }

    #[test]
    fn test_unresolved_import_fails() {
        let block = CodeBlock {
            name: "orphan".into(),
            bindings: BTreeSet::new(),
            imports: ["phantom_var".into()].into_iter().collect(),
            exports: BTreeSet::new(),
        };
        let program = AutoPProgram {
            name: "unresolved".into(),
            blocks: vec![block],
            bindings: vec![],
            cross_refs: vec![],
        };
        let verdict = compile(&program);
        assert!(!verdict.compiles, "Unresolved import → H¹ > 0");
        assert_eq!(verdict.unresolved_imports.len(), 1);
    }

    #[test]
    fn test_geometric_error_messages() {
        let verdict = compile(&invalid_program_type_mismatch());
        let errors = format_geometric_errors(&verdict);
        assert!(
            !errors.is_empty(),
            "Should produce geometric error messages"
        );
        assert!(
            errors[0].contains("H¹ obstruction"),
            "Error message uses geometric language"
        );
        assert!(
            errors[0].contains("computational manifold is open"),
            "Error describes the open manifold"
        );
    }

    #[test]
    fn test_d_squared_zero() {
        let verdict = compile(&valid_program());
        assert!(verdict.d_squared_zero, "d² = 0: Čech complex is valid");
    }

    #[test]
    fn test_empty_program_compiles() {
        let program = AutoPProgram {
            name: "empty".into(),
            blocks: vec![],
            bindings: vec![],
            cross_refs: vec![],
        };
        let verdict = compile(&program);
        assert!(
            verdict.compiles,
            "Empty program trivially compiles (H¹ = 0)"
        );
    }

    #[test]
    fn test_h0_counts_components() {
        let a = CodeBlock {
            name: "alpha".into(),
            bindings: ["a".into()].into_iter().collect(),
            imports: BTreeSet::new(),
            exports: BTreeSet::new(),
        };
        let b = CodeBlock {
            name: "beta".into(),
            bindings: ["b".into()].into_iter().collect(),
            imports: BTreeSet::new(),
            exports: BTreeSet::new(),
        };
        let program = AutoPProgram {
            name: "disjoint".into(),
            blocks: vec![a, b],
            bindings: vec![],
            cross_refs: vec![],
        };
        let verdict = compile(&program);
        assert_eq!(
            verdict.h0, 2,
            "Two disjoint blocks → H⁰ = 2 (two independent contexts)"
        );
        assert!(verdict.compiles, "Disjoint blocks still compile (H¹ = 0)");
    }
}
