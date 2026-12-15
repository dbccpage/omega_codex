// --- begin source: omega_engine_v0/expressibility.rs bytes=17079 sha256=9946732ed7fd2f90a1a78114d0ab43b6bca57fce97ee52d067e49d6d32eae037
//! Expressibility Analysis for Substrate Evolution
//!
//! The core of the auto-poietic loop: given a mathematical structure,
//! determine whether it can be expressed in the current computational
//! substrate, and if not, propose extensions.
//!
//! # The Expressibility Question
//!
//! For mathematical structure M and substrate S:
//! - Can S express M directly?
//! - Can S express M with workarounds?
//! - Does S need extension to express M?
//!
//! # Integration
//!
//! The substrate-architect agent uses this module to evaluate
//! proposals from meta-9-fsp and design appropriate responses.

use serde::{Deserialize, Serialize};

/// Mathematical structures that may need computational expression
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum MathStructure {
    /// Basic algebraic structure (group, ring, field, etc.)
    Algebraic {
        name: String,
        operations: Vec<String>,
        axioms: Vec<String>,
    },

    /// Category-theoretic structure
    Categorical {
        name: String,
        objects: String,       // Description of object type
        morphisms: String,     // Description of morphism type
        structure: Vec<String>, // Additional structure (products, exponentials, etc.)
    },

    /// Type-theoretic feature
    TypeTheoretic {
        name: String,
        feature: TypeFeature,
    },

    /// Graded/filtered structure
    Graded {
        name: String,
        grading_monoid: String, // What the grades come from (Z, Z₂, R, etc.)
        base_structure: Box<MathStructure>,
    },

    /// Homological structure
    Homological {
        name: String,
        chain_type: String,    // Chain complex, cochain complex, etc.
        coefficient_ring: String,
    },

    /// Topological/geometric structure
    Topological {
        name: String,
        base_space: String,
        structure_sheaf: Option<String>,
    },

    /// FSP-specific structure
    FermionSignProblem {
        component: FSPComponent,
    },

    /// Custom structure (for extensibility)
    Custom {
        name: String,
        description: String,
        requirements: Vec<String>,
    },
}

/// Type-theoretic features that may be needed
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum TypeFeature {
    /// Higher-kinded types: Functor<F>
    HigherKindedTypes,

    /// Dependent types: Π(x:A).B(x)
    DependentTypes,

    /// Universe polymorphism: Type : Type
    UniversePolymorphism,

    /// Effect tracking in types
    EffectSystem,

    /// Linear/affine types with explicit tracking
    LinearTypes,

    /// Refinement types: {x:Int | x > 0}
    RefinementTypes,

    /// Graded modal types: □_r A
    GradedModalTypes,

    /// Row polymorphism (for extensible records/effects)
    RowPolymorphism,

    /// GADTs (already partially in Rust)
    GADTs,

    /// Type families / type-level computation
    TypeFamilies,
}

/// FSP-specific components
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum FSPComponent {
    /// Z₂ grading for fermion parity
    FermionParity,

    /// Sign accumulation tracking
    SignAccumulation,

    /// Grassmann algebra operations
    GrassmannAlgebra,

    /// Cohomology computations
    Cohomology { degree: u32 },

    /// Path integral formalism
    PathIntegral,

    /// Lefschetz thimbles
    LefschetzThimbles,

    /// Coend-based sign analysis
    CoendSign,
}

/// Result of expressibility analysis
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum ExpressibilityVerdict {
    /// Structure is directly expressible in current substrate
    Direct {
        how: String,
        existing_module: Option<String>,
    },

    /// Expressible via runtime checks and assertions
    RuntimeChecks {
        checks: Vec<String>,
        overhead: RuntimeOverhead,
    },

    /// Expressible via Rust macros (proc_macro)
    MacroExpansion {
        macro_type: MacroType,
        specification: String,
    },

    /// Requires embedded DSL
    EmbeddedDSL {
        dsl_pattern: DSLPattern,
        syntax: String,
        semantics: String,
    },

    /// Requires transpilation from richer language
    Transpile {
        source_language: SourceLanguage,
        extraction_method: String,
    },

    /// Requires fundamentally new substrate
    NewSubstrate {
        specification: SubstrateSpec,
        justification: String,
        effort_estimate: EffortLevel,
    },

    /// Structure is not computationally meaningful
    NotComputable {
        reason: String,
    },
}

/// Runtime overhead classification
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum RuntimeOverhead {
    /// Negligible: simple assertions
    Negligible,
    /// Linear: O(n) checks
    Linear,
    /// Polynomial: O(n^k) checks
    Polynomial(u32),
    /// Exponential: not practical
    Exponential,
}

/// Macro types for code generation
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum MacroType {
    /// Declarative macro (macro_rules!)
    Declarative,
    /// Derive macro (#[derive(...)])
    Derive,
    /// Attribute macro (#[attr])
    Attribute,
    /// Function-like procedural macro
    ProcMacro,
}

/// DSL patterns for embedding
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum DSLPattern {
    /// Free monad: syntax as data, interpretation as algebra
    FreeMonad,
    /// Tagless final: syntax as typeclass, multiple interpretations
    TaglessFinal,
    /// GADT-based: type-safe syntax with phantom types
    GADTBased,
    /// Quoted DSL: quasi-quotation with splicing
    Quoted,
}

/// Source languages for transpilation
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum SourceLanguage {
    /// Lean 4 (dependent types, tactics, metaprogramming)
    Lean4,
    /// Agda (dependent types, cubical features)
    Agda,
    /// Coq (proof assistant, extraction)
    Coq,
    /// Idris 2 (dependent types, effects)
    Idris2,
    /// F* (effects, refinements, proofs)
    FStar,
    /// Custom DSL designed for this purpose
    CustomDSL(String),
}

/// Specification for a new substrate
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SubstrateSpec {
    /// Name of the proposed substrate
    pub name: String,

    /// Core type system features
    pub type_features: Vec<TypeFeature>,

    /// Evaluation strategy
    pub evaluation: EvaluationStrategy,

    /// Target backend
    pub backend: CompilationTarget,

    /// Key innovations over current substrate
    pub innovations: Vec<String>,
}

/// Evaluation strategies
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum EvaluationStrategy {
    /// Strict (call-by-value)
    Strict,
    /// Lazy (call-by-need)
    Lazy,
    /// Call-by-push-value (subsumes both)
    CBPV,
    /// Linear (resource-aware)
    Linear,
}

/// Compilation targets
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum CompilationTarget {
    /// Compile to Rust
    Rust,
    /// Compile to LLVM IR
    LLVM,
    /// Compile to WebAssembly
    Wasm,
    /// Interpreted (for prototyping)
    Interpreted,
}

/// Effort level estimates
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum EffortLevel {
    /// Days of work
    Minor,
    /// Weeks of work
    Moderate,
    /// Months of work
    Significant,
    /// Major undertaking (years / research project)
    Major,
}

/// Proposal for substrate extension
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SubstrateProposal {
    /// What mathematical structure this addresses
    pub target_structure: MathStructure,

    /// The proposed solution
    pub solution: ExpressibilityVerdict,

    /// Prerequisites (other structures that must be expressible first)
    pub prerequisites: Vec<MathStructure>,

    /// Estimated effort
    pub effort: EffortLevel,

    /// Risk assessment
    pub risks: Vec<String>,

    /// Success criteria
    pub success_criteria: Vec<String>,
}

/// Analyze expressibility of a mathematical structure in current substrate
pub fn analyze_expressibility(structure: &MathStructure) -> ExpressibilityVerdict {
    match structure {
        MathStructure::Algebraic { name, .. } => {
            // Most algebraic structures are expressible via traits
            ExpressibilityVerdict::Direct {
                how: format!("Implement {} as Rust traits with associated types", name),
                existing_module: Some("catkit".to_string()),
            }
        }

        MathStructure::TypeTheoretic { feature, .. } => analyze_type_feature(feature),

        MathStructure::Graded {
            grading_monoid,
            base_structure,
            ..
        } => {
            if grading_monoid == "Z2" {
                // Z₂ grading is expressible via our graded_modal module
                ExpressibilityVerdict::Direct {
                    how: "Use substrate::graded_modal::Parity".to_string(),
                    existing_module: Some("catkit/substrate/graded_modal.rs".to_string()),
                }
            } else {
                // Other gradings may need DSL
                ExpressibilityVerdict::EmbeddedDSL {
                    dsl_pattern: DSLPattern::TaglessFinal,
                    syntax: format!("Graded DSL over {}", grading_monoid),
                    semantics: format!(
                        "Interpret graded operations over base: {:?}",
                        base_structure
                    ),
                }
            }
        }

        MathStructure::FermionSignProblem { component } => analyze_fsp_component(component),

        MathStructure::Homological { name, .. } => {
            // Chain complexes expressible but cohomology computation needs DSL
            ExpressibilityVerdict::EmbeddedDSL {
                dsl_pattern: DSLPattern::FreeMonad,
                syntax: format!("{} as free algebra", name),
                semantics: "Interpret via boundary/coboundary operators".to_string(),
            }
        }

        MathStructure::Categorical { structure, .. } => {
            if structure.iter().any(|s| s.contains("exponential")) {
                // Exponentials (function objects) need HKT
                ExpressibilityVerdict::MacroExpansion {
                    macro_type: MacroType::ProcMacro,
                    specification: "Generate exponential object witnesses via proc_macro"
                        .to_string(),
                }
            } else {
                ExpressibilityVerdict::Direct {
                    how: "Standard categorical encoding via traits".to_string(),
                    existing_module: Some("catkit".to_string()),
                }
            }
        }

        _ => ExpressibilityVerdict::RuntimeChecks {
            checks: vec!["Generic runtime validation".to_string()],
            overhead: RuntimeOverhead::Linear,
        },
    }
}

/// Analyze type-theoretic feature expressibility
fn analyze_type_feature(feature: &TypeFeature) -> ExpressibilityVerdict {
    match feature {
        TypeFeature::HigherKindedTypes => ExpressibilityVerdict::MacroExpansion {
            macro_type: MacroType::ProcMacro,
            specification: "HKT simulation via associated type families".to_string(),
        },

        TypeFeature::DependentTypes => ExpressibilityVerdict::Transpile {
            source_language: SourceLanguage::Lean4,
            extraction_method: "Lean 4 → Rust extraction via custom backend".to_string(),
        },

        TypeFeature::UniversePolymorphism => ExpressibilityVerdict::NewSubstrate {
            specification: SubstrateSpec {
                name: "Anomalon-Lang".to_string(),
                type_features: vec![
                    TypeFeature::DependentTypes,
                    TypeFeature::UniversePolymorphism,
                ],
                evaluation: EvaluationStrategy::CBPV,
                backend: CompilationTarget::Rust,
                innovations: vec![
                    "Universe polymorphism".to_string(),
                    "Type : Type hierarchy".to_string(),
                ],
            },
            justification: "Universe polymorphism fundamentally incompatible with Rust's type system".to_string(),
            effort_estimate: EffortLevel::Major,
        },

        TypeFeature::EffectSystem => ExpressibilityVerdict::EmbeddedDSL {
            dsl_pattern: DSLPattern::TaglessFinal,
            syntax: "Effect rows via traits".to_string(),
            semantics: "Algebraic effects with handlers".to_string(),
        },

        TypeFeature::LinearTypes => ExpressibilityVerdict::Direct {
            how: "Rust's ownership system IS linear/affine types".to_string(),
            existing_module: None,
        },

        TypeFeature::GradedModalTypes => ExpressibilityVerdict::Direct {
            how: "Use substrate::graded_modal module".to_string(),
            existing_module: Some("catkit/substrate/graded_modal.rs".to_string()),
        },

        _ => ExpressibilityVerdict::RuntimeChecks {
            checks: vec!["Feature partially available".to_string()],
            overhead: RuntimeOverhead::Negligible,
        },
    }
}

/// Analyze FSP component expressibility
fn analyze_fsp_component(component: &FSPComponent) -> ExpressibilityVerdict {
    match component {
        FSPComponent::FermionParity => ExpressibilityVerdict::Direct {
            how: "Use substrate::graded_modal::Parity".to_string(),
            existing_module: Some("catkit/substrate/graded_modal.rs".to_string()),
        },

        FSPComponent::SignAccumulation => ExpressibilityVerdict::Direct {
            how: "Use substrate::effect_system::SignEffectHandler".to_string(),
            existing_module: Some("catkit/substrate/effect_system.rs".to_string()),
        },

        FSPComponent::GrassmannAlgebra => ExpressibilityVerdict::EmbeddedDSL {
            dsl_pattern: DSLPattern::TaglessFinal,
            syntax: "GrassmannSym trait with generators and wedge product".to_string(),
            semantics: "Multiple interpreters: Evaluator, SignExtractor, etc.".to_string(),
        },

        FSPComponent::Cohomology { degree } => {
            if *degree <= 2 {
                ExpressibilityVerdict::Direct {
                    how: format!("H^{} computation via existing catkit modules", degree),
                    existing_module: Some("catkit/single_obstruction".to_string()),
                }
            } else {
                ExpressibilityVerdict::EmbeddedDSL {
                    dsl_pattern: DSLPattern::FreeMonad,
                    syntax: "Spectral sequence DSL".to_string(),
                    semantics: format!("Compute H^{} via spectral sequences", degree),
                }
            }
        }

        FSPComponent::PathIntegral => ExpressibilityVerdict::EmbeddedDSL {
            dsl_pattern: DSLPattern::FreeMonad,
            syntax: "Path integral as formal sum over configurations".to_string(),
            semantics: "Symbolic computation with sign tracking".to_string(),
        },

        FSPComponent::LefschetzThimbles => ExpressibilityVerdict::Direct {
            how: "Use existing lefschetz_thimble.rs module".to_string(),
            existing_module: Some("engines/lefschetz_thimble.rs".to_string()),
        },

        FSPComponent::CoendSign => ExpressibilityVerdict::Direct {
            how: "Use existing coend_sign.rs module".to_string(),
            existing_module: Some("engines/coend_sign.rs".to_string()),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fsp_parity_expressible() {
        let structure = MathStructure::FermionSignProblem {
            component: FSPComponent::FermionParity,
        };
        let verdict = analyze_expressibility(&structure);
        assert!(matches!(verdict, ExpressibilityVerdict::Direct { .. }));
    }

    #[test]
    fn test_dependent_types_need_transpilation() {
        let structure = MathStructure::TypeTheoretic {
            name: "Dependent types".to_string(),
            feature: TypeFeature::DependentTypes,
        };
        let verdict = analyze_expressibility(&structure);
        assert!(matches!(verdict, ExpressibilityVerdict::Transpile { .. }));
    }

    #[test]
    fn test_linear_types_direct() {
        let structure = MathStructure::TypeTheoretic {
            name: "Linear types".to_string(),
            feature: TypeFeature::LinearTypes,
        };
        let verdict = analyze_expressibility(&structure);
        assert!(matches!(verdict, ExpressibilityVerdict::Direct { .. }));
    }
}
// --- end source: omega_engine_v0/expressibility.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__theory__ontology__expressibility.rs bytes=17063 sha256=ffd265b5c244ac50222ac5e1b216c71ae39dea8d6488c2daca85b27e82a26c78
//! Expressibility Analysis for Substrate Evolution
//!
//! The core of the auto-poietic loop: given a mathematical structure,
//! determine whether it can be expressed in the current computational
//! substrate, and if not, propose extensions.
//!
//! # The Expressibility Question
//!
//! For mathematical structure M and substrate S:
//! - Can S express M directly?
//! - Can S express M with workarounds?
//! - Does S need extension to express M?
//!
//! # Integration
//!
//! The substrate-architect agent uses this module to evaluate
//! proposals from meta-9-fsp and design appropriate responses.

use serde::{Deserialize, Serialize};

/// Mathematical structures that may need computational expression
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum MathStructure {
    /// Basic algebraic structure (group, ring, field, etc.)
    Algebraic {
        name: String,
        operations: Vec<String>,
        axioms: Vec<String>,
    },

    /// Category-theoretic structure
    Categorical {
        name: String,
        objects: String,        // Description of object type
        morphisms: String,      // Description of morphism type
        structure: Vec<String>, // Additional structure (products, exponentials, etc.)
    },

    /// Type-theoretic feature
    TypeTheoretic { name: String, feature: TypeFeature },

    /// Graded/filtered structure
    Graded {
        name: String,
        grading_monoid: String, // What the grades come from (Z, Z₂, R, etc.)
        base_structure: Box<MathStructure>,
    },

    /// Homological structure
    Homological {
        name: String,
        chain_type: String, // Chain complex, cochain complex, etc.
        coefficient_ring: String,
    },

    /// Topological/geometric structure
    Topological {
        name: String,
        base_space: String,
        structure_sheaf: Option<String>,
    },

    /// FSP-specific structure
    FermionSignProblem { component: FSPComponent },

    /// Custom structure (for extensibility)
    Custom {
        name: String,
        description: String,
        requirements: Vec<String>,
    },
}

/// Type-theoretic features that may be needed
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum TypeFeature {
    /// Higher-kinded types: Functor<F>
    HigherKindedTypes,

    /// Dependent types: Π(x:A).B(x)
    DependentTypes,

    /// Universe polymorphism: Type : Type
    UniversePolymorphism,

    /// Effect tracking in types
    EffectSystem,

    /// Linear/affine types with explicit tracking
    LinearTypes,

    /// Refinement types: {x:Int | x > 0}
    RefinementTypes,

    /// Graded modal types: □_r A
    GradedModalTypes,

    /// Row polymorphism (for extensible records/effects)
    RowPolymorphism,

    /// GADTs (already partially in Rust)
    GADTs,

    /// Type families / type-level computation
    TypeFamilies,
}

/// FSP-specific components
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum FSPComponent {
    /// Z₂ grading for fermion parity
    FermionParity,

    /// Sign accumulation tracking
    SignAccumulation,

    /// Grassmann algebra operations
    GrassmannAlgebra,

    /// Cohomology computations
    Cohomology { degree: u32 },

    /// Path integral formalism
    PathIntegral,

    /// Lefschetz thimbles
    LefschetzThimbles,

    /// Coend-based sign analysis
    CoendSign,
}

/// Result of expressibility analysis
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum ExpressibilityVerdict {
    /// Structure is directly expressible in current substrate
    Direct {
        how: String,
        existing_module: Option<String>,
    },

    /// Expressible via runtime checks and assertions
    RuntimeChecks {
        checks: Vec<String>,
        overhead: RuntimeOverhead,
    },

    /// Expressible via Rust macros (proc_macro)
    MacroExpansion {
        macro_type: MacroType,
        specification: String,
    },

    /// Requires embedded DSL
    EmbeddedDSL {
        dsl_pattern: DSLPattern,
        syntax: String,
        semantics: String,
    },

    /// Requires transpilation from richer language
    Transpile {
        source_language: SourceLanguage,
        extraction_method: String,
    },

    /// Requires fundamentally new substrate
    NewSubstrate {
        specification: SubstrateSpec,
        justification: String,
        effort_estimate: EffortLevel,
    },

    /// Structure is not computationally meaningful
    NotComputable { reason: String },
}

/// Runtime overhead classification
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum RuntimeOverhead {
    /// Negligible: simple assertions
    Negligible,
    /// Linear: O(n) checks
    Linear,
    /// Polynomial: O(n^k) checks
    Polynomial(u32),
    /// Exponential: not practical
    Exponential,
}

/// Macro types for code generation
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum MacroType {
    /// Declarative macro (macro_rules!)
    Declarative,
    /// Derive macro (#[derive(...)])
    Derive,
    /// Attribute macro (#[attr])
    Attribute,
    /// Function-like procedural macro
    ProcMacro,
}

/// DSL patterns for embedding
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum DSLPattern {
    /// Free monad: syntax as data, interpretation as algebra
    FreeMonad,
    /// Tagless final: syntax as typeclass, multiple interpretations
    TaglessFinal,
    /// GADT-based: type-safe syntax with phantom types
    GADTBased,
    /// Quoted DSL: quasi-quotation with splicing
    Quoted,
}

/// Source languages for transpilation
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum SourceLanguage {
    /// Lean 4 (dependent types, tactics, metaprogramming)
    Lean4,
    /// Agda (dependent types, cubical features)
    Agda,
    /// Coq (proof assistant, extraction)
    Coq,
    /// Idris 2 (dependent types, effects)
    Idris2,
    /// F* (effects, refinements, proofs)
    FStar,
    /// Custom DSL designed for this purpose
    CustomDSL(String),
}

/// Specification for a new substrate
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SubstrateSpec {
    /// Name of the proposed substrate
    pub name: String,

    /// Core type system features
    pub type_features: Vec<TypeFeature>,

    /// Evaluation strategy
    pub evaluation: EvaluationStrategy,

    /// Target backend
    pub backend: CompilationTarget,

    /// Key innovations over current substrate
    pub innovations: Vec<String>,
}

/// Evaluation strategies
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum EvaluationStrategy {
    /// Strict (call-by-value)
    Strict,
    /// Lazy (call-by-need)
    Lazy,
    /// Call-by-push-value (subsumes both)
    CBPV,
    /// Linear (resource-aware)
    Linear,
}

/// Compilation targets
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum CompilationTarget {
    /// Compile to Rust
    Rust,
    /// Compile to LLVM IR
    LLVM,
    /// Compile to WebAssembly
    Wasm,
    /// Interpreted (for prototyping)
    Interpreted,
}

/// Effort level estimates
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum EffortLevel {
    /// Days of work
    Minor,
    /// Weeks of work
    Moderate,
    /// Months of work
    Significant,
    /// Major undertaking (years / research project)
    Major,
}

/// Proposal for substrate extension
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SubstrateProposal {
    /// What mathematical structure this addresses
    pub target_structure: MathStructure,

    /// The proposed solution
    pub solution: ExpressibilityVerdict,

    /// Prerequisites (other structures that must be expressible first)
    pub prerequisites: Vec<MathStructure>,

    /// Estimated effort
    pub effort: EffortLevel,

    /// Risk assessment
    pub risks: Vec<String>,

    /// Success criteria
    pub success_criteria: Vec<String>,
}

/// Analyze expressibility of a mathematical structure in current substrate
pub fn analyze_expressibility(structure: &MathStructure) -> ExpressibilityVerdict {
    match structure {
        MathStructure::Algebraic { name, .. } => {
            // Most algebraic structures are expressible via traits
            ExpressibilityVerdict::Direct {
                how: format!("Implement {} as Rust traits with associated types", name),
                existing_module: Some("catkit".to_string()),
            }
        }

        MathStructure::TypeTheoretic { feature, .. } => analyze_type_feature(feature),

        MathStructure::Graded {
            grading_monoid,
            base_structure,
            ..
        } => {
            if grading_monoid == "Z2" {
                // Z₂ grading is expressible via our graded_modal module
                ExpressibilityVerdict::Direct {
                    how: "Use substrate::graded_modal::Parity".to_string(),
                    existing_module: Some("catkit/substrate/graded_modal.rs".to_string()),
                }
            } else {
                // Other gradings may need DSL
                ExpressibilityVerdict::EmbeddedDSL {
                    dsl_pattern: DSLPattern::TaglessFinal,
                    syntax: format!("Graded DSL over {}", grading_monoid),
                    semantics: format!(
                        "Interpret graded operations over base: {:?}",
                        base_structure
                    ),
                }
            }
        }

        MathStructure::FermionSignProblem { component } => analyze_fsp_component(component),

        MathStructure::Homological { name, .. } => {
            // Chain complexes expressible but cohomology computation needs DSL
            ExpressibilityVerdict::EmbeddedDSL {
                dsl_pattern: DSLPattern::FreeMonad,
                syntax: format!("{} as free algebra", name),
                semantics: "Interpret via boundary/coboundary operators".to_string(),
            }
        }

        MathStructure::Categorical { structure, .. } => {
            if structure.iter().any(|s| s.contains("exponential")) {
                // Exponentials (function objects) need HKT
                ExpressibilityVerdict::MacroExpansion {
                    macro_type: MacroType::ProcMacro,
                    specification: "Generate exponential object witnesses via proc_macro"
                        .to_string(),
                }
            } else {
                ExpressibilityVerdict::Direct {
                    how: "Standard categorical encoding via traits".to_string(),
                    existing_module: Some("catkit".to_string()),
                }
            }
        }

        _ => ExpressibilityVerdict::RuntimeChecks {
            checks: vec!["Generic runtime validation".to_string()],
            overhead: RuntimeOverhead::Linear,
        },
    }
}

/// Analyze type-theoretic feature expressibility
fn analyze_type_feature(feature: &TypeFeature) -> ExpressibilityVerdict {
    match feature {
        TypeFeature::HigherKindedTypes => ExpressibilityVerdict::MacroExpansion {
            macro_type: MacroType::ProcMacro,
            specification: "HKT simulation via associated type families".to_string(),
        },

        TypeFeature::DependentTypes => ExpressibilityVerdict::Transpile {
            source_language: SourceLanguage::Lean4,
            extraction_method: "Lean 4 → Rust extraction via custom backend".to_string(),
        },

        TypeFeature::UniversePolymorphism => ExpressibilityVerdict::NewSubstrate {
            specification: SubstrateSpec {
                name: "Anomalon-Lang".to_string(),
                type_features: vec![
                    TypeFeature::DependentTypes,
                    TypeFeature::UniversePolymorphism,
                ],
                evaluation: EvaluationStrategy::CBPV,
                backend: CompilationTarget::Rust,
                innovations: vec![
                    "Universe polymorphism".to_string(),
                    "Type : Type hierarchy".to_string(),
                ],
            },
            justification:
                "Universe polymorphism fundamentally incompatible with Rust's type system"
                    .to_string(),
            effort_estimate: EffortLevel::Major,
        },

        TypeFeature::EffectSystem => ExpressibilityVerdict::EmbeddedDSL {
            dsl_pattern: DSLPattern::TaglessFinal,
            syntax: "Effect rows via traits".to_string(),
            semantics: "Algebraic effects with handlers".to_string(),
        },

        TypeFeature::LinearTypes => ExpressibilityVerdict::Direct {
            how: "Rust's ownership system IS linear/affine types".to_string(),
            existing_module: None,
        },

        TypeFeature::GradedModalTypes => ExpressibilityVerdict::Direct {
            how: "Use substrate::graded_modal module".to_string(),
            existing_module: Some("catkit/substrate/graded_modal.rs".to_string()),
        },

        _ => ExpressibilityVerdict::RuntimeChecks {
            checks: vec!["Feature partially available".to_string()],
            overhead: RuntimeOverhead::Negligible,
        },
    }
}

/// Analyze FSP component expressibility
fn analyze_fsp_component(component: &FSPComponent) -> ExpressibilityVerdict {
    match component {
        FSPComponent::FermionParity => ExpressibilityVerdict::Direct {
            how: "Use substrate::graded_modal::Parity".to_string(),
            existing_module: Some("catkit/substrate/graded_modal.rs".to_string()),
        },

        FSPComponent::SignAccumulation => ExpressibilityVerdict::Direct {
            how: "Use substrate::effect_system::SignEffectHandler".to_string(),
            existing_module: Some("catkit/substrate/effect_system.rs".to_string()),
        },

        FSPComponent::GrassmannAlgebra => ExpressibilityVerdict::EmbeddedDSL {
            dsl_pattern: DSLPattern::TaglessFinal,
            syntax: "GrassmannSym trait with generators and wedge product".to_string(),
            semantics: "Multiple interpreters: Evaluator, SignExtractor, etc.".to_string(),
        },

        FSPComponent::Cohomology { degree } => {
            if *degree <= 2 {
                ExpressibilityVerdict::Direct {
                    how: format!("H^{} computation via existing catkit modules", degree),
                    existing_module: Some("catkit/single_obstruction".to_string()),
                }
            } else {
                ExpressibilityVerdict::EmbeddedDSL {
                    dsl_pattern: DSLPattern::FreeMonad,
                    syntax: "Spectral sequence DSL".to_string(),
                    semantics: format!("Compute H^{} via spectral sequences", degree),
                }
            }
        }

        FSPComponent::PathIntegral => ExpressibilityVerdict::EmbeddedDSL {
            dsl_pattern: DSLPattern::FreeMonad,
            syntax: "Path integral as formal sum over configurations".to_string(),
            semantics: "Symbolic computation with sign tracking".to_string(),
        },

        FSPComponent::LefschetzThimbles => ExpressibilityVerdict::Direct {
            how: "Use existing lefschetz_thimble.rs module".to_string(),
            existing_module: Some("engines/lefschetz_thimble.rs".to_string()),
        },

        FSPComponent::CoendSign => ExpressibilityVerdict::Direct {
            how: "Use existing coend_sign.rs module".to_string(),
            existing_module: Some("engines/coend_sign.rs".to_string()),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fsp_parity_expressible() {
        let structure = MathStructure::FermionSignProblem {
            component: FSPComponent::FermionParity,
        };
        let verdict = analyze_expressibility(&structure);
        assert!(matches!(verdict, ExpressibilityVerdict::Direct { .. }));
    }

    #[test]
    fn test_dependent_types_need_transpilation() {
        let structure = MathStructure::TypeTheoretic {
            name: "Dependent types".to_string(),
            feature: TypeFeature::DependentTypes,
        };
        let verdict = analyze_expressibility(&structure);
        assert!(matches!(verdict, ExpressibilityVerdict::Transpile { .. }));
    }

    #[test]
    fn test_linear_types_direct() {
        let structure = MathStructure::TypeTheoretic {
            name: "Linear types".to_string(),
            feature: TypeFeature::LinearTypes,
        };
        let verdict = analyze_expressibility(&structure);
        assert!(matches!(verdict, ExpressibilityVerdict::Direct { .. }));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__theory__ontology__expressibility.rs
