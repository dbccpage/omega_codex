// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_18__chinese_room.rs bytes=10482 sha256=e897eb86994dce5eebdb6dac92bc229c31bb2875b3d569659d9658368dea28f5
//! --- yaml
//! title: chinese_room
//! lambda: L071_18
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Searle's Chinese Room as Syntax/Semantics Obstruction
//! substrate: Rust
//! ---
//!
//! # L071_18 — The Chinese Room Argument (Searle)
//!
//! **Bounty 553:** Prove that syntactic manipulation (internal morphism
//! application) does not entail semantic understanding (global section in
//! the meaning topos) — or disprove by showing sufficient syntactic
//! complexity forces emergent semantics via Kan extension.
//!
//! ## The Category
//!
//! **Syntax Category:** $\mathbf{Syn}$ — objects are symbol strings,
//! morphisms are rewrite rules (production rules, lookup tables).
//!
//! **Semantics Topos:** $\mathbf{Sem}$ — objects are meaning-contexts,
//! morphisms are entailment relations. The meaning topos has a
//! subobject classifier Ω for truth.
//!
//! **The Room Functor:** $R: \mathbf{Syn} \to \mathbf{Syn}$ — the Chinese Room
//! is an endofunctor on the syntax category. It applies rules without
//! accessing $\mathbf{Sem}$.
//!
//! **Interpretation Functor:** $I: \mathbf{Syn} \to \mathbf{Sem}$ — maps
//! symbol strings to their meanings (if they have any).
//!
//! ## The Theorem
//!
//! **Searle's Claim:** $I$ does NOT factor through $R$. That is,
//! there is no natural transformation $\eta: R \Rightarrow I$ because
//! $R$ is an endofunctor on $\mathbf{Syn}$ while $I$ lands in $\mathbf{Sem}$.
//!
//! **The Kan Extension Counterargument:** If $\mathbf{Syn}$ is rich enough,
//! the left Kan extension $\mathrm{Lan}_J I$ along the inclusion
//! $J: \mathbf{Syn} \hookrightarrow \mathbf{Sem+Syn}$ might produce
//! emergent semantics — but this requires the inclusion to be *dense*,
//! which Searle denies.
//!
//! ## The Obstruction
//!
//! The Chinese Room is a **non-trivial H¹ in the syntax-semantics fibration.**
//! The fiber over each syntactic string is its set of possible meanings.
//! The Room functor R acts on the base (syntax) without lifting to fibers
//! (semantics). This is precisely the "no section lift" obstruction.
//!
//! ## Tower bridges
//! ```text
//! down → L071 (Topos Theory: meaning topos, subobject classifier)
//! down → L060 (Category Theory: Kan extension)
//! peer → L071_17 (Eternal Recurrence: existential manifold)
//! peer → L071_6 (Falsifiability: observation site)
//! ```

use std::collections::BTreeMap;

// ============================================================================
// Core Types
// ============================================================================

/// A symbol string in the syntax category.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SyntacticString(pub String);

/// A meaning in the semantics topos.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Meaning(pub String);

/// A rewrite rule: a morphism in Syn.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteRule {
    pub input_pattern: String,
    pub output_pattern: String,
}

/// The Chinese Room: an endofunctor R: Syn → Syn.
/// Applies rewrite rules mechanically without semantic access.
#[derive(Debug, Clone)]
pub struct ChineseRoom {
    pub rules: Vec<RewriteRule>,
}

/// The Interpretation functor I: Syn → Sem.
/// Maps syntactic strings to meanings (when they exist).
#[derive(Debug, Clone)]
pub struct InterpretationFunctor {
    pub mappings: BTreeMap<SyntacticString, Meaning>,
}

/// Whether a natural transformation η: R ⇒ I exists.
#[derive(Debug, Clone)]
pub struct NaturalityVerdict {
    /// Does the Room's output have the same meaning as the input?
    pub preserves_meaning: bool,
    /// Strings where R(s) has a different meaning than I(s).
    pub meaning_failures: Vec<SyntacticString>,
    /// H¹ obstruction: measures the syntax-semantics gap.
    pub h1_obstruction: f64,
}

/// Kan extension analysis.
#[derive(Debug, Clone)]
pub struct KanExtensionVerdict {
    /// Is the inclusion J: Syn ↪ Sem+Syn dense?
    pub inclusion_is_dense: bool,
    /// If dense, emergent semantics exists via Lan_J I.
    pub emergent_semantics: bool,
    /// Coverage ratio: |I(Syn)| / |Sem|.
    pub coverage_ratio: f64,
}

// ============================================================================
// The Room Functor R
// ============================================================================

impl ChineseRoom {
    /// Apply the room functor: R(s) = result of applying all matching rules.
    ///
    /// The Room is purely syntactic: it pattern-matches and rewrites.
    /// No access to the meaning functor I.
    pub fn process(&self, input: &SyntacticString) -> SyntacticString {
        self.rules.iter().fold(input.clone(), |acc, rule| {
            SyntacticString(acc.0.replace(&rule.input_pattern, &rule.output_pattern))
        })
    }
}

// ============================================================================
// The Naturality Test
// ============================================================================

/// **Theorem (Searle's Claim):**
///
/// The Chinese Room functor R: Syn → Syn does NOT lift to a natural
/// transformation η: R ⇒ I because:
///
/// 1. R is an endofunctor on Syn (syntax → syntax).
/// 2. I maps Syn → Sem (syntax → semantics).
/// 3. For η to exist, the following square must commute for all f: s → s':
///
///    ```
///    R(s) ──η_s──→ I(s)
///     │               │
///    R(f)            I(f)
///     ↓               ↓
///    R(s') ─η_{s'}─→ I(s')
///    ```
///
/// 4. R cannot make the square commute because it has no access to I.
///    The meaning of R(s) may be completely unrelated to I(s).
///
/// **H¹ interpretation:** The syntax-semantics fibration π: Syn×Sem → Syn
/// has fiber Sem over each string. R acts on the base without lifting
/// to fibers. The obstruction to finding a lift is precisely H¹(Syn, π*Sem).
pub fn verify_naturality(
    room: &ChineseRoom,
    interpretation: &InterpretationFunctor,
    test_strings: &[SyntacticString],
) -> NaturalityVerdict {
    let failures: Vec<SyntacticString> = test_strings
        .iter()
        .filter(|s| {
            let room_output = room.process(s);
            let meaning_of_input = interpretation.mappings.get(s);
            let meaning_of_output = interpretation.mappings.get(&room_output);
            // η is natural iff I(R(s)) = I(s) — the room preserves meaning
            meaning_of_input != meaning_of_output
        })
        .cloned()
        .collect();

    let preserves = failures.is_empty();
    let total = test_strings.len().max(1) as f64;
    let fail_ratio = failures.len() as f64 / total;

    NaturalityVerdict {
        preserves_meaning: preserves,
        meaning_failures: failures,
        h1_obstruction: fail_ratio,
    }
}

/// **Counterargument (Kan Extension):**
///
/// If the syntax category is sufficiently rich (the inclusion Syn ↪ Sem+Syn
/// is dense), then the left Kan extension Lan_J I produces a functor
/// that extends I to the combined category, potentially generating
/// "emergent semantics."
///
/// The density condition: every object in Sem+Syn is a colimit of objects
/// from Syn. If Syn covers all of Sem via I, the extension is faithful.
pub fn analyze_kan_extension(
    interpretation: &InterpretationFunctor,
    total_semantic_space: usize,
) -> KanExtensionVerdict {
    let covered = interpretation.mappings.len();
    let ratio = covered as f64 / total_semantic_space.max(1) as f64;

    KanExtensionVerdict {
        inclusion_is_dense: ratio > 0.99, // Dense iff nearly all meanings are covered
        emergent_semantics: ratio > 0.99,
        coverage_ratio: ratio,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn setup() -> (ChineseRoom, InterpretationFunctor) {
        let room = ChineseRoom {
            rules: vec![RewriteRule {
                input_pattern: "你好".into(),
                output_pattern: "你好!很高兴认识你".into(),
            }],
        };
        let interp = InterpretationFunctor {
            mappings: [
                (SyntacticString("你好".into()), Meaning("greeting".into())),
                (
                    SyntacticString("你好!很高兴认识你".into()),
                    Meaning("greeting_response".into()),
                ),
            ]
            .into_iter()
            .collect(),
        };
        (room, interp)
    }

    #[test]
    fn test_room_processes_syntactically() {
        let (room, _) = setup();
        let input = SyntacticString("你好".into());
        let output = room.process(&input);
        assert_ne!(output, input, "Room transforms the string");
    }

    #[test]
    fn test_meaning_not_preserved() {
        let (room, interp) = setup();
        let test = vec![SyntacticString("你好".into())];
        let v = verify_naturality(&room, &interp, &test);
        assert!(
            !v.preserves_meaning,
            "Chinese Room does NOT preserve meaning: η is not natural"
        );
        assert!(
            v.h1_obstruction > 0.0,
            "H¹ > 0: syntax-semantics obstruction"
        );
    }

    #[test]
    fn test_kan_extension_sparse() {
        let (_, interp) = setup();
        let v = analyze_kan_extension(&interp, 1000);
        assert!(
            !v.inclusion_is_dense,
            "Sparse interpretation → inclusion not dense → no emergent semantics"
        );
    }

    #[test]
    fn test_kan_extension_dense() {
        let mut mappings = BTreeMap::new();
        (0..100).for_each(|i| {
            mappings.insert(
                SyntacticString(format!("s{}", i)),
                Meaning(format!("m{}", i)),
            );
        });
        let interp = InterpretationFunctor { mappings };
        let v = analyze_kan_extension(&interp, 100);
        assert!(
            v.inclusion_is_dense,
            "Dense inclusion → Kan extension may produce emergent semantics"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_18__chinese_room.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__chinese_room.rs bytes=4870 sha256=27184223a1846e68d4a93a2a7badb569ae6ea7519aeb5c8af64c865a083a5980

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SyntacticString(pub String);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Meaning(pub String);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteRule {
    pub input_pattern: String,
    pub output_pattern: String,
}

#[derive(Debug, Clone)]
pub struct ChineseRoom {
    pub rules: Vec<RewriteRule>,
}

#[derive(Debug, Clone)]
pub struct InterpretationFunctor {
    pub mappings: BTreeMap<SyntacticString, Meaning>,
}

#[derive(Debug, Clone)]
pub struct NaturalityVerdict {
    pub preserves_meaning: bool,
    pub meaning_failures: Vec<SyntacticString>,
    pub h1_obstruction: f64,
}

#[derive(Debug, Clone)]
pub struct KanExtensionVerdict {
    pub inclusion_is_dense: bool,
    pub emergent_semantics: bool,
    pub coverage_ratio: f64,
}

impl ChineseRoom {
    pub fn process(&self, input: &SyntacticString) -> SyntacticString {
        self.rules.iter().fold(input.clone(), |acc, rule| {
            SyntacticString(acc.0.replace(&rule.input_pattern, &rule.output_pattern))
        })
    }
}

pub fn verify_naturality(
    room: &ChineseRoom,
    interpretation: &InterpretationFunctor,
    test_strings: &[SyntacticString],
) -> NaturalityVerdict {
    let failures: Vec<SyntacticString> = test_strings
        .iter()
        .filter(|s| {
            let room_output = room.process(s);
            let meaning_of_input = interpretation.mappings.get(s);
            let meaning_of_output = interpretation.mappings.get(&room_output);
            meaning_of_input != meaning_of_output
        })
        .cloned()
        .collect();

    let preserves = failures.is_empty();
    let total = test_strings.len().max(1) as f64;
    let fail_ratio = failures.len() as f64 / total;

    NaturalityVerdict {
        preserves_meaning: preserves,
        meaning_failures: failures,
        h1_obstruction: fail_ratio,
    }
}

pub fn analyze_kan_extension(
    interpretation: &InterpretationFunctor,
    total_semantic_space: usize,
) -> KanExtensionVerdict {
    let covered = interpretation.mappings.len();
    let ratio = covered as f64 / total_semantic_space.max(1) as f64;

    KanExtensionVerdict {
        inclusion_is_dense: ratio > 0.99, // Dense iff nearly all meanings are covered
        emergent_semantics: ratio > 0.99,
        coverage_ratio: ratio,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn setup() -> (ChineseRoom, InterpretationFunctor) {
        let room = ChineseRoom {
            rules: vec![RewriteRule {
                input_pattern: "你好".into(),
                output_pattern: "你好!很高兴认识你".into(),
            }],
        };
        let interp = InterpretationFunctor {
            mappings: [
                (SyntacticString("你好".into()), Meaning("greeting".into())),
                (
                    SyntacticString("你好!很高兴认识你".into()),
                    Meaning("greeting_response".into()),
                ),
            ]
            .into_iter()
            .collect(),
        };
        (room, interp)
    }

    #[test]
    fn test_room_processes_syntactically() {
        let (room, _) = setup();
        let input = SyntacticString("你好".into());
        let output = room.process(&input);
        assert_ne!(output, input, "Room transforms the string");
    }

    #[test]
    fn test_meaning_not_preserved() {
        let (room, interp) = setup();
        let test = vec![SyntacticString("你好".into())];
        let v = verify_naturality(&room, &interp, &test);
        assert!(
            !v.preserves_meaning,
            "Chinese Room does NOT preserve meaning: η is not natural"
        );
        assert!(
            v.h1_obstruction > 0.0,
            "H¹ > 0: syntax-semantics obstruction"
        );
    }

    #[test]
    fn test_kan_extension_sparse() {
        let (_, interp) = setup();
        let v = analyze_kan_extension(&interp, 1000);
        assert!(
            !v.inclusion_is_dense,
            "Sparse interpretation → inclusion not dense → no emergent semantics"
        );
    }

    #[test]
    fn test_kan_extension_dense() {
        let mut mappings = BTreeMap::new();
        (0..100).for_each(|i| {
            mappings.insert(
                SyntacticString(format!("s{}", i)),
                Meaning(format!("m{}", i)),
            );
        });
        let interp = InterpretationFunctor { mappings };
        let v = analyze_kan_extension(&interp, 100);
        assert!(
            v.inclusion_is_dense,
            "Dense inclusion → Kan extension may produce emergent semantics"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__chinese_room.rs
