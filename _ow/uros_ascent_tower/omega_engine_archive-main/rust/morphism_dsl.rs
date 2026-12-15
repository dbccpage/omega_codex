// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__morphism_dsl.rs bytes=13309 sha256=84539eee84f88793353f84d1915dd75052f8d23058a9cb4b18d5efe0cf839d84
//! --- yaml
//! title: morphism_dsl
//! file_name: morphism_dsl.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/morphism_dsl.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! lambda: L161
//! tower_address: ascent/lambdas/l161/morphism_dsl.rs
//! content_hash: 9570136da4922d86f6b01159a2c3a01f0631175efa185758857dd2ac5414933b
//! version: 2
//! ---

//! # Morphism DSL — English In, Math Out
//!
//! The rest of the industry: English -> more English -> "agent" -> string.
//! Anomalon: English -> categorical notation -> typed composition -> Rust.
//!
//! ```text
//! pipeline! {
//!     "Solve the hydrogen atom"
//!     => expand["Begemot": Task -> RawCode]
//!     => prune["Koroviev": RawCode -> CritiquedCode]
//!     => compress["Woland": CritiquedCode -> HardenedCode]
//! }
//!
//! // Renders as:
//! //   Woland . Koroviev . Begemot : Task -> HardenedCode
//! //   depth: 2, arrows: 3
//! ```

use crate::ascent::lambdas::l161::structcat::{MorphismKind, MorphismMeta};
use std::fmt;

// ---------------------------------------------------------------------------
// 1. MathNotation — renders morphism chains as proper mathematics
// ---------------------------------------------------------------------------

/// Renders a chain of morphisms as categorical notation.
///
/// Given: [f: A->B, g: B->C, h: C->D]
/// Renders: h . g . f : A -> D
pub struct MathNotation {
    arrows: Vec<MorphismMeta>,
}

impl Default for MathNotation {
    fn default() -> Self {
        Self::new()
    }
}

impl MathNotation {
    pub fn new() -> Self {
        Self { arrows: Vec::new() }
    }

    /// Add a morphism to the chain (left to right application order).
    pub fn then(mut self, meta: MorphismMeta) -> Self {
        self.arrows.push(meta);
        self
    }

    /// Validate that the chain composes (target of f_i == source of f_{i+1}).
    pub fn validate(&self) -> Result<(), String> {
        for window in self.arrows.windows(2) {
            if window[0].target != window[1].source {
                return Err(format!(
                    "Type mismatch: {} outputs '{}' but {} expects '{}'",
                    window[0].name, window[0].target, window[1].name, window[1].source
                ));
            }
        }
        Ok(())
    }

    /// Get the composed metadata (if valid).
    pub fn compose_meta(&self) -> Result<MorphismMeta, String> {
        self.validate()?;
        match self.arrows.len() {
            0 => Err("Empty chain".to_string()),
            1 => Ok(self.arrows[0].clone()),
            _ => {
                let mut result = self.arrows[0].clone();
                for next in &self.arrows[1..] {
                    result = MorphismMeta::compose(&result, next);
                }
                Ok(result)
            }
        }
    }

    /// Render as mathematical notation.
    pub fn to_math(&self) -> String {
        if self.arrows.is_empty() {
            return "null (empty diagram)".to_string();
        }

        // Composition notation: rightmost applied first (standard math convention)
        // h . g . f means "apply f, then g, then h"
        let names: Vec<&str> = self.arrows.iter().rev().map(|a| a.name.as_str()).collect();
        let composition = names.join(" . ");

        let source = &self.arrows.first().unwrap().source;
        let target = &self.arrows.last().unwrap().target;

        format!("{} : {} -> {}", composition, source, target)
    }

    /// Render the full diagram with intermediate types.
    pub fn to_diagram(&self) -> String {
        if self.arrows.is_empty() {
            return "null".to_string();
        }

        let mut parts = Vec::new();
        parts.push(self.arrows[0].source.clone());

        for arrow in &self.arrows {
            parts.push(format!("-[{}]->", arrow.name));
            parts.push(arrow.target.clone());
        }

        parts.join(" ")
    }

    /// Render as a full report: math + diagram + metadata.
    pub fn to_report(&self) -> String {
        let mut out = String::new();

        out.push_str("+==========================================+\n");
        out.push_str("|  CATEGORICAL COMPOSITION                 |\n");
        out.push_str("+==========================================+\n\n");

        // Math notation
        out.push_str(&format!("  {}\n\n", self.to_math()));

        // Diagram
        out.push_str(&format!("  {}\n\n", self.to_diagram()));

        // Arrow breakdown
        out.push_str("  Arrows:\n");
        for (i, arrow) in self.arrows.iter().enumerate() {
            let kind_symbol = match arrow.kind {
                MorphismKind::Prompt => "phi",                // phi for prompt
                MorphismKind::Operator => "F",                // F for functor (operator)
                MorphismKind::Compute => "sigma",             // sigma for computation
                MorphismKind::NaturalTransformation => "eta", // eta for natural transformation
                MorphismKind::Pipeline => ".",
                MorphismKind::Identity => "id",
                MorphismKind::Iso => "~=",
            };
            out.push_str(&format!(
                "    {}_{} = {} : {} -> {} [{:?}]\n",
                kind_symbol, i, arrow.name, arrow.source, arrow.target, arrow.kind
            ));
        }

        // Validation
        match self.validate() {
            Ok(()) => out.push_str("\n  [OK] Composition valid\n"),
            Err(e) => out.push_str(&format!("\n  [FAIL] INVALID: {}\n", e)),
        }

        if let Ok(composed) = self.compose_meta() {
            out.push_str(&format!("  depth: {}\n", composed.depth));
        }

        out
    }
}

impl fmt::Display for MathNotation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_math())
    }
}

// ---------------------------------------------------------------------------
// 2. Helper: English verbs -> MorphismKind mapping
// ---------------------------------------------------------------------------

/// Map common English verbs to categorical kinds.
/// This is the bridge between human intent and mathematical structure.
pub fn verb_to_kind(verb: &str) -> MorphismKind {
    match verb.to_lowercase().as_str() {
        // Prompt-like
        "describe" | "explain" | "summarize" | "prompt" | "ask" | "instruct" => {
            MorphismKind::Prompt
        }
        // Operator/Functor-like
        "expand" | "generate" | "create" | "build" | "compute" => MorphismKind::Operator,
        // Computation-like
        "parse" | "extract" | "transform" | "convert" | "map" => MorphismKind::Compute,
        // Natural transformation / meta-level
        "critique" | "review" | "prune" | "judge" | "verify" => MorphismKind::NaturalTransformation,
        // Compression/hardening (computation)
        "compress" | "harden" | "optimize" | "seal" | "finalize" => MorphismKind::Compute,
        _ => MorphismKind::Compute,
    }
}

// ---------------------------------------------------------------------------
// 3. Builder: fluent API for constructing pipelines from English
// ---------------------------------------------------------------------------

/// Fluent builder for constructing morphism chains from English descriptions.
///
/// ```rust,no_run
/// # use anomalon_core::ascent::lambdas::l161::morphism_dsl::PipelineBuilder;
/// let pipeline = PipelineBuilder::new("Solve hydrogen atom")
///     .then("expand", "Begemot", "Task", "RawCode")
///     .then("critique", "Koroviev", "RawCode", "CritiquedCode")
///     .then("compress", "Woland", "CritiquedCode", "HardenedCode")
///     .build();
///
/// println!("{}", pipeline.to_report());
/// // Output:
/// //   Woland . Koroviev . Begemot : Task -> HardenedCode
/// ```
pub struct PipelineBuilder {
    task: String,
    notation: MathNotation,
    counter: u32,
}

impl PipelineBuilder {
    pub fn new(task: &str) -> Self {
        Self {
            task: task.to_string(),
            notation: MathNotation::new(),
            counter: 0,
        }
    }

    /// Add a step: verb + name + source type + target type.
    pub fn then(mut self, verb: &str, name: &str, source: &str, target: &str) -> Self {
        let kind = verb_to_kind(verb);
        let id = format!("{}_{}", name.to_lowercase(), self.counter);
        self.counter += 1;
        self.notation =
            self.notation
                .then(MorphismMeta::new(&id, name, source, target, kind, vec![]));
        self
    }

    /// Build the notation chain.
    pub fn build(self) -> MathNotation {
        self.notation
    }

    /// Get the task description.
    pub fn task(&self) -> &str {
        &self.task
    }
}

// ---------------------------------------------------------------------------
// 4. The macro: compile-time pipeline construction
// ---------------------------------------------------------------------------

/// Construct a morphism pipeline with compile-time validation.
///
/// ```rust,no_run
/// # use anomalon_core::morphism_chain;
/// let p = morphism_chain![
///     "Begemot": "Task" => "RawCode",
///     "Koroviev": "RawCode" => "CritiquedCode",
///     "Woland": "CritiquedCode" => "HardenedCode"
/// ];
/// println!("{}", p.to_math());
/// // Woland . Koroviev . Begemot : Task -> HardenedCode
/// ```
#[macro_export]
macro_rules! morphism_chain {
    ( $( $name:literal : $src:literal => $tgt:literal ),+ $(,)? ) => {{
        // Use the re-exported path via omega_engine for backwards compatibility
        let mut notation = $crate::omega_engine::morphism_dsl::MathNotation::new();
        $(
            notation = notation.then(
                $crate::ascent::lambdas::l161::structcat::MorphismMeta::new(
                    $name, $name, $src, $tgt,
                    $crate::ascent::lambdas::l161::structcat::MorphismKind::Compute,
                    vec![]
                )
            );
        )+
        notation
    }};
}

// ---------------------------------------------------------------------------
// 5. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_diamond_press_notation() {
        let pipeline = PipelineBuilder::new("Solve hydrogen atom radial Schrodinger")
            .then("expand", "Monkey", "Task", "RawCode")
            .then("critique", "Jester", "RawCode", "CritiquedCode")
            .then("compress", "Sentinel", "CritiquedCode", "HardenedCode")
            .build();

        let math = pipeline.to_math();
        assert_eq!(math, "Sentinel . Jester . Monkey : Task -> HardenedCode");

        let diagram = pipeline.to_diagram();
        assert!(diagram.contains("-[Monkey]->"));
        assert!(diagram.contains("-[Jester]->"));
        assert!(diagram.contains("-[Sentinel]->"));

        assert!(pipeline.validate().is_ok());
    }

    #[test]
    fn test_invalid_composition_detected() {
        let pipeline = PipelineBuilder::new("Bad pipeline")
            .then("expand", "Monkey", "Task", "RawCode")
            .then("compress", "Sentinel", "WrongType", "HardenedCode") // type mismatch!
            .build();

        let result = pipeline.validate();
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("Type mismatch"));
    }

    #[test]
    fn test_macro_chain() {
        let p = morphism_chain![
            "Monkey": "Task" => "RawCode",
            "Jester": "RawCode" => "CritiquedCode",
            "Sentinel": "CritiquedCode" => "HardenedCode",
        ];
        assert_eq!(
            p.to_math(),
            "Sentinel . Jester . Monkey : Task -> HardenedCode"
        );
    }

    #[test]
    fn test_full_report() {
        let pipeline = PipelineBuilder::new("QM coherent states")
            .then("expand", "Monkey", "Task", "RawCode")
            .then("critique", "Jester", "RawCode", "CritiquedCode")
            .then("compress", "Sentinel", "CritiquedCode", "HardenedCode")
            .build();

        let report = pipeline.to_report();
        // Should contain math, diagram, arrow breakdown
        assert!(report.contains("Sentinel . Jester . Monkey"));
        assert!(report.contains("Task -> HardenedCode"));
        assert!(report.contains("Composition valid"));
    }

    #[test]
    fn test_single_morphism() {
        let p = morphism_chain!["Parse": "RawText" => "AST"];
        assert_eq!(p.to_math(), "Parse : RawText -> AST");
    }

    #[test]
    fn test_verb_to_kind() {
        assert_eq!(verb_to_kind("expand"), MorphismKind::Operator);
        assert_eq!(
            verb_to_kind("critique"),
            MorphismKind::NaturalTransformation
        );
        assert_eq!(verb_to_kind("compress"), MorphismKind::Compute);
        assert_eq!(verb_to_kind("describe"), MorphismKind::Prompt);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__morphism_dsl.rs
// --- begin source: omega_engine_v0/morphism_dsl.rs bytes=12716 sha256=dc5f6afa90ac5614245dae63f7deea7f3392ec911e345e768d73c5f744e050d5
//! --- yaml
//! title: morphism_dsl
//! file_name: morphism_dsl.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/morphism_dsl.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! # Morphism DSL — English In, Math Out
//!
//! The rest of the industry: English → more English → "agent" → string.
//! Anomalon: English → categorical notation → typed composition → Rust.
//!
//! ```text
//! pipeline! {
//!     "Solve the hydrogen atom"
//!     => expand["Monkey": Task -> RawCode]
//!     => prune["Jester": RawCode -> CritiquedCode]
//!     => compress["Sentinel": CritiquedCode -> HardenedCode]
//! }
//!
//! // Renders as:
//! //   Sentinel ∘ Jester ∘ Monkey : Task → HardenedCode
//! //   depth: 2, arrows: 3
//! ```

use std::fmt;
use super::morphism::{MorphismMeta, MorphismKind};

// ---------------------------------------------------------------------------
// 1. MathNotation — renders morphism chains as proper mathematics
// ---------------------------------------------------------------------------

/// Renders a chain of morphisms as categorical notation.
///
/// Given: [f: A→B, g: B→C, h: C→D]
/// Renders: h ∘ g ∘ f : A → D
pub struct MathNotation {
    arrows: Vec<MorphismMeta>,
}

impl MathNotation {
    pub fn new() -> Self {
        Self { arrows: Vec::new() }
    }

    /// Add a morphism to the chain (left to right application order).
    pub fn then(mut self, meta: MorphismMeta) -> Self {
        self.arrows.push(meta);
        self
    }

    /// Validate that the chain composes (target of f_i == source of f_{i+1}).
    pub fn validate(&self) -> Result<(), String> {
        for window in self.arrows.windows(2) {
            if window[0].target != window[1].source {
                return Err(format!(
                    "Type mismatch: {} outputs '{}' but {} expects '{}'",
                    window[0].name, window[0].target,
                    window[1].name, window[1].source
                ));
            }
        }
        Ok(())
    }

    /// Get the composed metadata (if valid).
    pub fn compose_meta(&self) -> Result<MorphismMeta, String> {
        self.validate()?;
        match self.arrows.len() {
            0 => Err("Empty chain".to_string()),
            1 => Ok(self.arrows[0].clone()),
            _ => {
                let mut result = self.arrows[0].clone();
                for next in &self.arrows[1..] {
                    result = MorphismMeta::compose(&result, next);
                }
                Ok(result)
            }
        }
    }

    /// Render as mathematical notation.
    pub fn to_math(&self) -> String {
        if self.arrows.is_empty() {
            return "∅ (empty diagram)".to_string();
        }

        // Composition notation: rightmost applied first (standard math convention)
        // h ∘ g ∘ f means "apply f, then g, then h"
        let names: Vec<&str> = self.arrows.iter().rev().map(|a| a.name.as_str()).collect();
        let composition = names.join(" ∘ ");

        let source = &self.arrows.first().unwrap().source;
        let target = &self.arrows.last().unwrap().target;

        format!("{} : {} → {}", composition, source, target)
    }

    /// Render the full diagram with intermediate types.
    pub fn to_diagram(&self) -> String {
        if self.arrows.is_empty() {
            return "∅".to_string();
        }

        let mut parts = Vec::new();
        parts.push(self.arrows[0].source.clone());

        for arrow in &self.arrows {
            parts.push(format!("─[{}]→", arrow.name));
            parts.push(arrow.target.clone());
        }

        parts.join(" ")
    }

    /// Render as a full report: math + diagram + metadata.
    pub fn to_report(&self) -> String {
        let mut out = String::new();

        out.push_str("╔══════════════════════════════════════════╗\n");
        out.push_str("║  CATEGORICAL COMPOSITION                 ║\n");
        out.push_str("╚══════════════════════════════════════════╝\n\n");

        // Math notation
        out.push_str(&format!("  {}\n\n", self.to_math()));

        // Diagram
        out.push_str(&format!("  {}\n\n", self.to_diagram()));

        // Arrow breakdown
        out.push_str("  Arrows:\n");
        for (i, arrow) in self.arrows.iter().enumerate() {
            let kind_symbol = match arrow.kind {
                MorphismKind::Prompt => "φ",     // phi for prompt
                MorphismKind::Agent => "F",       // F for functor
                MorphismKind::Skill => "σ",       // sigma for skill
                MorphismKind::MetaSkill => "η",   // eta for natural transformation
                MorphismKind::Pipeline => "∘",
                MorphismKind::Identity => "id",
                MorphismKind::Iso => "≅",
            };
            out.push_str(&format!(
                "    {}_{} = {} : {} → {} [{:?}]\n",
                kind_symbol, i, arrow.name, arrow.source, arrow.target, arrow.kind
            ));
        }

        // Validation
        match self.validate() {
            Ok(()) => out.push_str("\n  ✓ Composition valid\n"),
            Err(e) => out.push_str(&format!("\n  ✗ INVALID: {}\n", e)),
        }

        if let Ok(composed) = self.compose_meta() {
            out.push_str(&format!("  depth: {}\n", composed.depth));
        }

        out
    }
}

impl fmt::Display for MathNotation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_math())
    }
}

// ---------------------------------------------------------------------------
// 2. Helper: English verbs → MorphismKind mapping
// ---------------------------------------------------------------------------

/// Map common English verbs to categorical kinds.
/// This is the bridge between human intent and mathematical structure.
pub fn verb_to_kind(verb: &str) -> MorphismKind {
    match verb.to_lowercase().as_str() {
        // Prompt-like
        "describe" | "explain" | "summarize" | "prompt" | "ask" | "instruct" => MorphismKind::Prompt,
        // Agent/Functor-like
        "expand" | "generate" | "create" | "build" | "compute" => MorphismKind::Agent,
        // Skill-like
        "parse" | "extract" | "transform" | "convert" | "map" => MorphismKind::Skill,
        // Critique/meta
        "critique" | "review" | "prune" | "judge" | "verify" => MorphismKind::MetaSkill,
        // Compression/hardening
        "compress" | "harden" | "optimize" | "seal" | "finalize" => MorphismKind::Skill,
        _ => MorphismKind::Skill,
    }
}

// ---------------------------------------------------------------------------
// 3. Builder: fluent API for constructing pipelines from English
// ---------------------------------------------------------------------------

/// Fluent builder for constructing morphism chains from English descriptions.
///
/// ```rust,no_run
/// let pipeline = PipelineBuilder::new("Solve hydrogen atom")
///     .then("expand", "Monkey", "Task", "RawCode")
///     .then("critique", "Jester", "RawCode", "CritiquedCode")
///     .then("compress", "Sentinel", "CritiquedCode", "HardenedCode")
///     .build();
///
/// println!("{}", pipeline.to_report());
/// // Output:
/// //   Sentinel ∘ Jester ∘ Monkey : Task → HardenedCode
/// ```
pub struct PipelineBuilder {
    task: String,
    notation: MathNotation,
    counter: u32,
}

impl PipelineBuilder {
    pub fn new(task: &str) -> Self {
        Self {
            task: task.to_string(),
            notation: MathNotation::new(),
            counter: 0,
        }
    }

    /// Add a step: verb + name + source type + target type.
    pub fn then(mut self, verb: &str, name: &str, source: &str, target: &str) -> Self {
        let kind = verb_to_kind(verb);
        let id = format!("{}_{}", name.to_lowercase(), self.counter);
        self.counter += 1;
        self.notation = self.notation.then(MorphismMeta::new(&id, name, source, target, kind));
        self
    }

    /// Build the notation chain.
    pub fn build(self) -> MathNotation {
        self.notation
    }

    /// Get the task description.
    pub fn task(&self) -> &str {
        &self.task
    }
}

// ---------------------------------------------------------------------------
// 4. The macro: compile-time pipeline construction
// ---------------------------------------------------------------------------

/// Construct a morphism pipeline with compile-time validation.
///
/// ```rust,no_run
/// let p = morphism_chain![
///     "Monkey": "Task" => "RawCode",
///     "Jester": "RawCode" => "CritiquedCode",
///     "Sentinel": "CritiquedCode" => "HardenedCode"
/// ];
/// println!("{}", p.to_math());
/// // Sentinel ∘ Jester ∘ Monkey : Task → HardenedCode
/// ```
#[macro_export]
macro_rules! morphism_chain {
    ( $( $name:literal : $src:literal => $tgt:literal ),+ $(,)? ) => {{
        let mut notation = $crate::catkit::morphism_dsl::MathNotation::new();
        $(
            notation = notation.then(
                $crate::catkit::morphism::MorphismMeta::new(
                    $name, $name, $src, $tgt,
                    $crate::catkit::morphism::MorphismKind::Skill,
                )
            );
        )+
        notation
    }};
}

// ---------------------------------------------------------------------------
// 5. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_diamond_press_notation() {
        let pipeline = PipelineBuilder::new("Solve hydrogen atom radial Schrödinger")
            .then("expand", "Monkey", "Task", "RawCode")
            .then("critique", "Jester", "RawCode", "CritiquedCode")
            .then("compress", "Sentinel", "CritiquedCode", "HardenedCode")
            .build();

        let math = pipeline.to_math();
        assert_eq!(math, "Sentinel ∘ Jester ∘ Monkey : Task → HardenedCode");

        let diagram = pipeline.to_diagram();
        assert!(diagram.contains("─[Monkey]→"));
        assert!(diagram.contains("─[Jester]→"));
        assert!(diagram.contains("─[Sentinel]→"));

        assert!(pipeline.validate().is_ok());
    }

    #[test]
    fn test_invalid_composition_detected() {
        let pipeline = PipelineBuilder::new("Bad pipeline")
            .then("expand", "Monkey", "Task", "RawCode")
            .then("compress", "Sentinel", "WrongType", "HardenedCode") // type mismatch!
            .build();

        let result = pipeline.validate();
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("Type mismatch"));
    }

    #[test]
    fn test_macro_chain() {
        let p = morphism_chain![
            "Monkey": "Task" => "RawCode",
            "Jester": "RawCode" => "CritiquedCode",
            "Sentinel": "CritiquedCode" => "HardenedCode",
        ];
        assert_eq!(p.to_math(), "Sentinel ∘ Jester ∘ Monkey : Task → HardenedCode");
    }

    #[test]
    fn test_full_report() {
        let pipeline = PipelineBuilder::new("QM coherent states")
            .then("expand", "Monkey", "Task", "RawCode")
            .then("critique", "Jester", "RawCode", "CritiquedCode")
            .then("compress", "Sentinel", "CritiquedCode", "HardenedCode")
            .build();

        let report = pipeline.to_report();
        // Should contain math, diagram, arrow breakdown
        assert!(report.contains("Sentinel ∘ Jester ∘ Monkey"));
        assert!(report.contains("Task → HardenedCode"));
        assert!(report.contains("Composition valid"));
    }

    #[test]
    fn test_single_morphism() {
        let p = morphism_chain!["Parse": "RawText" => "AST"];
        assert_eq!(p.to_math(), "Parse : RawText → AST");
    }

    #[test]
    fn test_verb_to_kind() {
        assert_eq!(verb_to_kind("expand"), MorphismKind::Agent);
        assert_eq!(verb_to_kind("critique"), MorphismKind::MetaSkill);
        assert_eq!(verb_to_kind("compress"), MorphismKind::Skill);
        assert_eq!(verb_to_kind("describe"), MorphismKind::Prompt);
    }
}
// --- end source: omega_engine_v0/morphism_dsl.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__morphism_dsl.rs bytes=8892 sha256=a757667c5bba0ea2cf7647ab8865399a1048158e7a03697861e1cabf71a2b03e


use crate::ascent::lambdas::l161::structcat::{MorphismKind, MorphismMeta};
use std::fmt;

pub struct MathNotation {
    arrows: Vec<MorphismMeta>,
}

impl Default for MathNotation {
    fn default() -> Self {
        Self::new()
    }
}

impl MathNotation {
    pub fn new() -> Self {
        Self { arrows: Vec::new() }
    }

    pub fn then(mut self, meta: MorphismMeta) -> Self {
        self.arrows.push(meta);
        self
    }

    pub fn validate(&self) -> Result<(), String> {
        for window in self.arrows.windows(2) {
            if window[0].target != window[1].source {
                return Err(format!(
                    "Type mismatch: {} outputs '{}' but {} expects '{}'",
                    window[0].name, window[0].target, window[1].name, window[1].source
                ));
            }
        }
        Ok(())
    }

    pub fn compose_meta(&self) -> Result<MorphismMeta, String> {
        self.validate()?;
        match self.arrows.len() {
            0 => Err("Empty chain".to_string()),
            1 => Ok(self.arrows[0].clone()),
            _ => {
                let mut result = self.arrows[0].clone();
                for next in &self.arrows[1..] {
                    result = MorphismMeta::compose(&result, next);
                }
                Ok(result)
            }
        }
    }

    pub fn to_math(&self) -> String {
        if self.arrows.is_empty() {
            return "null (empty diagram)".to_string();
        }

        let names: Vec<&str> = self.arrows.iter().rev().map(|a| a.name.as_str()).collect();
        let composition = names.join(" . ");

        let source = &self.arrows.first().unwrap().source;
        let target = &self.arrows.last().unwrap().target;

        format!("{} : {} -> {}", composition, source, target)
    }

    pub fn to_diagram(&self) -> String {
        if self.arrows.is_empty() {
            return "null".to_string();
        }

        let mut parts = Vec::new();
        parts.push(self.arrows[0].source.clone());

        for arrow in &self.arrows {
            parts.push(format!("-[{}]->", arrow.name));
            parts.push(arrow.target.clone());
        }

        parts.join(" ")
    }

    pub fn to_report(&self) -> String {
        let mut out = String::new();

        out.push_str("+==========================================+\n");
        out.push_str("|  CATEGORICAL COMPOSITION                 |\n");
        out.push_str("+==========================================+\n\n");

        out.push_str(&format!("  {}\n\n", self.to_math()));

        out.push_str(&format!("  {}\n\n", self.to_diagram()));

        out.push_str("  Arrows:\n");
        for (i, arrow) in self.arrows.iter().enumerate() {
            let kind_symbol = match arrow.kind {
                MorphismKind::Prompt => "phi",                // phi for prompt
                MorphismKind::Operator => "F",                // F for functor (operator)
                MorphismKind::Compute => "sigma",             // sigma for computation
                MorphismKind::NaturalTransformation => "eta", // eta for natural transformation
                MorphismKind::Pipeline => ".",
                MorphismKind::Identity => "id",
                MorphismKind::Iso => "~=",
            };
            out.push_str(&format!(
                "    {}_{} = {} : {} -> {} [{:?}]\n",
                kind_symbol, i, arrow.name, arrow.source, arrow.target, arrow.kind
            ));
        }

        match self.validate() {
            Ok(()) => out.push_str("\n  [OK] Composition valid\n"),
            Err(e) => out.push_str(&format!("\n  [FAIL] INVALID: {}\n", e)),
        }

        if let Ok(composed) = self.compose_meta() {
            out.push_str(&format!("  depth: {}\n", composed.depth));
        }

        out
    }
}

impl fmt::Display for MathNotation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_math())
    }
}

pub fn verb_to_kind(verb: &str) -> MorphismKind {
    match verb.to_lowercase().as_str() {
        "describe" | "explain" | "summarize" | "prompt" | "ask" | "instruct" => {
            MorphismKind::Prompt
        }
        "expand" | "generate" | "create" | "build" | "compute" => MorphismKind::Operator,
        "parse" | "extract" | "transform" | "convert" | "map" => MorphismKind::Compute,
        "critique" | "review" | "prune" | "judge" | "verify" => MorphismKind::NaturalTransformation,
        "compress" | "harden" | "optimize" | "seal" | "finalize" => MorphismKind::Compute,
        _ => MorphismKind::Compute,
    }
}

pub struct PipelineBuilder {
    task: String,
    notation: MathNotation,
    counter: u32,
}

impl PipelineBuilder {
    pub fn new(task: &str) -> Self {
        Self {
            task: task.to_string(),
            notation: MathNotation::new(),
            counter: 0,
        }
    }

    pub fn then(mut self, verb: &str, name: &str, source: &str, target: &str) -> Self {
        let kind = verb_to_kind(verb);
        let id = format!("{}_{}", name.to_lowercase(), self.counter);
        self.counter += 1;
        self.notation =
            self.notation
                .then(MorphismMeta::new(&id, name, source, target, kind, vec![]));
        self
    }

    pub fn build(self) -> MathNotation {
        self.notation
    }

    pub fn task(&self) -> &str {
        &self.task
    }
}

#[macro_export]
macro_rules! morphism_chain {
    ( $( $name:literal : $src:literal => $tgt:literal ),+ $(,)? ) => {{
        let mut notation = $crate::omega_engine::morphism_dsl::MathNotation::new();
        $(
            notation = notation.then(
                $crate::ascent::lambdas::l161::structcat::MorphismMeta::new(
                    $name, $name, $src, $tgt,
                    $crate::ascent::lambdas::l161::structcat::MorphismKind::Compute,
                    vec![]
                )
            );
        )+
        notation
    }};
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_diamond_press_notation() {
        let pipeline = PipelineBuilder::new("Solve hydrogen atom radial Schrodinger")
            .then("expand", "Monkey", "Task", "RawCode")
            .then("critique", "Jester", "RawCode", "CritiquedCode")
            .then("compress", "Sentinel", "CritiquedCode", "HardenedCode")
            .build();

        let math = pipeline.to_math();
        assert_eq!(math, "Sentinel . Jester . Monkey : Task -> HardenedCode");

        let diagram = pipeline.to_diagram();
        assert!(diagram.contains("-[Monkey]->"));
        assert!(diagram.contains("-[Jester]->"));
        assert!(diagram.contains("-[Sentinel]->"));

        assert!(pipeline.validate().is_ok());
    }

    #[test]
    fn test_invalid_composition_detected() {
        let pipeline = PipelineBuilder::new("Bad pipeline")
            .then("expand", "Monkey", "Task", "RawCode")
            .then("compress", "Sentinel", "WrongType", "HardenedCode") // type mismatch!
            .build();

        let result = pipeline.validate();
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("Type mismatch"));
    }

    #[test]
    fn test_macro_chain() {
        let p = morphism_chain![
            "Monkey": "Task" => "RawCode",
            "Jester": "RawCode" => "CritiquedCode",
            "Sentinel": "CritiquedCode" => "HardenedCode",
        ];
        assert_eq!(
            p.to_math(),
            "Sentinel . Jester . Monkey : Task -> HardenedCode"
        );
    }

    #[test]
    fn test_full_report() {
        let pipeline = PipelineBuilder::new("QM coherent states")
            .then("expand", "Monkey", "Task", "RawCode")
            .then("critique", "Jester", "RawCode", "CritiquedCode")
            .then("compress", "Sentinel", "CritiquedCode", "HardenedCode")
            .build();

        let report = pipeline.to_report();
        assert!(report.contains("Sentinel . Jester . Monkey"));
        assert!(report.contains("Task -> HardenedCode"));
        assert!(report.contains("Composition valid"));
    }

    #[test]
    fn test_single_morphism() {
        let p = morphism_chain!["Parse": "RawText" => "AST"];
        assert_eq!(p.to_math(), "Parse : RawText -> AST");
    }

    #[test]
    fn test_verb_to_kind() {
        assert_eq!(verb_to_kind("expand"), MorphismKind::Operator);
        assert_eq!(
            verb_to_kind("critique"),
            MorphismKind::NaturalTransformation
        );
        assert_eq!(verb_to_kind("compress"), MorphismKind::Compute);
        assert_eq!(verb_to_kind("describe"), MorphismKind::Prompt);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__morphism_dsl.rs
