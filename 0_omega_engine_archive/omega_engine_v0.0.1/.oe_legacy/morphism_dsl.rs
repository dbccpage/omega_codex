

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
