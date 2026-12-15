//! Math notation rendering.
//!
//! Rendering/reporting only.
//! MUST NOT be used for candidate acceptance, ranking, pruning, or descent.

use std::fmt;
use crate::obstruction_engine::types::math_notation::MathNotation;
use crate::obstruction_engine::runtime::morphism_runtime::MorphismKind;
use crate::obstruction_engine::algebra::category_theory::typing::validate_morphism_chain;

pub fn render_math(notation: &MathNotation) -> String {
    if notation.arrows.is_empty() {
        return "null (empty diagram)".to_string();
    }

    let names: Vec<&str> = notation.arrows.iter().rev().map(|a| a.name.as_str()).collect();
    let composition = names.join(" . ");
    let source = &notation.arrows.first().unwrap().source;
    let target = &notation.arrows.last().unwrap().target;

    format!("{} : {} -> {}", composition, source, target)
}

pub fn render_diagram(notation: &MathNotation) -> String {
    if notation.arrows.is_empty() {
        return "null".to_string();
    }

    let mut parts = vec![notation.arrows[0].source.clone()];
    for arrow in &notation.arrows {
        parts.push(format!("-[{}]->", arrow.name));
        parts.push(arrow.target.clone());
    }

    parts.join(" ")
}

pub fn render_report(notation: &MathNotation) -> String {
    let mut out = String::new();

    out.push_str("+==========================================+\n");
    out.push_str("|  CATEGORICAL COMPOSITION                 |\n");
    out.push_str("+==========================================+\n\n");
    out.push_str(&format!("  {}\n\n", render_math(notation)));
    out.push_str(&format!("  {}\n\n", render_diagram(notation)));
    out.push_str("  Arrows:\n");

    for (i, arrow) in notation.arrows.iter().enumerate() {
        let kind_symbol = match arrow.kind {
            MorphismKind::Prompt => "phi",
            MorphismKind::Operator => "F",
            MorphismKind::Compute => "sigma",
            MorphismKind::NaturalTransformation => "eta",
            MorphismKind::Pipeline => ".",
            MorphismKind::Identity => "id",
            MorphismKind::Iso => "~=",
        };

        out.push_str(&format!(
            "    {}_{} = {} : {} -> {} [{:?}]\n",
            kind_symbol, i, arrow.name, arrow.source, arrow.target, arrow.kind
        ));
    }

    match validate_morphism_chain(notation) {
        Ok(()) => out.push_str("\n  [OK] Composition valid\n"),
        Err(e) => out.push_str(&format!("\n  [FAIL] INVALID: {}\n", e)),
    }

    out
}

pub struct MathNotationDisplay<'a>(pub &'a MathNotation);

impl<'a> fmt::Display for MathNotationDisplay<'a> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", render_math(self.0))
    }
}

#[deprecated(note = "Use render_math; rendering only.")]
pub fn to_math(notation: &MathNotation) -> String {
    render_math(notation)
}

#[deprecated(note = "Use render_diagram; rendering only.")]
pub fn to_diagram(notation: &MathNotation) -> String {
    render_diagram(notation)
}

#[deprecated(note = "Use render_report; rendering only.")]
pub fn to_report(notation: &MathNotation) -> String {
    render_report(notation)
}
