//! OP-18 Day-2 subcolour refinement, base erasure, and 5-axis lifecycle facets.
//!
//! Zero external crates, zero floating-point arithmetic, fail-closed refusals.
//! AuthorityEffect: None.

use std::collections::BTreeSet;

use crate::colours::{Colour, OpError, RefusalCode};
use crate::json::JsonValue;

pub const SETTLED_SUBCOLOURS: [&str; 8] = [
    "Audit.hype_hits",
    "Audit.layout_findings",
    "Audit.lint_diff",
    "Audit.sfh_findings",
    "Audit.shadow_violations",
    "Audit.verdict",
    "Code.purged",
    "Ledger.source_hashes",
];

pub const FACET_NAMES: [&str; 5] = [
    "Declaration",
    "SchemaBinding",
    "ExecutorBinding",
    "Validation",
    "Terms",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DeclarationFacet {
    Declared,
    Abstract,
    Synthesized,
}

impl DeclarationFacet {
    pub fn parse(raw: &str) -> Result<Self, OpError> {
        match raw {
            "Declared" => Ok(Self::Declared),
            "Abstract" => Ok(Self::Abstract),
            "Synthesized" => Ok(Self::Synthesized),
            other => Err(OpError::new(
                RefusalCode::FacetInvalid,
                format!("invalid Declaration facet '{other}'"),
            )),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SchemaBindingFacet {
    Unbound,
    Bound,
    AnySchema,
}

impl SchemaBindingFacet {
    pub fn parse(raw: &str) -> Result<Self, OpError> {
        match raw {
            "Unbound" => Ok(Self::Unbound),
            "Bound" => Ok(Self::Bound),
            "AnySchema" => Ok(Self::AnySchema),
            other => Err(OpError::new(
                RefusalCode::FacetInvalid,
                format!("invalid SchemaBinding facet '{other}'"),
            )),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExecutorBindingFacet {
    Unbound,
    Bound,
    ExternalService,
}

impl ExecutorBindingFacet {
    pub fn parse(raw: &str) -> Result<Self, OpError> {
        match raw {
            "Unbound" => Ok(Self::Unbound),
            "Bound" => Ok(Self::Bound),
            "ExternalService" => Ok(Self::ExternalService),
            other => Err(OpError::new(
                RefusalCode::FacetInvalid,
                format!("invalid ExecutorBinding facet '{other}'"),
            )),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ValidationFacet {
    Unchecked,
    Validated,
    Failed,
}

impl ValidationFacet {
    pub fn parse(raw: &str) -> Result<Self, OpError> {
        match raw {
            "Unchecked" => Ok(Self::Unchecked),
            "Validated" => Ok(Self::Validated),
            "Failed" => Ok(Self::Failed),
            other => Err(OpError::new(
                RefusalCode::FacetInvalid,
                format!("invalid Validation facet '{other}'"),
            )),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TermsFacet {
    Unheld,
    Held,
    Retired,
}

impl TermsFacet {
    pub fn parse(raw: &str) -> Result<Self, OpError> {
        match raw {
            "Unheld" => Ok(Self::Unheld),
            "Held" => Ok(Self::Held),
            "Retired" => Ok(Self::Retired),
            other => Err(OpError::new(
                RefusalCode::FacetInvalid,
                format!("invalid Terms facet '{other}'"),
            )),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PortColour {
    pub base: Colour,
    pub subcolour: Option<&'static str>,
}

impl PortColour {
    pub const fn erase(self) -> Colour {
        self.base
    }

    pub const fn raw(self) -> &'static str {
        match self.subcolour {
            Some(sub) => sub,
            None => self.base.as_str(),
        }
    }

    pub const fn is_subcolour(self) -> bool {
        self.subcolour.is_some()
    }
}

fn parse_base_oi2(raw: &str) -> Result<Colour, OpError> {
    Colour::parse(raw).map_err(|_| {
        OpError::new(
            RefusalCode::Oi2Port,
            format!("base colour '{raw}' is outside closed C_10"),
        )
    })
}

fn find_settled_subcolour(raw: &str) -> Option<&'static str> {
    SETTLED_SUBCOLOURS.iter().copied().find(|&item| item == raw)
}

/// OI2_PORT: accepts either a canonical C_10 base colour or a settled Base.sub subcolour.
pub fn parse_port(raw: &JsonValue) -> Result<PortColour, OpError> {
    let text = raw.as_str().ok_or_else(|| {
        OpError::new(RefusalCode::Oi2Port, "port colour must be a string")
    })?;
    if !text.contains('.') {
        let base = parse_base_oi2(text)?;
        return Ok(PortColour {
            base,
            subcolour: None,
        });
    }
    let parts: Vec<&str> = text.split('.').collect();
    if parts.len() != 2 || parts[0].is_empty() || parts[1].is_empty() {
        return Err(OpError::new(
            RefusalCode::Oi2Port,
            format!("'{text}' is not a well-formed Base.sub port"),
        ));
    }
    let base = parse_base_oi2(parts[0])?;
    let settled = find_settled_subcolour(text).ok_or_else(|| {
        OpError::new(
            RefusalCode::Oi2Port,
            format!("subcolour '{text}' is not in settled Base.sub set"),
        )
    })?;
    Ok(PortColour {
        base,
        subcolour: Some(settled),
    })
}

/// Strict Base.sub parser: rejects base-only ports and undeclared subcolours with OI2_PORT.
pub fn parse_subcolour(raw: &JsonValue) -> Result<PortColour, OpError> {
    let text = raw.as_str().ok_or_else(|| {
        OpError::new(RefusalCode::Oi2Port, "subcolour must be a string")
    })?;
    let parts: Vec<&str> = text.split('.').collect();
    if parts.len() != 2 || parts[0].is_empty() || parts[1].is_empty() {
        return Err(OpError::new(
            RefusalCode::Oi2Port,
            format!("'{text}' is not a strict Base.sub port"),
        ));
    }
    parse_port(raw)
}

pub fn check_port_refines_base(expected_base: Colour, actual: &JsonValue) -> Result<PortColour, OpError> {
    let parsed = parse_port(actual)?;
    if parsed.erase() != expected_base {
        return Err(OpError::new(
            RefusalCode::ColourMismatch,
            format!(
                "OI5_REFINES: '{}' erases to '{}', not '{}'",
                parsed.raw(),
                parsed.erase(),
                expected_base
            ),
        ));
    }
    Ok(parsed)
}

pub fn check_exact_subcolour(expected: &JsonValue, actual: &JsonValue) -> Result<PortColour, OpError> {
    let exp_parsed = parse_subcolour(expected)?;
    let act_parsed = parse_subcolour(actual)?;
    if act_parsed.raw() != exp_parsed.raw() {
        return Err(OpError::new(
            RefusalCode::ColourMismatch,
            format!(
                "OI5_REFINES: expected '{}', got '{}' (erased bases: '{}' vs '{}')",
                exp_parsed.raw(),
                act_parsed.raw(),
                exp_parsed.erase(),
                act_parsed.erase(),
            ),
        ));
    }
    Ok(act_parsed)
}

pub fn check_tree_refines_coarse(
    fine_leaves: &[JsonValue],
    fine_root: &JsonValue,
    coarse_inputs: &[Colour],
    coarse_output: Colour,
) -> Result<(), OpError> {
    let mut erased_leaves = Vec::with_capacity(fine_leaves.len());
    for raw_leaf in fine_leaves {
        erased_leaves.push(parse_port(raw_leaf)?.erase());
    }
    let root = parse_port(fine_root)?;
    if erased_leaves.as_slice() != coarse_inputs {
        return Err(OpError::new(
            RefusalCode::Oi5Refines,
            "OI5_REFINES: erased fine leaves do not match coarse inputs in planar order",
        ));
    }
    if root.erase() != coarse_output {
        return Err(OpError::new(
            RefusalCode::Oi5Refines,
            format!(
                "OI5_REFINES: erased root '{}' does not match coarse output '{}'",
                root.erase(),
                coarse_output
            ),
        ));
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LifecycleFacets {
    pub declaration: DeclarationFacet,
    pub schema_binding: SchemaBindingFacet,
    pub executor_binding: ExecutorBindingFacet,
    pub validation: ValidationFacet,
    pub terms: TermsFacet,
}

impl LifecycleFacets {
    pub const fn is_executable(self) -> bool {
        matches!(self.declaration, DeclarationFacet::Declared)
            && matches!(self.schema_binding, SchemaBindingFacet::Bound)
            && matches!(self.executor_binding, ExecutorBindingFacet::Bound)
            && matches!(self.validation, ValidationFacet::Validated)
            && matches!(self.terms, TermsFacet::Held)
    }

    pub fn parse(raw: &JsonValue) -> Result<Self, OpError> {
        let obj = raw.as_object().ok_or_else(|| {
            OpError::new(RefusalCode::FacetInvalid, "lifecycle facets must be an object")
        })?;
        for key in obj.keys() {
            if !FACET_NAMES.contains(&key.as_str()) {
                return Err(OpError::new(
                    RefusalCode::FacetUnknown,
                    format!("unknown lifecycle facet '{key}'"),
                ));
            }
        }
        for required in FACET_NAMES {
            if !obj.contains_key(required) {
                return Err(OpError::new(
                    RefusalCode::FacetMissing,
                    format!("missing lifecycle facet '{required}'"),
                ));
            }
        }
        let get_str = |axis: &str| -> Result<&str, OpError> {
            obj.get(axis)
                .and_then(JsonValue::as_str)
                .ok_or_else(|| OpError::new(RefusalCode::FacetInvalid, format!("{axis} must be string")))
        };
        Ok(Self {
            declaration: DeclarationFacet::parse(get_str("Declaration")?)?,
            schema_binding: SchemaBindingFacet::parse(get_str("SchemaBinding")?)?,
            executor_binding: ExecutorBindingFacet::parse(get_str("ExecutorBinding")?)?,
            validation: ValidationFacet::parse(get_str("Validation")?)?,
            terms: TermsFacet::parse(get_str("Terms")?)?,
        })
    }
}

pub fn check_facet_names(raw: &[JsonValue]) -> Result<(), OpError> {
    let mut seen = BTreeSet::new();
    for item in raw {
        let name = item.as_str().ok_or_else(|| {
            OpError::new(RefusalCode::FacetInvalid, "facet name must be a string")
        })?;
        if !seen.insert(name) {
            return Err(OpError::new(
                RefusalCode::FacetDuplicate,
                format!("duplicate lifecycle facet '{name}'"),
            ));
        }
    }
    for name in &seen {
        if !FACET_NAMES.contains(name) {
            return Err(OpError::new(
                RefusalCode::FacetUnknown,
                format!("unknown lifecycle facet '{name}'"),
            ));
        }
    }
    for required in FACET_NAMES {
        if !seen.contains(required) {
            return Err(OpError::new(
                RefusalCode::FacetMissing,
                format!("missing lifecycle facet '{required}'"),
            ));
        }
    }
    Ok(())
}
