//! OP-18 subcolour refinement, base erasure, and 5-axis lifecycle facets.
//!
//! Bound to `omega_operad_canon::{OperadColour, TermsFacet, SUBCOLOUR_SCHEMAS}`.
//! Zero floating-point arithmetic; fail-closed refusals.
//! AuthorityEffect: None.

use std::collections::BTreeSet;
use std::fmt;

use omega_operad_canon::{OperadColour, TermsFacet, SUBCOLOUR_SCHEMAS};
use serde_json::Value;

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
pub enum SubcolourRefusalCode {
    Oi2Port,
    Oi5Refines,
    ColourMismatch,
    FacetDuplicate,
    FacetMissing,
    FacetUnknown,
    FacetInvalid,
}

impl SubcolourRefusalCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Oi2Port => "OI2_PORT",
            Self::Oi5Refines => "OI5_REFINES",
            Self::ColourMismatch => "COLOUR_MISMATCH",
            Self::FacetDuplicate => "FACET_DUPLICATE",
            Self::FacetMissing => "FACET_MISSING",
            Self::FacetUnknown => "FACET_UNKNOWN",
            Self::FacetInvalid => "FACET_INVALID",
        }
    }
}

impl fmt::Display for SubcolourRefusalCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubcolourError {
    pub code: SubcolourRefusalCode,
    pub message: String,
}

impl SubcolourError {
    pub fn new(code: SubcolourRefusalCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for SubcolourError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for SubcolourError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DeclarationFacet {
    Declared,
    Abstract,
    Synthesized,
}

impl DeclarationFacet {
    pub fn parse(raw: &str) -> Result<Self, SubcolourError> {
        match raw {
            "Declared" => Ok(Self::Declared),
            "Abstract" => Ok(Self::Abstract),
            "Synthesized" => Ok(Self::Synthesized),
            other => Err(SubcolourError::new(
                SubcolourRefusalCode::FacetInvalid,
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
    pub fn parse(raw: &str) -> Result<Self, SubcolourError> {
        match raw {
            "Unbound" => Ok(Self::Unbound),
            "Bound" => Ok(Self::Bound),
            "AnySchema" => Ok(Self::AnySchema),
            other => Err(SubcolourError::new(
                SubcolourRefusalCode::FacetInvalid,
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
    pub fn parse(raw: &str) -> Result<Self, SubcolourError> {
        match raw {
            "Unbound" => Ok(Self::Unbound),
            "Bound" => Ok(Self::Bound),
            "ExternalService" => Ok(Self::ExternalService),
            other => Err(SubcolourError::new(
                SubcolourRefusalCode::FacetInvalid,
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
    pub fn parse(raw: &str) -> Result<Self, SubcolourError> {
        match raw {
            "Unchecked" => Ok(Self::Unchecked),
            "Validated" => Ok(Self::Validated),
            "Failed" => Ok(Self::Failed),
            other => Err(SubcolourError::new(
                SubcolourRefusalCode::FacetInvalid,
                format!("invalid Validation facet '{other}'"),
            )),
        }
    }
}

fn parse_terms_facet(raw: &str) -> Result<TermsFacet, SubcolourError> {
    TermsFacet::from_name(raw).ok_or_else(|| {
        SubcolourError::new(
            SubcolourRefusalCode::FacetInvalid,
            format!("invalid Terms facet '{raw}'"),
        )
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PortColour {
    pub base: OperadColour,
    pub subcolour: Option<&'static str>,
}

impl PortColour {
    pub const fn erase(self) -> OperadColour {
        self.base
    }

    pub fn raw(self) -> &'static str {
        match self.subcolour {
            Some(sub) => sub,
            None => self.base.as_str(),
        }
    }

    pub const fn is_subcolour(self) -> bool {
        self.subcolour.is_some()
    }
}

fn parse_base_oi2(raw: &str) -> Result<OperadColour, SubcolourError> {
    OperadColour::from_name(raw).ok_or_else(|| {
        SubcolourError::new(
            SubcolourRefusalCode::Oi2Port,
            format!("base colour '{raw}' is outside closed C_10"),
        )
    })
}

fn find_settled_subcolour(raw: &str) -> Option<&'static str> {
    SUBCOLOUR_SCHEMAS
        .iter()
        .map(|(name, _)| *name)
        .find(|&item| item == raw)
}

/// `OI2_PORT`: accepts a canonical `C_10` base colour or a settled `Base.sub` subcolour.
pub fn parse_port(raw: &Value) -> Result<PortColour, SubcolourError> {
    let text = raw
        .as_str()
        .ok_or_else(|| SubcolourError::new(SubcolourRefusalCode::Oi2Port, "port colour must be a string"))?;
    if !text.contains('.') {
        let base = parse_base_oi2(text)?;
        return Ok(PortColour {
            base,
            subcolour: None,
        });
    }
    let parts: Vec<&str> = text.split('.').collect();
    if parts.len() != 2 || parts[0].is_empty() || parts[1].is_empty() {
        return Err(SubcolourError::new(
            SubcolourRefusalCode::Oi2Port,
            format!("'{text}' is not a well-formed Base.sub port"),
        ));
    }
    let base = parse_base_oi2(parts[0])?;
    let settled = find_settled_subcolour(text).ok_or_else(|| {
        SubcolourError::new(
            SubcolourRefusalCode::Oi2Port,
            format!("subcolour '{text}' is not in settled Base.sub set"),
        )
    })?;
    Ok(PortColour {
        base,
        subcolour: Some(settled),
    })
}

/// Strict `Base.sub` parser: rejects base-only ports and undeclared subcolours with `OI2_PORT`.
pub fn parse_subcolour(raw: &Value) -> Result<PortColour, SubcolourError> {
    let text = raw
        .as_str()
        .ok_or_else(|| SubcolourError::new(SubcolourRefusalCode::Oi2Port, "subcolour must be a string"))?;
    let parts: Vec<&str> = text.split('.').collect();
    if parts.len() != 2 || parts[0].is_empty() || parts[1].is_empty() {
        return Err(SubcolourError::new(
            SubcolourRefusalCode::Oi2Port,
            format!("'{text}' is not a strict Base.sub port"),
        ));
    }
    parse_port(raw)
}

/// Base erasure projection (`Base.sub -> Base`).
pub const fn erase(port: PortColour) -> OperadColour {
    port.erase()
}

/// Returns `true` iff `actual` is a valid settled subcolour whose erased base equals `expected_base`.
pub fn refines(actual: &Value, expected_base: OperadColour) -> bool {
    parse_subcolour(actual).is_ok_and(|port| port.erase() == expected_base)
}

pub fn check_port_refines_base(
    expected_base: OperadColour,
    actual: &Value,
) -> Result<PortColour, SubcolourError> {
    let parsed = parse_port(actual)?;
    if parsed.erase() != expected_base {
        return Err(SubcolourError::new(
            SubcolourRefusalCode::ColourMismatch,
            format!(
                "OI5_REFINES: '{}' erases to '{}', not '{}'",
                parsed.raw(),
                parsed.erase().as_str(),
                expected_base.as_str()
            ),
        ));
    }
    Ok(parsed)
}

pub fn check_exact_subcolour(expected: &Value, actual: &Value) -> Result<PortColour, SubcolourError> {
    let exp_parsed = parse_subcolour(expected)?;
    let act_parsed = parse_subcolour(actual)?;
    if act_parsed.raw() != exp_parsed.raw() {
        return Err(SubcolourError::new(
            SubcolourRefusalCode::ColourMismatch,
            format!(
                "OI5_REFINES: expected '{}', got '{}' (erased bases: '{}' vs '{}')",
                exp_parsed.raw(),
                act_parsed.raw(),
                exp_parsed.erase().as_str(),
                act_parsed.erase().as_str(),
            ),
        ));
    }
    Ok(act_parsed)
}

pub fn check_tree_refines_coarse(
    fine_leaves: &[Value],
    fine_root: &Value,
    coarse_inputs: &[OperadColour],
    coarse_output: OperadColour,
) -> Result<(), SubcolourError> {
    let mut erased_leaves = Vec::with_capacity(fine_leaves.len());
    for raw_leaf in fine_leaves {
        erased_leaves.push(parse_port(raw_leaf)?.erase());
    }
    let root = parse_port(fine_root)?;
    if erased_leaves.as_slice() != coarse_inputs {
        return Err(SubcolourError::new(
            SubcolourRefusalCode::Oi5Refines,
            "OI5_REFINES: erased fine leaves do not match coarse inputs in planar order",
        ));
    }
    if root.erase() != coarse_output {
        return Err(SubcolourError::new(
            SubcolourRefusalCode::Oi5Refines,
            format!(
                "OI5_REFINES: erased root '{}' does not match coarse output '{}'",
                root.erase().as_str(),
                coarse_output.as_str()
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

    pub fn parse(raw: &Value) -> Result<Self, SubcolourError> {
        let obj = raw.as_object().ok_or_else(|| {
            SubcolourError::new(
                SubcolourRefusalCode::FacetInvalid,
                "lifecycle facets must be an object",
            )
        })?;
        for key in obj.keys() {
            if !FACET_NAMES.contains(&key.as_str()) {
                return Err(SubcolourError::new(
                    SubcolourRefusalCode::FacetUnknown,
                    format!("unknown lifecycle facet '{key}'"),
                ));
            }
        }
        for required in FACET_NAMES {
            if !obj.contains_key(required) {
                return Err(SubcolourError::new(
                    SubcolourRefusalCode::FacetMissing,
                    format!("missing lifecycle facet '{required}'"),
                ));
            }
        }
        let get_str = |axis: &str| -> Result<&str, SubcolourError> {
            obj.get(axis).and_then(Value::as_str).ok_or_else(|| {
                SubcolourError::new(
                    SubcolourRefusalCode::FacetInvalid,
                    format!("{axis} must be string"),
                )
            })
        };
        Ok(Self {
            declaration: DeclarationFacet::parse(get_str("Declaration")?)?,
            schema_binding: SchemaBindingFacet::parse(get_str("SchemaBinding")?)?,
            executor_binding: ExecutorBindingFacet::parse(get_str("ExecutorBinding")?)?,
            validation: ValidationFacet::parse(get_str("Validation")?)?,
            terms: parse_terms_facet(get_str("Terms")?)?,
        })
    }
}

pub fn check_facet_names(raw: &[Value]) -> Result<(), SubcolourError> {
    let mut seen = BTreeSet::new();
    for item in raw {
        let name = item.as_str().ok_or_else(|| {
            SubcolourError::new(
                SubcolourRefusalCode::FacetInvalid,
                "facet name must be a string",
            )
        })?;
        if !seen.insert(name) {
            return Err(SubcolourError::new(
                SubcolourRefusalCode::FacetDuplicate,
                format!("duplicate lifecycle facet '{name}'"),
            ));
        }
    }
    for name in &seen {
        if !FACET_NAMES.contains(name) {
            return Err(SubcolourError::new(
                SubcolourRefusalCode::FacetUnknown,
                format!("unknown lifecycle facet '{name}'"),
            ));
        }
    }
    for required in FACET_NAMES {
        if !seen.contains(required) {
            return Err(SubcolourError::new(
                SubcolourRefusalCode::FacetMissing,
                format!("missing lifecycle facet '{required}'"),
            ));
        }
    }
    Ok(())
}
