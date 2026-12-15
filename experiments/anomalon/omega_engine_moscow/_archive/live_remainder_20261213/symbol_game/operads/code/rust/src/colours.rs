//! Canonical closed 10-colour universe `C_10`, polarity, residual effect,
//! `Terms`, and fail-closed refusal types.
//!
//! AuthorityEffect: None.

use std::collections::BTreeMap;
use std::fmt;

use crate::json::JsonValue;

/// Required literal value for `authority_effect` across all v0.0 objects.
pub const AUTHORITY_EFFECT_NONE: &str = "None";

/// Closed canonical 10-colour universe `C_10` reconciled from
/// `omega_operad_canon::OperadColour::NAMES` and `ADMITTED_FINITE_COLOURS`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Colour {
    Audit,
    Code,
    Contract,
    Diagram,
    Ledger,
    Paper,
    Post,
    Proof,
    Receipt,
    State,
}

impl Colour {
    /// All 10 canonical colours in alphabetical canonical order.
    pub const ALL: [Self; 10] = [
        Self::Audit,
        Self::Code,
        Self::Contract,
        Self::Diagram,
        Self::Ledger,
        Self::Paper,
        Self::Post,
        Self::Proof,
        Self::Receipt,
        Self::State,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Audit => "Audit",
            Self::Code => "Code",
            Self::Contract => "Contract",
            Self::Diagram => "Diagram",
            Self::Ledger => "Ledger",
            Self::Paper => "Paper",
            Self::Post => "Post",
            Self::Proof => "Proof",
            Self::Receipt => "Receipt",
            Self::State => "State",
        }
    }

    /// Parses an exact canonical colour name, refusing any undeclared name.
    pub fn parse(s: &str) -> Result<Self, OpError> {
        match s {
            "Audit" => Ok(Self::Audit),
            "Code" => Ok(Self::Code),
            "Contract" => Ok(Self::Contract),
            "Diagram" => Ok(Self::Diagram),
            "Ledger" => Ok(Self::Ledger),
            "Paper" => Ok(Self::Paper),
            "Post" => Ok(Self::Post),
            "Proof" => Ok(Self::Proof),
            "Receipt" => Ok(Self::Receipt),
            "State" => Ok(Self::State),
            other => Err(OpError::new(
                RefusalCode::InvalidColour,
                format!("undeclared colour '{other}'; closed universe C_10 only"),
            )),
        }
    }
}

impl fmt::Display for Colour {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Binary operadic polarity for v0.0 (`Plus` = constructive `O^+`, `Minus` = interrogative `O^-`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Polarity {
    Plus,
    Minus,
}

impl Polarity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Plus => "PLUS",
            Self::Minus => "MINUS",
        }
    }

    pub fn parse(s: &str) -> Result<Self, OpError> {
        match s {
            "PLUS" | "Plus" | "plus" | "CONSTRUCTIVE" | "+" => Ok(Self::Plus),
            "MINUS" | "Minus" | "minus" | "INTERROGATIVE" | "-" => Ok(Self::Minus),
            other => Err(OpError::new(
                RefusalCode::PolarityBlocked,
                format!("invalid polarity '{other}'"),
            )),
        }
    }
}

impl fmt::Display for Polarity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Canonical 4-value residual effect classification (`unknown | contractive | neutral | dilative`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResidualEffect {
    Unknown,
    Contractive,
    Neutral,
    Dilative,
}

impl ResidualEffect {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Unknown => "unknown",
            Self::Contractive => "contractive",
            Self::Neutral => "neutral",
            Self::Dilative => "dilative",
        }
    }

    pub fn parse(s: &str) -> Result<Self, OpError> {
        match s {
            "unknown" | "UNKNOWN" => Ok(Self::Unknown),
            "contractive" | "CONTRACTIVE" => Ok(Self::Contractive),
            "neutral" | "NEUTRAL" => Ok(Self::Neutral),
            "dilative" | "DILATIVE" => Ok(Self::Dilative),
            other => Err(OpError::new(
                RefusalCode::InventoryDrift,
                format!("unknown residual effect '{other}'"),
            )),
        }
    }
}

impl fmt::Display for ResidualEffect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Explicit terms under which an operation or result holds between parties.
///
/// Replaces legacy "admission" terminology per repository `AGENTS.md`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Terms {
    pub holds_on: Vec<String>,
    pub supplies_terms: Vec<String>,
}

impl Terms {
    pub fn new(holds_on: Vec<String>, supplies_terms: Vec<String>) -> Self {
        let mut h = holds_on;
        h.sort();
        h.dedup();
        let mut s = supplies_terms;
        s.sort();
        s.dedup();
        Self {
            holds_on: h,
            supplies_terms: s,
        }
    }

    pub fn holds_only<I, S>(terms: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        Self::new(terms.into_iter().map(Into::into).collect(), Vec::new())
    }

    /// Preserves caller order for exact cross-language receipt replay.
    pub fn holds_ordered<I, S>(terms: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        Self {
            holds_on: terms.into_iter().map(Into::into).collect(),
            supplies_terms: Vec::new(),
        }
    }

    pub fn merge(&self, other: &Self) -> Self {
        let mut h = self.holds_on.clone();
        h.extend(other.holds_on.iter().cloned());
        let mut s = self.supplies_terms.clone();
        s.extend(other.supplies_terms.iter().cloned());
        Self::new(h, s)
    }

    pub fn to_json(&self) -> JsonValue {
        let mut map = BTreeMap::new();
        map.insert(
            "authority_effect".to_string(),
            JsonValue::Str(AUTHORITY_EFFECT_NONE.to_string()),
        );
        map.insert(
            "holds_on".to_string(),
            JsonValue::Array(
                self.holds_on
                    .iter()
                    .map(|t| JsonValue::Str(t.clone()))
                    .collect(),
            ),
        );
        JsonValue::Object(map)
    }
}

/// Closed typed refusal codes shared across Python and Rust.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RefusalCode {
    InvalidColour,
    ArityMismatch,
    ColourMismatch,
    SlotOutOfRange,
    InvalidIdentity,
    EmptyOpId,
    PolarityBlocked,
    NoAdmissiblePath,
    CompositionLimit,
    SliceViolation,
    AuthorityViolation,
    InvalidRational,
    NonContractive,
    ProtectedGate,
    InvalidFalsePositive,
    GuardSlotInvalid,
    DuplicateOperation,
    ExecutorFailed,
    DetectorFailed,
    DetectorUnavailable,
    InventoryDrift,
    ReceiptTampered,
    Oi2Port,
    Oi5Refines,
    FacetDuplicate,
    FacetMissing,
    FacetUnknown,
    FacetInvalid,
}

impl RefusalCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InvalidColour => "INVALID_COLOUR",
            Self::ArityMismatch => "ARITY_MISMATCH",
            Self::ColourMismatch => "COLOUR_MISMATCH",
            Self::SlotOutOfRange => "SLOT_OUT_OF_RANGE",
            Self::InvalidIdentity => "INVALID_IDENTITY",
            Self::EmptyOpId => "EMPTY_OP_ID",
            Self::PolarityBlocked => "POLARITY_BLOCKED",
            Self::NoAdmissiblePath => "NO_ADMISSIBLE_PATH",
            Self::CompositionLimit => "COMPOSITION_LIMIT",
            Self::SliceViolation => "SLICE_VIOLATION",
            Self::AuthorityViolation => "AUTHORITY_VIOLATION",
            Self::InvalidRational => "INVALID_RATIONAL",
            Self::NonContractive => "NON_CONTRACTIVE",
            Self::ProtectedGate => "PROTECTED_GATE",
            Self::InvalidFalsePositive => "INVALID_FALSE_POSITIVE",
            Self::GuardSlotInvalid => "GUARD_SLOT_INVALID",
            Self::DuplicateOperation => "DUPLICATE_OPERATION",
            Self::ExecutorFailed => "EXECUTOR_FAILED",
            Self::DetectorFailed => "DETECTOR_FAILED",
            Self::DetectorUnavailable => "DETECTOR_UNAVAILABLE",
            Self::InventoryDrift => "INVENTORY_DRIFT",
            Self::ReceiptTampered => "RECEIPT_TAMPERED",
            Self::Oi2Port => "OI2_PORT",
            Self::Oi5Refines => "OI5_REFINES",
            Self::FacetDuplicate => "FACET_DUPLICATE",
            Self::FacetMissing => "FACET_MISSING",
            Self::FacetUnknown => "FACET_UNKNOWN",
            Self::FacetInvalid => "FACET_INVALID",
        }
    }

    pub fn parse(s: &str) -> Result<Self, OpError> {
        match s {
            "INVALID_COLOUR" => Ok(Self::InvalidColour),
            "ARITY_MISMATCH" => Ok(Self::ArityMismatch),
            "COLOUR_MISMATCH" => Ok(Self::ColourMismatch),
            "SLOT_OUT_OF_RANGE" => Ok(Self::SlotOutOfRange),
            "INVALID_IDENTITY" => Ok(Self::InvalidIdentity),
            "EMPTY_OP_ID" => Ok(Self::EmptyOpId),
            "POLARITY_BLOCKED" => Ok(Self::PolarityBlocked),
            "NO_ADMISSIBLE_PATH" => Ok(Self::NoAdmissiblePath),
            "COMPOSITION_LIMIT" => Ok(Self::CompositionLimit),
            "SLICE_VIOLATION" => Ok(Self::SliceViolation),
            "AUTHORITY_VIOLATION" => Ok(Self::AuthorityViolation),
            "INVALID_RATIONAL" => Ok(Self::InvalidRational),
            "NON_CONTRACTIVE" => Ok(Self::NonContractive),
            "PROTECTED_GATE" => Ok(Self::ProtectedGate),
            "INVALID_FALSE_POSITIVE" => Ok(Self::InvalidFalsePositive),
            "GUARD_SLOT_INVALID" => Ok(Self::GuardSlotInvalid),
            "DUPLICATE_OPERATION" => Ok(Self::DuplicateOperation),
            "EXECUTOR_FAILED" => Ok(Self::ExecutorFailed),
            "DETECTOR_FAILED" => Ok(Self::DetectorFailed),
            "DETECTOR_UNAVAILABLE" => Ok(Self::DetectorUnavailable),
            "INVENTORY_DRIFT" => Ok(Self::InventoryDrift),
            "RECEIPT_TAMPERED" => Ok(Self::ReceiptTampered),
            "OI2_PORT" => Ok(Self::Oi2Port),
            "OI5_REFINES" => Ok(Self::Oi5Refines),
            "FACET_DUPLICATE" => Ok(Self::FacetDuplicate),
            "FACET_MISSING" => Ok(Self::FacetMissing),
            "FACET_UNKNOWN" => Ok(Self::FacetUnknown),
            "FACET_INVALID" => Ok(Self::FacetInvalid),
            other => Err(OpError::new(
                RefusalCode::InventoryDrift,
                format!("unknown refusal code '{other}'"),
            )),
        }
    }
}

impl fmt::Display for RefusalCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Typed fail-closed error carrying a stable `RefusalCode` and explanation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpError {
    pub code: RefusalCode,
    pub message: String,
}

impl OpError {
    pub fn new(code: RefusalCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for OpError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for OpError {}
