//! Closed operad type vocabularies and deterministic JSON/Python renderings.
//!
//! Each closed vocabulary the operad host uses (colours, DDC letters, capability kinds, lifecycle
//! facets, dispositions, ...) is registered once in [`types::OPERAD_TYPES`], while [`DdcOp`] is
//! re-exported directly from [`engine_types::ddc_op::DdcOp`] so only one DDC alphabet exists in the
//! workspace.
//!
//! AuthorityEffect: None. This crate names values; it admits, executes and certifies nothing.

pub mod render;
pub mod subcolour;
pub mod types;

use serde::{Deserialize, Serialize};

pub use engine_types::ddc_op::DdcOp;
pub use subcolour::{schema_of, SUBCOLOUR_SCHEMAS};
pub use types::{admit_operand_ddc_motif, type_by_id, DdcMotifError, OPERAD_TYPES, PYTHON_ENUMS};

/// The registry family a type belongs to; one YAML file per family.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Family {
    CapabilitiesAndLifecycle,
    ColoursAndWires,
    Operations,
    SignatureFamilies,
    Operands,
    ImmuneAndNegative,
}

impl Family {
    pub const ALL: [Family; 6] = [
        Family::CapabilitiesAndLifecycle,
        Family::ColoursAndWires,
        Family::Operations,
        Family::SignatureFamilies,
        Family::Operands,
        Family::ImmuneAndNegative,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            Family::CapabilitiesAndLifecycle => "capabilities_and_lifecycle",
            Family::ColoursAndWires => "colours_and_wires",
            Family::Operations => "operations",
            Family::SignatureFamilies => "signature_families",
            Family::Operands => "operands",
            Family::ImmuneAndNegative => "immune_and_negative",
        }
    }
}

/// `Settled` when every source agrees; `Proposed` while a decision is still open.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    Settled,
    Proposed,
}

impl Status {
    pub fn as_str(self) -> &'static str {
        match self {
            Status::Settled => "SETTLED",
            Status::Proposed => "PROPOSED",
        }
    }
}

/// One operad type: its canonical value set and, while `Proposed`, the decision it waits on.
#[derive(Debug, Clone, Copy)]
pub struct OperadType {
    pub id: &'static str,
    pub family: Family,
    pub description: &'static str,
    pub status: Status,
    /// A closed type admits no value outside `values`; an open one lists the values seen so far.
    pub closed: bool,
    pub values: &'static [&'static str],
    pub decision: Option<&'static str>,
    pub note: Option<&'static str>,
    /// Every value is a word over this other type's values (for example DDC motifs).
    pub letters_of: Option<&'static str>,
    /// Retired spellings and what they map to.
    pub legacy_map: &'static [(&'static str, &'static str)],
}

/// Refusal from [`OperadColour::try_admit`] when `name` is outside the closed ten.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ColourAdmitError {
    UndeclaredSort,
}

/// The ten sorts of the coloured operad. Every operation consumes colours and produces one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum OperadColour {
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

impl OperadColour {
    pub const ALL: [OperadColour; 10] = [
        OperadColour::Audit,
        OperadColour::Code,
        OperadColour::Contract,
        OperadColour::Diagram,
        OperadColour::Ledger,
        OperadColour::Paper,
        OperadColour::Post,
        OperadColour::Proof,
        OperadColour::Receipt,
        OperadColour::State,
    ];
    pub const NAMES: &'static [&'static str] = &[
        "Audit", "Code", "Contract", "Diagram", "Ledger", "Paper", "Post", "Proof", "Receipt",
        "State",
    ];

    pub fn as_str(self) -> &'static str {
        Self::NAMES[self as usize]
    }

    pub fn from_name(name: &str) -> Option<OperadColour> {
        Self::NAMES
            .iter()
            .position(|n| *n == name)
            .map(|i| Self::ALL[i])
    }

    /// OP-DEC-05: admit a colour only when it is one of the closed ten.
    pub fn try_admit(name: &str) -> Result<Self, ColourAdmitError> {
        Self::from_name(name).ok_or(ColourAdmitError::UndeclaredSort)
    }

    /// What a value of this colour is, in one line.
    pub fn meaning(self) -> &'static str {
        match self {
            OperadColour::Audit => {
                "Symmetry audit, red-team diagnostic, compliance report, or defect escalation"
            }
            OperadColour::Code => {
                "Rust/Python implementation, AST, solver module, or Pydantic schema"
            }
            OperadColour::Contract => {
                "Nomos governance contract, prime rule YAML, or API boundary specification"
            }
            OperadColour::Diagram => {
                "DIME figure, quick-start card, AST graph, or visualization artifact"
            }
            OperadColour::Ledger => {
                "Claim queue row, refusal store, hypothesis tree, or issue register entry"
            }
            OperadColour::Paper => "OEARS paper package, LaTeX source, Pandoc AST, or claim ledger",
            OperadColour::Post => "Public math post, Glossa dialect draft, or forum cadence item",
            OperadColour::Proof => {
                "Lean 4 formal proof term, math derivation, or step-truth assertion"
            }
            OperadColour::Receipt => {
                "Evidence receipt, CI report, GTLA swarm review, or SHA256 manifest"
            }
            OperadColour::State => {
                "Repository, session worktree, git ref, or execution environment state"
            }
        }
    }
}

/// The colour names as a fixed array, for callers that test membership by string.
pub const OPERAD_COLOURS: [&str; 10] = [
    "Audit", "Code", "Contract", "Diagram", "Ledger", "Paper", "Post", "Proof", "Receipt", "State",
];

/// Lifecycle facet 5 of 5 under `Terms` terminology (`Unheld`, `Held`, `Retired`).
///
/// Replaces legacy `Admission` facet names while preserving [`TermsFacet::from_legacy_name`]
/// for backward-compatible reading of `Unadmitted` / `Admitted`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum TermsFacet {
    Unheld,
    Held,
    Retired,
}

impl TermsFacet {
    pub const ALL: [TermsFacet; 3] = [
        TermsFacet::Unheld,
        TermsFacet::Held,
        TermsFacet::Retired,
    ];
    pub const NAMES: &'static [&'static str] = &["Unheld", "Held", "Retired"];

    pub const fn as_str(self) -> &'static str {
        match self {
            TermsFacet::Unheld => "Unheld",
            TermsFacet::Held => "Held",
            TermsFacet::Retired => "Retired",
        }
    }

    pub fn from_name(name: &str) -> Option<TermsFacet> {
        match name {
            "Unheld" => Some(TermsFacet::Unheld),
            "Held" => Some(TermsFacet::Held),
            "Retired" => Some(TermsFacet::Retired),
            _ => None,
        }
    }

    /// Reads canonical `TermsFacet` names as well as legacy `Unadmitted` / `Admitted` aliases.
    pub fn from_legacy_name(name: &str) -> Option<TermsFacet> {
        match name {
            "Unheld" | "Unadmitted" => Some(TermsFacet::Unheld),
            "Held" | "Admitted" => Some(TermsFacet::Held),
            "Retired" => Some(TermsFacet::Retired),
            _ => None,
        }
    }
}
