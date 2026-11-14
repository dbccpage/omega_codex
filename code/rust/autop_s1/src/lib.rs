//! S1 only: an executable finite AutoP profile, not the full proposed language.
//! Formal semantics: DER-342/338/339 at Codex 51089225. Legacy AutoP at
//! a3303b18 is a read-only design reference; no legacy compiler code is imported.
//!
//! Hidden state is not accessible through the public fixture API:
//! ```compile_fail
//! use omega_autop_s1::FixtureAuthority;
//! fn bypass(service: &FixtureAuthority) -> bool { service.chord }
//! ```
mod kernel;
mod profile;
mod runtime;
mod verify;

pub use kernel::{face_defects, minimum_edit};
pub use profile::{compile, CompileError, Program};
pub use runtime::{execute, FixtureAuthority, ObservationAuthority, ObservationError};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
pub use verify::{verify, Verification, VerifyError};

pub const PROFILE: &str = "omega.c5.v1";
pub const RECEIPT_SCHEMA: &str = "omega.autop.s1.receipt.v1";
pub const MAX_SOURCE_BYTES: usize = 16_384;
pub const MAX_RECEIPT_BYTES: usize = 32_768;
pub const EDGES: [(usize, usize); 5] = [(0, 1), (1, 3), (3, 2), (2, 0), (0, 3)];
pub const EDGE_NAMES: [&str; 5] = ["e01", "e13", "e32", "e20", "e03"];

pub fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

pub fn contract_digest() -> String {
    digest(
        include_str!("../contract.json")
            .replace("\r\n", "\n")
            .as_bytes(),
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Instrument {
    Chord,
    LeftFace,
    RightFace,
    OuterParity,
}

impl Instrument {
    pub fn name(self) -> &'static str {
        match self {
            Self::Chord => "chord",
            Self::LeftFace => "left_face",
            Self::RightFace => "right_face",
            Self::OuterParity => "outer_parity",
        }
    }

    pub fn read(self, outer: [bool; 4], chord: bool) -> bool {
        let left = outer[0] ^ outer[1];
        let right = outer[2] ^ outer[3];
        match self {
            Self::Chord => chord,
            Self::LeftFace => left ^ chord,
            Self::RightFace => right ^ chord,
            Self::OuterParity => left ^ right,
        }
    }

    pub(crate) fn decode(self, outer: [bool; 4], answer: bool) -> Option<bool> {
        match self {
            Self::Chord => Some(answer),
            Self::LeftFace => Some(answer ^ outer[0] ^ outer[1]),
            Self::RightFace => Some(answer ^ outer[2] ^ outer[3]),
            Self::OuterParity => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Offer {
    pub instrument: Instrument,
    pub price: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Binding {
    pub contract_sha256: String,
    pub source_sha256: String,
    pub case_id: String,
    pub version: u64,
    pub request_id: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReadRequest {
    pub binding: Binding,
    pub offer: Offer,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Reading {
    pub request: ReadRequest,
    pub value: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub edit_mask: u8,
    /// Vertex bit i is the label at vertex i; this is not the outer edge order.
    pub vertex_labels: u8,
    pub minimum_flips: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
pub enum Outcome {
    Checked { certificate: Certificate },
    Unresolved { reason: UnresolvedReason },
    Stopped { reason: StopReason },
    Refused { reason: ObservationError },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
pub enum UnresolvedReason {
    UnrepairableCompletions { completion_mask: u8 },
    MissingSeparatingInstrument,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum StopReason {
    ReadBudget,
    EditBudget,
    CostOverflow,
}

#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Work {
    /// Actual candidate-loop visits in the parity planner, including preflight.
    pub planner_candidates: u32,
    pub read_count: u32,
    pub read_price_spent: u64,
    /// Planned edits only: S1 does not mutate the observation service's state.
    pub edit_price_reserved: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Payload {
    pub schema: String,
    pub binding: Binding,
    pub selected: Option<Offer>,
    pub reading: Option<Reading>,
    pub outcome: Outcome,
    pub work: Work,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Record {
    pub payload: Payload,
    pub sha256: String,
}

impl Record {
    /// Integrity only. Anyone can recompute this; semantic checking is separate.
    pub fn seal(payload: Payload) -> Self {
        let sha256 = digest(&serde_json::to_vec(&payload).expect("bounded integer record"));
        Self { payload, sha256 }
    }
}
