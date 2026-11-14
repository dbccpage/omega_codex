//! S2 supplied finite engineering semantics. General preservation is not proved.
//! Capabilities have no source constructor and keep hidden state private.
//! ```compile_fail
//! use omega_autop_s2::FixtureCapability;
//! fn bypass(c: &FixtureCapability) -> bool { c.chord }
//! ```
mod bridge;
mod eval;
pub mod formal;
mod syntax;
mod types;
mod value;
pub use bridge::{
    invoke, invoke_with_capability, verify, verify_with_capability, BoardCapability, BoardSnapshot,
    CapabilityContext, FixtureCapability, Invocation, Receipt, ReceiptBody, RunOutcome,
    Verification,
};
use serde::{Deserialize, Serialize};
pub use types::{compile, Module};
pub const PROFILE: &str = "omega.finite.v1";
pub const MAX_SOURCE: usize = 65_536;
pub const MAX_DECLS: usize = 128;
pub const MAX_FIELDS: usize = 16;
pub const MAX_DEPTH: usize = 16;
pub const MAX_ROWS: usize = 4096;
pub const MAX_TOTAL_ROWS: u64 = 16_384;
pub const MAX_NODES: u64 = 100_000;
pub const MAX_BYTES: usize = 1_048_576;
pub const MAX_STEPS: u64 = 1_000_000;
pub type Result<T> = std::result::Result<T, Problem>;
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Problem {
    pub kind: ProblemKind,
    pub reason: String,
    pub work: Work,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProblemKind {
    Compile,
    Refused,
    Stopped,
}
impl Problem {
    fn compile(s: impl Into<String>) -> Self {
        Self {
            kind: ProblemKind::Compile,
            reason: s.into(),
            work: Work::default(),
        }
    }
    fn refused(s: impl Into<String>) -> Self {
        Self {
            kind: ProblemKind::Refused,
            reason: s.into(),
            work: Work::default(),
        }
    }
    fn stopped(s: impl Into<String>) -> Self {
        Self {
            kind: ProblemKind::Stopped,
            reason: s.into(),
            work: Work::default(),
        }
    }
}
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Work {
    pub steps: u64,
    pub expression_visits: u64,
    pub scalar_comparisons: u64,
    pub comparison_nodes: u64,
    pub value_nodes: u64,
    pub relation_rows: u64,
    pub join_pairs: u64,
    pub input_bytes: u64,
    pub output_bytes: u64,
    pub serialization_bytes_reserved: u64,
}
pub(crate) struct Meter {
    pub work: Work,
    pub fuel: u64,
}
impl Meter {
    fn new(fuel: u64) -> Result<Self> {
        if fuel > MAX_STEPS {
            return Err(Problem::refused("fuel exceeds profile maximum"));
        }
        Ok(Self {
            work: Work::default(),
            fuel,
        })
    }
    fn charge(&mut self, n: u64) -> Result<()> {
        if n > self.fuel.saturating_sub(self.work.steps) {
            return Err(Problem::stopped("fuel exhausted"));
        }
        self.work.steps += n;
        Ok(())
    }
    fn row(&mut self) -> Result<()> {
        if self.work.relation_rows == MAX_TOTAL_ROWS {
            return Err(Problem::stopped("total relation row limit"));
        }
        self.charge(1)?;
        self.work.relation_rows += 1;
        Ok(())
    }
}
pub fn contract_digest() -> String {
    omega_autop_s1::digest(
        include_str!("../contract.json")
            .replace("\r\n", "\n")
            .as_bytes(),
    )
}
