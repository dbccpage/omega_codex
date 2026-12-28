//! Deterministic receipts. A receipt binds the operation to its outcome by
//! SHA-256 of their `serde_json` serialisations. It records what was checked;
//! it is not itself a proof of anything beyond that binding.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub const RECEIPT_SCHEMA: &str = "omega_atpu.receipt.v1";

/// What the host established about the outcome. Kept separate from
/// `outcome_kind` so a checked residual is never read as an unchecked one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Verification {
    /// `Certified`: the answer to the request is proved by checked certificates.
    AnswerCertified,
    /// `Unresolved`: no answer, but every certificate the residual carries
    /// passed the host check, so its bounds are proved.
    ResidualChecked,
    /// A stop (`Refused`, `BudgetExhausted`, `CertificateRejected`): the
    /// outcome carries no accepted evidence.
    NoAcceptedEvidence,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AtpuReceipt {
    pub schema: String,
    pub crate_version: String,
    /// The proposing engine, e.g. `cpu` or `cuda:<device name>`.
    pub engine: String,
    pub op_sha256: String,
    pub outcome_sha256: String,
    /// The outcome kind: `Certified`, `Refused`, `BudgetExhausted`, `CertificateRejected` or `Unresolved`.
    pub outcome_kind: String,
    pub verification: Verification,
}

/// SHA-256 of the `serde_json` bytes. Fails closed: no fallback digest.
pub fn sha256_json<T: Serialize>(value: &T) -> Result<String, serde_json::Error> {
    let bytes = serde_json::to_vec(value)?;
    Ok(hex::encode(Sha256::digest(&bytes)))
}
