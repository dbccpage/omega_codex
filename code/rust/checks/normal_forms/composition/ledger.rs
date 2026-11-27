//! Sealed CODA_MUR loss ledgers.
//!
//! Ports `build_sealed_loss_ledger` and `CODA_MUR_TRIGGER_ID` from
//! `normal_forms/multi_hop_composition.py`. The matching check,
//! `verify_loss_ledger_integrity` from `normal_forms/reconciliation_example.py`,
//! has the same body as `normal_forms/domain/reconciliation.py`, which is
//! already ported in [`crate::domain::reconciliation`]; it is re-exported here.

use std::collections::BTreeSet;

use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};

use crate::cochain::pyval::py_str;
use crate::domain::pyfmt::json_dumps_sorted;

pub use crate::domain::error::{DomainError, DomainResult};
pub use crate::domain::reconciliation::{loss_ledger_digest, verify_loss_ledger_integrity};

/// Default trigger name recorded on every CODA_MUR loss-ledger entry.
pub const CODA_MUR_TRIGGER_ID: &str = "coda_mur.unmapped_field_drop";

/// A row as the Python sees it: a `dict` of decoded JSON values.
pub type Row = Map<String, Value>;

/// A loss ledger: a JSON object with `trigger_id`, `erased_attributes`,
/// `record_count`, `entries`, `sealed`, `merkle_digest` and `authority_effect`.
pub type LossLedger = Value;

/// Build a SHA-256 sealed loss ledger recording the erased attributes of each source row.
///
/// Each entry carries `row_key` (Python `str()` of the row's key attribute, or of
/// the row position when the key attribute is absent), the trigger, and the
/// erased values that the row actually holds. The digest is SHA-256 over
/// `json.dumps(preimage, sort_keys=True, separators=(",", ":"))`.
pub fn build_sealed_loss_ledger<S: AsRef<str>>(
    erased_attributes: &[S],
    source_rows: &[Row],
    key_attribute: &str,
    trigger_id: &str,
) -> LossLedger {
    let sorted_erased: Vec<String> =
        erased_attributes.iter().map(|a| a.as_ref().to_string()).collect::<BTreeSet<_>>().into_iter().collect();
    let entries: Vec<Value> = source_rows
        .iter()
        .enumerate()
        .map(|(idx, row)| {
            let mut dropped = Map::new();
            for attr in &sorted_erased {
                if let Some(v) = row.get(attr) {
                    dropped.insert(attr.clone(), v.clone());
                }
            }
            let row_key = match row.get(key_attribute) {
                Some(v) => py_str(v),
                None => idx.to_string(),
            };
            json!({ "row_key": row_key, "trigger_id": trigger_id, "erased_fields": dropped })
        })
        .collect();
    let record_count = entries.len();
    let preimage = json!({
        "entries": entries,
        "erased_attributes": sorted_erased,
        "record_count": record_count,
        "trigger_id": trigger_id,
    });
    let digest: String = Sha256::digest(json_dumps_sorted(&preimage).as_bytes()).iter().map(|b| format!("{b:02x}")).collect();
    json!({
        "trigger_id": trigger_id,
        "erased_attributes": sorted_erased,
        "record_count": record_count,
        "entries": entries,
        "sealed": true,
        "merkle_digest": digest,
        "authority_effect": "None",
    })
}
