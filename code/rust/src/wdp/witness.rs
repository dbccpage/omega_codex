//! Retained registrations, reaccess receipts, and SHA-256 witness receipts.
//!
//! Port of `code/python/src/wdp/witness.py` (reconstructed from the Python). A receipt
//! digest is the SHA-256 of the canonical JSON of the receipt body, byte-for-byte the
//! Python digest for JSON-representable marks. `verify_witness` checks internal
//! consistency of a receipt; it does not authenticate who produced it.
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use super::core_types::{mismatch, AuthorityEffect, Outcome, RefusalCode, Refused, Value};
use super::digest::payload_digest;

/// Registered mark in a designated carrier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Registration {
    pub carrier_id: String,
    pub mark: Value,
    pub occurrence: i64,
    pub retained: bool,
}

impl Registration {
    /// A retained registration.
    pub fn new(carrier_id: impl Into<String>, mark: Value, occurrence: i64) -> Self {
        Self {
            carrier_id: carrier_id.into(),
            mark,
            occurrence,
            retained: true,
        }
    }
}

/// Reaccess evaluation of expected against observed digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReaccessReceipt {
    pub evaluator_id: String,
    pub expected_digest: String,
    pub observed_digest: String,
    pub matches: bool,
}

/// Witness receipt: registration, reaccess, and a digest over both.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessReceipt {
    pub registration: Registration,
    pub reaccess: ReaccessReceipt,
    pub receipt_digest: String,
    pub authority_effect: AuthorityEffect,
}

fn receipt_body(registration: &Registration, reaccess: &ReaccessReceipt) -> Value {
    let mut m = BTreeMap::new();
    m.insert("carrier_id".to_owned(), Value::from(registration.carrier_id.clone()));
    m.insert("occurrence".to_owned(), Value::from(registration.occurrence));
    m.insert("evaluator_id".to_owned(), Value::from(reaccess.evaluator_id.clone()));
    m.insert("expected_digest".to_owned(), Value::from(reaccess.expected_digest.clone()));
    m.insert("observed_digest".to_owned(), Value::from(reaccess.observed_digest.clone()));
    m.insert("matches".to_owned(), Value::from(reaccess.matches));
    Value::Map(m)
}

/// Creates a receipt for `observed_mark` against `registration`.
///
/// Refuses `NOT_RETAINED` for an unretained registration, `CERTIFICATE_MISMATCH` when
/// the digests differ, and `INVALID_INPUT` when a mark has no canonical JSON form.
pub fn make_witness(
    registration: &Registration,
    observed_mark: &Value,
    evaluator_id: &str,
) -> Outcome<WitnessReceipt> {
    if !registration.retained {
        return Err(Refused::new(
            RefusalCode::NotRetained,
            format!(
                "Registration for carrier '{}' is not retained",
                registration.carrier_id
            ),
        ));
    }
    let exp_digest = payload_digest(&registration.mark)?;
    let obs_digest = payload_digest(observed_mark)?;
    if exp_digest != obs_digest {
        return Err(mismatch(format!(
            "Observed digest {obs_digest} does not match expected {exp_digest}"
        )));
    }
    let reaccess = ReaccessReceipt {
        evaluator_id: evaluator_id.to_owned(),
        expected_digest: exp_digest,
        observed_digest: obs_digest,
        matches: true,
    };
    let receipt_digest = payload_digest(&receipt_body(registration, &reaccess))?;
    Ok(WitnessReceipt {
        registration: registration.clone(),
        reaccess,
        receipt_digest,
        authority_effect: AuthorityEffect::None,
    })
}

/// Checks that a receipt is retained, records a match, and that every digest it
/// carries recomputes from its contents.
pub fn verify_witness(receipt: &WitnessReceipt) -> Outcome<WitnessReceipt> {
    if !receipt.registration.retained {
        return Err(Refused::new(
            RefusalCode::NotRetained,
            format!(
                "Witness registration '{}' is marked not retained",
                receipt.registration.carrier_id
            ),
        ));
    }
    if !receipt.reaccess.matches {
        return Err(mismatch(
            "Witness receipt records reaccess failure (matches == False)",
        ));
    }
    let exp_digest = payload_digest(&receipt.registration.mark)?;
    if receipt.reaccess.expected_digest != exp_digest {
        return Err(mismatch(format!(
            "Registration mark digest {exp_digest} mismatch with receipt {}",
            receipt.reaccess.expected_digest
        )));
    }
    if receipt.reaccess.expected_digest != receipt.reaccess.observed_digest {
        return Err(mismatch("Reaccess expected and observed digests disagree"));
    }
    let expected_r_digest = payload_digest(&receipt_body(&receipt.registration, &receipt.reaccess))?;
    if receipt.receipt_digest != expected_r_digest {
        return Err(mismatch(format!(
            "Witness receipt digest tampered: expected {expected_r_digest}, found {}",
            receipt.receipt_digest
        )));
    }
    Ok(receipt.clone())
}
