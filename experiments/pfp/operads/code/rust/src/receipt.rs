//! Sovereign non-authority `DeliberationReceipt` (`authority_effect == "None"`),
//! canonical sorted-key JSON emitter, and pure-Rust SHA-256 verification.
//!
//! Byte-identical canonical payload and SHA-256 digest with Python
//! `pfp_operads.receipts.DeliberationReceipt`.
//!
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use crate::colours::{Colour, OpError, RefusalCode, Terms};
pub use crate::colours::AUTHORITY_EFFECT_NONE;
use crate::json::JsonValue;
pub use crate::sha256::{sha256_bytes, sha256_hex};

/// Sovereign non-authority deliberation receipt bound by canonical JSON SHA-256.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeliberationReceipt {
    pub receipt_id: String,
    pub op_ids: Vec<String>,
    pub input_colours: Vec<Colour>,
    pub output_colour: Colour,
    pub input_digest: String,
    pub inventory_digest: String,
    pub tree_digest: String,
    pub outcome: String,
    pub refusal_code: Option<RefusalCode>,
    pub terms: Terms,
    pub authority_effect: String,
    pub canonical_payload: String,
    pub digest_sha256: String,
}

impl DeliberationReceipt {
    /// Constructs a digest-bound `DeliberationReceipt`.
    ///
    /// Fails closed with `AuthorityViolation` if `authority_effect != "None"`,
    /// or `ReceiptTampered` on malformed `receipt_id`, `outcome`, or `refusal_code`.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        receipt_id: impl Into<String>,
        op_ids: Vec<String>,
        input_colours: Vec<Colour>,
        output_colour: Colour,
        input_digest: impl Into<String>,
        inventory_digest: impl Into<String>,
        tree_digest: impl Into<String>,
        outcome: impl Into<String>,
        refusal_code: Option<RefusalCode>,
        terms: Terms,
        authority_effect: impl Into<String>,
    ) -> Result<Self, OpError> {
        let authority_effect = authority_effect.into();
        if authority_effect != AUTHORITY_EFFECT_NONE {
            return Err(OpError::new(
                RefusalCode::AuthorityViolation,
                format!(
                    "authority_effect must be exactly 'None', got '{authority_effect}'"
                ),
            ));
        }

        let receipt_id = receipt_id.into();
        if receipt_id.trim().is_empty() {
            return Err(OpError::new(
                RefusalCode::ReceiptTampered,
                "receipt_id must be non-empty",
            ));
        }

        let outcome = outcome.into();
        if outcome != "OK" && outcome != "REFUSED" {
            return Err(OpError::new(
                RefusalCode::ReceiptTampered,
                format!("outcome must be 'OK' or 'REFUSED', got '{outcome}'"),
            ));
        }
        if outcome == "OK" && refusal_code.is_some() {
            return Err(OpError::new(
                RefusalCode::ReceiptTampered,
                "OK receipt cannot carry a refusal_code",
            ));
        }
        if outcome == "REFUSED" && refusal_code.is_none() {
            return Err(OpError::new(
                RefusalCode::ReceiptTampered,
                "REFUSED receipt must carry a refusal_code",
            ));
        }

        for op_id in &op_ids {
            if op_id.trim().is_empty() {
                return Err(OpError::new(
                    RefusalCode::ReceiptTampered,
                    "op_ids must contain non-empty strings",
                ));
            }
        }

        let mut draft = Self {
            receipt_id,
            op_ids,
            input_colours,
            output_colour,
            input_digest: input_digest.into(),
            inventory_digest: inventory_digest.into(),
            tree_digest: tree_digest.into(),
            outcome,
            refusal_code,
            terms,
            authority_effect,
            canonical_payload: String::new(),
            digest_sha256: String::new(),
        };
        let payload = draft.canonical_payload_json();
        draft.digest_sha256 = sha256_hex(payload.as_bytes());
        draft.canonical_payload = payload;
        Ok(draft)
    }

    /// Builds the canonical payload JSON object matching Python `DeliberationReceipt.create`.
    pub fn payload_json_value(&self) -> JsonValue {
        let mut map = BTreeMap::new();
        map.insert(
            "authority_effect".to_string(),
            JsonValue::Str(self.authority_effect.clone()),
        );
        map.insert(
            "input_colours".to_string(),
            JsonValue::Array(
                self.input_colours
                    .iter()
                    .map(|c| JsonValue::Str(c.as_str().to_string()))
                    .collect(),
            ),
        );
        map.insert(
            "input_digest".to_string(),
            JsonValue::Str(self.input_digest.clone()),
        );
        map.insert(
            "inventory_digest".to_string(),
            JsonValue::Str(self.inventory_digest.clone()),
        );
        map.insert(
            "op_ids".to_string(),
            JsonValue::Array(
                self.op_ids
                    .iter()
                    .map(|s| JsonValue::Str(s.clone()))
                    .collect(),
            ),
        );
        map.insert("outcome".to_string(), JsonValue::Str(self.outcome.clone()));
        map.insert(
            "output_colour".to_string(),
            JsonValue::Str(self.output_colour.as_str().to_string()),
        );
        map.insert(
            "receipt_id".to_string(),
            JsonValue::Str(self.receipt_id.clone()),
        );
        map.insert(
            "refusal_code".to_string(),
            match self.refusal_code {
                Some(c) => JsonValue::Str(c.as_str().to_string()),
                None => JsonValue::Null,
            },
        );
        map.insert(
            "terms".to_string(),
            JsonValue::Array(
                self.terms
                    .holds_on
                    .iter()
                    .map(|s| JsonValue::Str(s.clone()))
                    .collect(),
            ),
        );
        map.insert(
            "tree_digest".to_string(),
            JsonValue::Str(self.tree_digest.clone()),
        );
        JsonValue::Object(map)
    }

    /// Deterministic compact sorted-key canonical JSON of the hashed payload.
    pub fn canonical_payload_json(&self) -> String {
        self.payload_json_value().to_canonical_json_ascii()
    }

    /// Full canonical JSON including `digest_sha256`.
    pub fn to_canonical_json(&self) -> String {
        let mut val = self.payload_json_value();
        if let JsonValue::Object(ref mut map) = val {
            map.insert(
                "digest_sha256".to_string(),
                JsonValue::Str(self.digest_sha256.clone()),
            );
        }
        val.to_canonical_json_ascii()
    }

    /// Independently replays the `authority_effect == "None"` invariant and SHA-256 digest.
    pub fn verify(&self) -> Result<(), OpError> {
        if self.authority_effect != AUTHORITY_EFFECT_NONE {
            return Err(OpError::new(
                RefusalCode::AuthorityViolation,
                format!(
                    "authority_effect invariant violated: expected 'None', got '{}'",
                    self.authority_effect
                ),
            ));
        }
        let expected_payload = self.canonical_payload_json();
        let expected_digest = sha256_hex(expected_payload.as_bytes());
        if self.canonical_payload != expected_payload || self.digest_sha256 != expected_digest {
            return Err(OpError::new(
                RefusalCode::ReceiptTampered,
                format!(
                    "receipt digest mismatch: expected {expected_digest}, found {}",
                    self.digest_sha256
                ),
            ));
        }
        Ok(())
    }
}
