// --- begin source: omega_engine_v0.1.0__obstruction_engine__trace__replay_ledger.rs bytes=8663 sha256=bd74e3517f3517143f3727ecfd6a5220f46ed00fa57c46e1acf9527022525815
//! Deterministic replay ledger with BLAKE3 hash chaining.
//!
//! The ledger turns serializable runtime steps into a tamper-evident sequence.
//! It is intentionally independent of file IO so tests and distributed workers
//! can validate the same hash chain from in-memory artifacts.

use serde::{Deserialize, Serialize};

const PAYLOAD_DOMAIN: &[u8] = b"OMEGA_REPLAY_PAYLOAD_V1";
const ENTRY_DOMAIN: &[u8] = b"OMEGA_REPLAY_ENTRY_V1";

/// A typed wrapper for a BLAKE3 hash represented as a hex string.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Blake3Hex(pub String);

impl Blake3Hex {
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// Validates that a string is exactly 64 ASCII hex digits.
pub fn is_valid_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Generates a standardized genesis hash for a given domain.
pub fn genesis_hash(domain: &str) -> Blake3Hex {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"OMEGA_REPLAY_GENESIS_V1");
    hasher.update(domain.as_bytes());
    Blake3Hex(hasher.finalize().to_hex().to_string())
}

/// One hash-chained replay entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayEntry {
    pub index: u64,
    pub previous_hash: Blake3Hex,
    pub payload_hash: Blake3Hex,
    pub entry_hash: Blake3Hex,
}

/// A sequential collection of replay entries rooted from a genesis hash.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayLedger {
    pub genesis_hash: Blake3Hex,
    pub entries: Vec<ReplayEntry>,
}

impl ReplayLedger {
    /// Builds a hash chain over serializable payloads.
    pub fn from_payloads<T: Serialize>(payloads: &[T], genesis_hash: Blake3Hex) -> Result<Self, serde_json::Error> {
        let mut previous_hash = genesis_hash.clone();
        let mut entries = Vec::with_capacity(payloads.len());

        for (index, payload) in payloads.iter().enumerate() {
            let entry = replay_entry(index as u64, &previous_hash, payload)?;
            previous_hash = entry.entry_hash.clone();
            entries.push(entry);
        }

        Ok(Self { genesis_hash, entries })
    }

    /// Verifies payloads against this ledger's replay chain.
    pub fn verify_payloads<T: Serialize>(&self, payloads: &[T]) -> Result<bool, serde_json::Error> {
        if payloads.len() != self.entries.len() {
            return Ok(false);
        }

        let expected = Self::from_payloads(payloads, self.genesis_hash.clone())?;
        Ok(expected.entries == self.entries)
    }

    /// Fast structural validation of the hash chain without requiring payloads.
    ///
    /// Recomputes each `entry_hash` from `(index, previous_hash, payload_hash)`
    /// to detect terminal tampering — not just interior chain breaks.
    pub fn verify_links(&self) -> bool {
        if !is_valid_blake3_hex(self.genesis_hash.as_str()) {
            return false;
        }

        let mut prev = &self.genesis_hash;

        for (i, entry) in self.entries.iter().enumerate() {
            if entry.index != i as u64 {
                return false;
            }

            if entry.previous_hash != *prev {
                return false;
            }

            if !is_valid_blake3_hex(entry.previous_hash.as_str())
                || !is_valid_blake3_hex(entry.payload_hash.as_str())
                || !is_valid_blake3_hex(entry.entry_hash.as_str())
            {
                return false;
            }

            let expected_entry_hash =
                compute_entry_hash(entry.index, &entry.previous_hash, &entry.payload_hash);

            if entry.entry_hash != expected_entry_hash {
                return false;
            }

            prev = &entry.entry_hash;
        }

        true
    }

    /// Returns the final entry hash of the ledger, or the genesis hash if empty.
    pub fn root_hash(&self) -> &Blake3Hex {
        self.entries.last().map(|e| &e.entry_hash).unwrap_or(&self.genesis_hash)
    }
}

/// Hashes a serializable payload using serde_json bytes.
/// For canonical cross-language replay, payload types must avoid unordered maps
/// or use a canonical serializer (like BTreeMap instead of HashMap).
pub fn hash_payload<T: Serialize>(payload: &T) -> Result<Blake3Hex, serde_json::Error> {
    let bytes = serde_json::to_vec(payload)?;
    let mut hasher = blake3::Hasher::new();
    hasher.update(PAYLOAD_DOMAIN);
    hasher.update(&bytes);
    Ok(Blake3Hex(hasher.finalize().to_hex().to_string()))
}

/// Computes the entry hash from its structural components.
///
/// This is the single source of truth for entry hashing, used by both
/// `replay_entry` (construction) and `verify_links` (validation).
fn compute_entry_hash(
    index: u64,
    previous_hash: &Blake3Hex,
    payload_hash: &Blake3Hex,
) -> Blake3Hex {
    let mut hasher = blake3::Hasher::new();
    hasher.update(ENTRY_DOMAIN);
    hasher.update(&index.to_le_bytes());
    hasher.update(previous_hash.as_str().as_bytes());
    hasher.update(payload_hash.as_str().as_bytes());
    Blake3Hex(hasher.finalize().to_hex().to_string())
}

/// Computes one deterministic replay entry.
pub fn replay_entry<T: Serialize>(
    index: u64,
    previous_hash: &Blake3Hex,
    payload: &T,
) -> Result<ReplayEntry, serde_json::Error> {
    let payload_hash = hash_payload(payload)?;
    let entry_hash = compute_entry_hash(index, previous_hash, &payload_hash);

    Ok(ReplayEntry {
        index,
        previous_hash: previous_hash.clone(),
        payload_hash,
        entry_hash,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, Serialize)]
    struct Payload {
        label: &'static str,
        value: u64,
    }

    #[test]
    fn replay_chain_is_deterministic() {
        let payloads = vec![
            Payload {
                label: "a",
                value: 1,
            },
            Payload {
                label: "b",
                value: 2,
            },
        ];

        let genesis = genesis_hash("unit-test");

        let first = ReplayLedger::from_payloads(&payloads, genesis.clone()).unwrap();
        let second = ReplayLedger::from_payloads(&payloads, genesis).unwrap();

        assert_eq!(first, second);
        assert_eq!(first.entries[1].previous_hash, first.entries[0].entry_hash);
        assert!(first.verify_links());
    }

    #[test]
    fn replay_chain_rejects_tampered_payload() {
        let payloads = vec![Payload {
            label: "a",
            value: 1,
        }];
        let mut tampered = vec![Payload {
            label: "a",
            value: 2,
        }];
        
        let genesis = genesis_hash("unit-test");
        let ledger = ReplayLedger::from_payloads(&payloads, genesis.clone()).unwrap();

        assert!(ledger.verify_payloads(&payloads).unwrap());
        assert!(!ledger.verify_payloads(&tampered).unwrap());

        tampered[0].value = 1;
        assert!(ledger.verify_payloads(&tampered).unwrap());
    }

    #[test]
    fn replay_chain_rejects_tampered_entry_hash() {
        let payloads = vec![Payload { label: "a", value: 1 }];
        let genesis = genesis_hash("unit-test");
        let mut ledger = ReplayLedger::from_payloads(&payloads, genesis).unwrap();

        ledger.entries[0].entry_hash = Blake3Hex("0".repeat(64));

        assert!(!ledger.verify_payloads(&payloads).unwrap());
        assert!(!ledger.verify_links());
    }

    #[test]
    fn replay_chain_rejects_tampered_payload_hash() {
        let payloads = vec![Payload { label: "a", value: 1 }];
        let genesis = genesis_hash("unit-test");
        let mut ledger = ReplayLedger::from_payloads(&payloads, genesis).unwrap();

        ledger.entries[0].payload_hash = Blake3Hex("0".repeat(64));

        assert!(!ledger.verify_links());
        assert!(!ledger.verify_payloads(&payloads).unwrap());
    }

    #[test]
    fn replay_chain_rejects_reordered_entries() {
        let payloads = vec![
            Payload { label: "a", value: 1 },
            Payload { label: "b", value: 2 },
        ];

        let genesis = genesis_hash("unit-test");
        let mut ledger = ReplayLedger::from_payloads(&payloads, genesis).unwrap();

        ledger.entries.swap(0, 1);

        assert!(!ledger.verify_payloads(&payloads).unwrap());
        assert!(!ledger.verify_links());
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__trace__replay_ledger.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__runtime__replay_ledger.rs bytes=280 sha256=387acd64c2d2d936186b3c3400b2210d0c4c6d8e9801b791ad436726e747dd07
"//! Deterministic replay ledger with BLAKE3 hash chaining.\n//!\n//! The ledger turns serializable runtime steps into a tamper-evident sequence.\n//! It is intentionally independent of file IO so tests and distributed workers\n//! can validate the same ha
<truncated 7800 bytes>
// --- end source: omega_engine_v0.1.0__obstruction_engine__runtime__replay_ledger.rs
