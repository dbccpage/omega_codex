//! Crash-recoverable, fsynced, hash-chained Write-Ahead Log (WAL) for cross-layer
//! presheaf constant gluing and `ReportQueryProblem` (`f ∘ E = q`) factorization.
//! AuthorityEffect: None.
use crate::evidence::sha256_ref;
use crate::stage::ports::Refusal;
use crate::wire_json::python_ascii_json;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

const LOCUS: &str = "omega_woland.gluing_wal";
const GENESIS_PREV_HASH: &str =
    "sha256:0000000000000000000000000000000000000000000000000000000000000000";

fn err(code: &str, message: impl Into<String>) -> Refusal {
    let mut r = Refusal::new(code, message);
    r.locus = LOCUS.into();
    r
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConstantClaimRecord {
    pub layer: String,
    pub constant_name: String,
    pub canonical_value: String,
    pub source_path: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QueryObservationRecord {
    pub state_id: String,
    pub report_projection: String,
    pub query_target: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GluingConflict {
    pub constant_name: String,
    pub first_layer: String,
    pub first_value: String,
    pub conflicting_layer: String,
    pub conflicting_value: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum GluingStatus {
    Compatible,
    Obstruction,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GluingCheckOutcome {
    pub status: GluingStatus,
    pub glued_constants: BTreeMap<String, String>,
    pub conflicts: Vec<GluingConflict>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FactorizationCollision {
    pub report_projection: String,
    pub first_state_id: String,
    pub first_query_target: String,
    pub second_state_id: String,
    pub second_query_target: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FactorizationStatus {
    Factorable,
    Collision,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FactorizationOutcome {
    pub status: FactorizationStatus,
    pub readout_map: BTreeMap<String, String>,
    pub collisions: Vec<FactorizationCollision>,
}

#[derive(Debug, Clone)]
pub struct WalGluingLedger {
    path: PathBuf,
    sequence: u64,
    tip_sha256: String,
    constant_claims: Vec<ConstantClaimRecord>,
    query_observations: Vec<QueryObservationRecord>,
    unreadable_tail_lines: Vec<String>,
    crash_recovered: bool,
}

impl WalGluingLedger {
    pub fn open_or_replay(path: impl Into<PathBuf>) -> Result<Self, Refusal> {
        let path = path.into();
        if path.exists() {
            Self::replay_from_wal(&path)
        } else {
            Ok(Self {
                path,
                sequence: 0,
                tip_sha256: GENESIS_PREV_HASH.into(),
                constant_claims: Vec::new(),
                query_observations: Vec::new(),
                unreadable_tail_lines: Vec::new(),
                crash_recovered: false,
            })
        }
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn sequence(&self) -> u64 {
        self.sequence
    }

    pub fn tip_sha256(&self) -> &str {
        &self.tip_sha256
    }

    pub fn constant_claims(&self) -> &[ConstantClaimRecord] {
        &self.constant_claims
    }

    pub fn query_observations(&self) -> &[QueryObservationRecord] {
        &self.query_observations
    }

    pub fn unreadable_tail_lines(&self) -> &[String] {
        &self.unreadable_tail_lines
    }

    pub fn crash_recovered(&self) -> bool {
        self.crash_recovered
    }

    fn compute_entry_digest(
        sequence: u64,
        prev_sha256: &str,
        kind: &str,
        payload: &Value,
    ) -> Result<String, Refusal> {
        let material = json!({
            "authority_effect": "None",
            "kind": kind,
            "payload": payload,
            "prev_entry_sha256": prev_sha256,
            "sequence": sequence,
        });
        let canonical =
            python_ascii_json(&material).map_err(|e| err("GLUING_WAL_ENCODE_FAILED", e.message))?;
        Ok(sha256_ref(canonical.as_bytes()))
    }

    fn write_fsynced_line(&self, line: &[u8]) -> Result<(), Refusal> {
        if let Some(parent) = self.path.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent)
                .map_err(|e| err("GLUING_WAL_IO_ERROR", e.to_string()))?;
        }
        let needs_newline = match File::open(&self.path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            Err(e) => return Err(err("GLUING_WAL_IO_ERROR", e.to_string())),
            Ok(mut f) => {
                let len = f
                    .metadata()
                    .map_err(|e| err("GLUING_WAL_IO_ERROR", e.to_string()))?
                    .len();
                if len == 0 {
                    false
                } else {
                    f.seek(SeekFrom::End(-1))
                        .map_err(|e| err("GLUING_WAL_IO_ERROR", e.to_string()))?;
                    let mut last = [0u8; 1];
                    f.read_exact(&mut last)
                        .map_err(|e| err("GLUING_WAL_IO_ERROR", e.to_string()))?;
                    last[0] != b'\n'
                }
            }
        };
        let mut file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(&self.path)
            .map_err(|e| err("GLUING_WAL_IO_ERROR", e.to_string()))?;
        if needs_newline {
            file.write_all(b"\n")
                .map_err(|e| err("GLUING_WAL_IO_ERROR", e.to_string()))?;
        }
        file.write_all(line)
            .map_err(|e| err("GLUING_WAL_IO_ERROR", e.to_string()))?;
        file.flush()
            .map_err(|e| err("GLUING_WAL_IO_ERROR", e.to_string()))?;
        file.sync_all()
            .map_err(|e| err("GLUING_WAL_IO_ERROR", e.to_string()))
    }

    fn append_wal_record(&mut self, kind: &str, payload: Value) -> Result<String, Refusal> {
        let next_seq = self
            .sequence
            .checked_add(1)
            .ok_or_else(|| err("GLUING_WAL_SEQUENCE_OVERFLOW", "WAL sequence overflow"))?;
        let digest = Self::compute_entry_digest(next_seq, &self.tip_sha256, kind, &payload)?;
        let record = json!({
            "authority_effect": "None",
            "entry_sha256": digest,
            "kind": kind,
            "payload": payload,
            "prev_entry_sha256": self.tip_sha256,
            "schema": "omega.woland.gluing-wal-entry.v1",
            "sequence": next_seq,
        });
        let mut line =
            python_ascii_json(&record).map_err(|e| err("GLUING_WAL_ENCODE_FAILED", e.message))?;
        line.push('\n');
        self.write_fsynced_line(line.as_bytes())?;
        self.sequence = next_seq;
        self.tip_sha256 = digest.clone();
        Ok(digest)
    }

    pub fn append_constant_claim(
        &mut self,
        layer: &str,
        constant_name: &str,
        canonical_value: &str,
        source_path: &str,
    ) -> Result<String, Refusal> {
        if layer.trim().is_empty() || constant_name.trim().is_empty() {
            return Err(err(
                "GLUING_WAL_INVALID_CLAIM",
                "layer and constant_name must be non-empty",
            ));
        }
        let claim = ConstantClaimRecord {
            layer: layer.into(),
            constant_name: constant_name.into(),
            canonical_value: canonical_value.into(),
            source_path: source_path.into(),
        };
        let payload = serde_json::to_value(&claim)
            .map_err(|e| err("GLUING_WAL_ENCODE_FAILED", e.to_string()))?;
        let digest = self.append_wal_record("CONSTANT_CLAIM", payload)?;
        self.constant_claims.push(claim);
        Ok(digest)
    }

    pub fn append_query_observation(
        &mut self,
        state_id: &str,
        report_projection: &str,
        query_target: &str,
    ) -> Result<String, Refusal> {
        if state_id.trim().is_empty() {
            return Err(err(
                "GLUING_WAL_INVALID_OBSERVATION",
                "state_id must be non-empty",
            ));
        }
        let obs = QueryObservationRecord {
            state_id: state_id.into(),
            report_projection: report_projection.into(),
            query_target: query_target.into(),
        };
        let payload = serde_json::to_value(&obs)
            .map_err(|e| err("GLUING_WAL_ENCODE_FAILED", e.to_string()))?;
        let digest = self.append_wal_record("QUERY_OBSERVATION", payload)?;
        self.query_observations.push(obs);
        Ok(digest)
    }

    pub fn replay_from_wal(path: &Path) -> Result<Self, Refusal> {
        let raw = fs::read(path).map_err(|e| err("GLUING_WAL_IO_ERROR", e.to_string()))?;
        let lines: Vec<&[u8]> = raw
            .split(|b| *b == b'\n')
            .filter(|line| !line.iter().all(u8::is_ascii_whitespace))
            .collect();
        let mut ledger = Self {
            path: path.to_path_buf(),
            sequence: 0,
            tip_sha256: GENESIS_PREV_HASH.into(),
            constant_claims: Vec::new(),
            query_observations: Vec::new(),
            unreadable_tail_lines: Vec::new(),
            crash_recovered: false,
        };
        for (idx, line) in lines.iter().enumerate() {
            let is_last = idx + 1 == lines.len();
            let parsed: Value = match std::str::from_utf8(line)
                .ok()
                .and_then(|s| serde_json::from_str(s).ok())
            {
                Some(v) => v,
                None if is_last => {
                    ledger
                        .unreadable_tail_lines
                        .push(sha256_ref(line));
                    ledger.crash_recovered = true;
                    break;
                }
                None => {
                    return Err(err(
                        "GLUING_WAL_CORRUPT_MIDLOG",
                        format!("unreadable non-tail WAL line at index {}", idx + 1),
                    ));
                }
            };
            let seq = parsed
                .get("sequence")
                .and_then(Value::as_u64)
                .ok_or_else(|| err("GLUING_WAL_SCHEMA_INVALID", "missing sequence"))?;
            let prev = parsed
                .get("prev_entry_sha256")
                .and_then(Value::as_str)
                .ok_or_else(|| err("GLUING_WAL_SCHEMA_INVALID", "missing prev_entry_sha256"))?;
            let recorded_digest = parsed
                .get("entry_sha256")
                .and_then(Value::as_str)
                .ok_or_else(|| err("GLUING_WAL_SCHEMA_INVALID", "missing entry_sha256"))?;
            let kind = parsed
                .get("kind")
                .and_then(Value::as_str)
                .ok_or_else(|| err("GLUING_WAL_SCHEMA_INVALID", "missing kind"))?;
            let payload = parsed
                .get("payload")
                .ok_or_else(|| err("GLUING_WAL_SCHEMA_INVALID", "missing payload"))?;
            if seq != ledger.sequence + 1 || prev != ledger.tip_sha256 {
                return Err(err(
                    "GLUING_WAL_CHAIN_BROKEN",
                    format!("hash chain or sequence mismatch at WAL line {}", idx + 1),
                ));
            }
            let expected_digest =
                Self::compute_entry_digest(seq, prev, kind, payload)?;
            if recorded_digest != expected_digest {
                return Err(err(
                    "GLUING_WAL_CHAIN_BROKEN",
                    format!("entry_sha256 mismatch at WAL line {}", idx + 1),
                ));
            }
            match kind {
                "CONSTANT_CLAIM" => {
                    let claim: ConstantClaimRecord = serde_json::from_value(payload.clone())
                        .map_err(|e| err("GLUING_WAL_SCHEMA_INVALID", e.to_string()))?;
                    ledger.constant_claims.push(claim);
                }
                "QUERY_OBSERVATION" => {
                    let obs: QueryObservationRecord = serde_json::from_value(payload.clone())
                        .map_err(|e| err("GLUING_WAL_SCHEMA_INVALID", e.to_string()))?;
                    ledger.query_observations.push(obs);
                }
                other => {
                    return Err(err(
                        "GLUING_WAL_SCHEMA_INVALID",
                        format!("unknown WAL entry kind: {other}"),
                    ));
                }
            }
            ledger.sequence = seq;
            ledger.tip_sha256 = recorded_digest.to_owned();
        }
        Ok(ledger)
    }

    pub fn check_presheaf_gluing(&self) -> GluingCheckOutcome {
        let mut first_seen: BTreeMap<String, (String, String)> = BTreeMap::new();
        let mut glued: BTreeMap<String, String> = BTreeMap::new();
        let mut conflicts = Vec::new();
        for claim in &self.constant_claims {
            if let Some((first_layer, first_val)) = first_seen.get(&claim.constant_name) {
                if first_val != &claim.canonical_value {
                    conflicts.push(GluingConflict {
                        constant_name: claim.constant_name.clone(),
                        first_layer: first_layer.clone(),
                        first_value: first_val.clone(),
                        conflicting_layer: claim.layer.clone(),
                        conflicting_value: claim.canonical_value.clone(),
                    });
                }
            } else {
                first_seen.insert(
                    claim.constant_name.clone(),
                    (claim.layer.clone(), claim.canonical_value.clone()),
                );
                glued.insert(claim.constant_name.clone(), claim.canonical_value.clone());
            }
        }
        for c in &conflicts {
            glued.remove(&c.constant_name);
        }
        let status = if conflicts.is_empty() {
            GluingStatus::Compatible
        } else {
            GluingStatus::Obstruction
        };
        GluingCheckOutcome {
            status,
            glued_constants: glued,
            conflicts,
        }
    }

    pub fn check_report_query_factorization(&self) -> FactorizationOutcome {
        let mut seen: BTreeMap<String, (String, String)> = BTreeMap::new();
        let mut readout_map: BTreeMap<String, String> = BTreeMap::new();
        let mut collisions = Vec::new();
        for obs in &self.query_observations {
            if let Some((first_state, first_target)) = seen.get(&obs.report_projection) {
                if first_target != &obs.query_target {
                    collisions.push(FactorizationCollision {
                        report_projection: obs.report_projection.clone(),
                        first_state_id: first_state.clone(),
                        first_query_target: first_target.clone(),
                        second_state_id: obs.state_id.clone(),
                        second_query_target: obs.query_target.clone(),
                    });
                }
            } else {
                seen.insert(
                    obs.report_projection.clone(),
                    (obs.state_id.clone(), obs.query_target.clone()),
                );
                readout_map.insert(obs.report_projection.clone(), obs.query_target.clone());
            }
        }
        for col in &collisions {
            readout_map.remove(&col.report_projection);
        }
        let status = if collisions.is_empty() {
            FactorizationStatus::Factorable
        } else {
            FactorizationStatus::Collision
        };
        FactorizationOutcome {
            status,
            readout_map,
            collisions,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wal_gluing_replays_after_torn_crash_line_and_detects_obstructions_and_collisions() {
        let dir = std::env::temp_dir().join(format!(
            "woland_gluing_wal_test_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let wal_path = dir.join("gluing.wal.jsonl");

        let mut ledger = WalGluingLedger::open_or_replay(&wal_path).unwrap();
        ledger
            .append_constant_claim("rust_core", "CORE_SEAT_COUNT", "5", "council.rs")
            .unwrap();
        ledger
            .append_constant_claim("python_contract", "CORE_SEAT_COUNT", "5", "retinue.yaml")
            .unwrap();
        ledger
            .append_query_observation("state_1", "proj_A", "PASS")
            .unwrap();
        ledger
            .append_query_observation("state_2", "proj_A", "PASS")
            .unwrap();

        // Simulate crash with torn trailing JSON line
        let mut f = OpenOptions::new().append(true).open(&wal_path).unwrap();
        f.write_all(b"{\"broken_crash_tail\":").unwrap();
        f.sync_all().unwrap();

        let replayed = WalGluingLedger::replay_from_wal(&wal_path).unwrap();
        assert!(replayed.crash_recovered());
        assert_eq!(replayed.unreadable_tail_lines().len(), 1);
        assert_eq!(replayed.sequence(), 4);

        let gluing = replayed.check_presheaf_gluing();
        assert_eq!(gluing.status, GluingStatus::Compatible);
        assert_eq!(
            gluing.glued_constants.get("CORE_SEAT_COUNT").map(String::as_str),
            Some("5")
        );

        let fact = replayed.check_report_query_factorization();
        assert_eq!(fact.status, FactorizationStatus::Factorable);
        assert_eq!(fact.readout_map.get("proj_A").map(String::as_str), Some("PASS"));

        // Now test obstruction & collision on a clean ledger
        let wal_path2 = dir.join("gluing_conflict.wal.jsonl");
        let mut ledger2 = WalGluingLedger::open_or_replay(&wal_path2).unwrap();
        ledger2
            .append_constant_claim("rust_core", "PRIMARY_GATE_COUNT", "22", "primary_gates.rs")
            .unwrap();
        ledger2
            .append_constant_claim("legacy_doc", "PRIMARY_GATE_COUNT", "25", "old_doc.md")
            .unwrap();
        ledger2
            .append_query_observation("s1", "same_report", "PASS")
            .unwrap();
        ledger2
            .append_query_observation("s2", "same_report", "REFUSE")
            .unwrap();

        let gluing2 = ledger2.check_presheaf_gluing();
        assert_eq!(gluing2.status, GluingStatus::Obstruction);
        assert_eq!(gluing2.conflicts.len(), 1);

        let fact2 = ledger2.check_report_query_factorization();
        assert_eq!(fact2.status, FactorizationStatus::Collision);
        assert_eq!(fact2.collisions.len(), 1);

        let _ = fs::remove_dir_all(&dir);
    }
}
