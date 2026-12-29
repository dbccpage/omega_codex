//! Execution records at the context seam (ticket EXE-01).
//!
//! With records configured, every context request writes one
//! [`ExecutionRecord`], sealed as an ENV-01 envelope, and keeps its replay
//! material (received input bytes, admitted command bytes, output bytes)
//! byte for byte in a host-only, content-addressed replay store. The record
//! binds that material by digest. The scrubber runs only on a copy, for a
//! redacted view labelled `VIEW_NOT_REPLAY_INPUT`, and nothing replays from a
//! view. Authentication material has no field to arrive in: the bearer is a
//! header, the operator is host-stamped, and admission refuses unknown body
//! fields by name. AuthorityEffect: None.

use super::admission::{admit_body, Envelope};
use super::registry::{OperationId, Registry};
use super::PATH_PREFIX;
use kernel::receipt_envelope::{self, DsseSigner, DsseVerifier, IdentityKind};
use replay::record_log::{Ack, Completeness, LogConfig, RecordLog, RequestReadback, RequestRow, ServeError, Served};
use replay::secret_scrubber::SecretScrubber;
use r#type::execution_record::{
    UnixSeconds,
    check_binary, check_retained, sha256_ref, BuildRef, ExecutionRecord, RecordMetadata, RecordRefusal,
    ReplayMaterialRef, ReplayMode, NOT_RETAINED, RECORD_SCHEMA, VIEW_LABEL,
};
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;

/// How long replay material is kept (DS25 sets the duration). When
/// `retain_replay_material` is false the record says
/// `REPLAY_MATERIAL_NOT_RETAINED` and every replay reports it unreplayable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RetentionPolicy {
    pub retain_replay_material: bool,
    pub retention_days: u32,
}

/// The host's record store: a replay store of raw bytes by digest, one
/// sealed record envelope per request, and the record log (EXE-02) whose
/// head is pinned outside the bundle and returned in every `record_ref`.
pub struct ContextRecords {
    root: PathBuf,
    policy: RetentionPolicy,
    signer: Box<dyn DsseSigner + Send + Sync>,
    counter: AtomicU64,
    log: Mutex<RecordLog>,
}

/// What a recorded request returns to the response's `record_ref`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordRef {
    pub run_id: String,
    pub record_custody: String,
    pub record_semantic: String,
    pub path: PathBuf,
    /// The log position after this record was acknowledged: the caller is
    /// the second holder of the head.
    pub log_run: String,
    pub log_segment: u64,
    pub log_len: u64,
    pub log_head: String,
}

impl RecordRef {
    pub fn to_json(&self) -> Value {
        json!({
            "run_id": self.run_id,
            "record_custody": self.record_custody,
            "record_semantic": self.record_semantic,
            "log": {
                "run": self.log_run,
                "segment": self.log_segment,
                "len": self.log_len,
                "head": self.log_head,
            },
        })
    }
}

/// Everything the seam knows about one finished request.
pub struct Finished<'a> {
    pub path: &'a str,
    pub input: &'a [u8],
    pub command: Option<&'a [u8]>,
    pub response: &'a Value,
    pub build: BuildRef,
    pub wall_start: UnixSeconds,
    pub wall_end: UnixSeconds,
}

fn refusal(code: &'static str, detail: impl Into<String>) -> RecordRefusal {
    RecordRefusal {
        code,
        detail: detail.into(),
    }
}

fn io(path: &Path, e: std::io::Error) -> RecordRefusal {
    refusal("RECORD_IO", format!("{}: {e}", path.display()))
}

/// The digest of an operation's declaration, so a record names the contract
/// it ran under. Enum fields are written by their Rust debug form, which is
/// stable within one binary.
pub fn declaration_digest(operation: OperationId) -> Result<String, RecordRefusal> {
    let d = Registry::declaration(operation);
    let value = json!({
        "id": d.id.as_str(),
        "owner": d.owner,
        "effects": format!("{:?}", d.effects),
        "budget": {
            "max_states": d.budget.max_states,
            "max_instruments": d.budget.max_instruments,
            "max_price_bits": d.budget.max_price_bits,
        },
        "idempotency": format!("{:?}", d.idempotency),
        "codex_claims": d.codex_claims,
        "evidence_slots": d.evidence_slots,
    });
    let bytes = r#type::execution_record::canonical_bytes(&value)?;
    Ok(sha256_ref(&bytes))
}

impl ContextRecords {
    /// `root` holds the bundle (replay store, record envelopes, log);
    /// `pin_dir` holds the log's head pin and must lie outside it. A new log
    /// run named `log_run` is started.
    pub fn new(
        root: impl Into<PathBuf>,
        pin_dir: &Path,
        log_run: &str,
        policy: RetentionPolicy,
        signer: Box<dyn DsseSigner + Send + Sync>,
    ) -> Result<Self, RecordRefusal> {
        let root = root.into();
        for dir in ["replay", "records"] {
            let path = root.join(dir);
            std::fs::create_dir_all(&path).map_err(|e| io(&path, e))?;
        }
        let log = RecordLog::create(&root.join("log"), pin_dir, log_run, LogConfig::default())
            .map_err(|r| refusal("RECORD_LOG", r.to_string()))?;
        Ok(Self {
            root,
            policy,
            signer,
            counter: AtomicU64::new(0),
            log: Mutex::new(log),
        })
    }

    /// Reopen an earlier log run and say how complete it is against its pin.
    pub fn recover_log(root: &Path, pin_dir: &Path, log_run: &str) -> Result<Completeness, RecordRefusal> {
        RecordLog::recover(&root.join("log"), pin_dir, log_run, LogConfig::default())
            .map(|(_, c)| c)
            .map_err(|r| refusal("RECORD_LOG", r.to_string()))
    }

    fn log_append(&self, payload: Value) -> Result<(String, Ack), RecordRefusal> {
        let mut log = self.log.lock().map_err(|_| refusal("RECORD_LOG", "log lock poisoned"))?;
        let ack = log.append(payload).map_err(|r| refusal("RECORD_LOG", r.to_string()))?;
        Ok((log.run_id().to_owned(), ack))
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    fn material_path(&self, digest: &str) -> Result<PathBuf, RecordRefusal> {
        let hex = digest
            .strip_prefix("sha256:")
            .filter(|h| h.len() == 64 && h.bytes().all(|b| b.is_ascii_hexdigit()))
            .ok_or_else(|| refusal("RECORD_DIGEST", digest.to_owned()))?;
        Ok(self.root.join("replay").join(hex))
    }

    fn put(&self, bytes: &[u8]) -> Result<String, RecordRefusal> {
        let digest = sha256_ref(bytes);
        let path = self.material_path(&digest)?;
        if !path.exists() {
            let tmp = path.with_extension("tmp");
            std::fs::write(&tmp, bytes).map_err(|e| io(&tmp, e))?;
            std::fs::rename(&tmp, &path).map_err(|e| io(&path, e))?;
        }
        Ok(digest)
    }

    /// Replay material by digest. The bytes are re-hashed on read; a file
    /// whose bytes do not match its name is refused.
    pub fn material(&self, digest: &str) -> Result<Vec<u8>, RecordRefusal> {
        let path = self.material_path(digest)?;
        let bytes = std::fs::read(&path).map_err(|_| refusal(NOT_RETAINED, digest.to_owned()))?;
        if sha256_ref(&bytes) != digest {
            return Err(refusal("RECORD_MATERIAL_TAMPERED", digest.to_owned()));
        }
        Ok(bytes)
    }

    fn next_run_id(&self, input_sha256: &str, now: u64) -> String {
        let n = self.counter.fetch_add(1, Ordering::SeqCst);
        let seed = format!("{now}\0{n}\0{}\0{input_sha256}", std::process::id());
        let digest = sha256_ref(seed.as_bytes());
        format!("run-{}", &digest[7..31])
    }

    /// Build, seal and store the record of one finished request, and append
    /// its row to the log.
    pub fn record(&self, done: Finished<'_>) -> Result<(ExecutionRecord, RecordRef), RecordRefusal> {
        let sealed = self.seal(done)?;
        let (log_run, ack) = self.log_append(sealed.log_row("record"))?;
        let reference = sealed.reference(log_run, ack.segment, ack.len, ack.head);
        Ok((sealed.record, reference))
    }

    /// Build, seal and store the record of one finished request: replay
    /// material and the record envelope. No log row is written.
    pub fn seal(&self, done: Finished<'_>) -> Result<Sealed, RecordRefusal> {
        let output = serde_json::to_vec(done.response).map_err(|e| refusal("RECORD_ENCODING", e.to_string()))?;
        let input_sha256 = sha256_ref(done.input);
        let output_sha256 = sha256_ref(&output);
        let command_sha256 = done.command.map(sha256_ref);
        let retention = if self.policy.retain_replay_material {
            self.put(done.input)?;
            if let Some(command) = done.command {
                self.put(command)?;
            }
            self.put(&output)?;
            "RETAINED"
        } else {
            NOT_RETAINED
        };
        let operation = OperationId::from_path(done.path.trim_start_matches(PATH_PREFIX));
        let text = |key: &str| done.response.get(key).and_then(Value::as_str).map(str::to_owned);
        let record = ExecutionRecord {
            schema: RECORD_SCHEMA.into(),
            run_id: self.next_run_id(&input_sha256, done.wall_start.0),
            operation: operation.map(|o| o.as_str().to_owned()),
            declaration_digest: operation.map(declaration_digest).transpose()?,
            operator: text("operator"),
            input_sha256: input_sha256.clone(),
            instance_sha256: text("instance_sha256"),
            build: done.build,
            accepted_limits: done.response.get("accepted_limits").cloned().unwrap_or(Value::Null),
            steps: Vec::new(),
            output_sha256: output_sha256.clone(),
            outcome: done.response.get("outcome").cloned().unwrap_or(Value::Null),
            replay: ReplayMaterialRef {
                retention: retention.into(),
                input_bytes: input_sha256,
                command_bytes: command_sha256,
                output_bytes: output_sha256,
            },
            metadata: RecordMetadata {
                wall_start: done.wall_start,
                wall_end: done.wall_end,
            },
        };
        let statement = record.to_statement()?;
        let envelope = receipt_envelope::seal(&statement, self.signer.as_ref())
            .map_err(|r| refusal("RECORD_ENVELOPE", r.to_string()))?
            .to_bytes()
            .map_err(|r| refusal("RECORD_ENVELOPE", r.to_string()))?;
        let path = self.root.join("records").join(format!("{}.dsse.json", record.run_id));
        std::fs::write(&path, &envelope).map_err(|e| io(&path, e))?;
        let semantic = statement
            .semantic_id()
            .map_err(|r| refusal("RECORD_ENVELOPE", r.to_string()))?
            .get(kernel::receipt_envelope::CANON_DIGEST_NAME)
            .map(|hex| format!("{}:{hex}", kernel::receipt_envelope::CANON_DIGEST_NAME))
            .unwrap_or_default();
        let record_custody = sha256_ref(&envelope);
        Ok(Sealed {
            record,
            record_custody,
            record_semantic: semantic,
            path,
        })
    }

    /// Reopen an earlier log run so that requests keyed before a restart
    /// are still found. A missing pin is refused (freshness unknown). One
    /// appended but unacknowledged row (a crash between append and
    /// checkpoint, so its response never left) is acknowledged now: a retry
    /// is then served that stored row, as it would have been without the
    /// crash. The verdict found on reopening is returned.
    pub fn reopen(
        root: impl Into<PathBuf>,
        pin_dir: &Path,
        log_run: &str,
        policy: RetentionPolicy,
        signer: Box<dyn DsseSigner + Send + Sync>,
    ) -> Result<(Self, Completeness), RecordRefusal> {
        let root = root.into();
        let (mut log, completeness) = RecordLog::recover(&root.join("log"), pin_dir, log_run, LogConfig::default())
            .map_err(|r| refusal("RECORD_LOG", r.to_string()))?;
        match &completeness {
            Completeness::Complete => {}
            Completeness::Unverifiable => {
                return Err(refusal("RECORD_LOG_UNVERIFIABLE", "no head pin; the log's freshness is unknown"));
            }
            Completeness::RecoverablePartial { unacknowledged } => {
                for row in unacknowledged.clone() {
                    log.checkpoint(row).map_err(|r| refusal("RECORD_LOG", r.to_string()))?;
                }
            }
        }
        Ok((
            Self {
                root,
                policy,
                signer,
                counter: AtomicU64::new(0),
                log: Mutex::new(log),
            },
            completeness,
        ))
    }

    /// Serve a stored request or durably mark its attempt before dispatch.
    /// The log lock covers lookup, dispatch and acknowledgement. A pending
    /// attempt must be resolved using trusted host readback.
    pub fn serve_keyed(
        &self,
        scoped_key: &str,
        path: &str,
        input_sha256: &str,
        execute: impl FnOnce() -> Result<(u16, Value, Sealed), RecordRefusal>,
    ) -> Result<Keyed, RecordRefusal> {
        let mut log = self.log.lock().map_err(|_| refusal("RECORD_LOG", "log lock poisoned"))?;
        let log_run = log.run_id().to_owned();
        let binding = keyed_binding(path, input_sha256);
        let served = log.serve_bound_once(scoped_key, &binding, || {
            let (status, response, sealed) = execute()?;
            Ok(keyed_outcome(path, input_sha256, status, response, &sealed))
        });
        let (row, stored) = match served {
            Ok(Served::Executed(row)) => (row, false),
            Ok(Served::Stored(row)) => (row, true),
            Err(ServeError::Execute(e)) => return Err(e),
            Err(ServeError::Log(r)) if r.code == "LOG_REQUEST_KEY_REUSED" => return Ok(Keyed::Reused),
            Err(ServeError::Log(r)) => return Err(refusal(r.code, r.to_string())),
        };
        drop(log);
        keyed_answer(row, stored, &self.root, &log_run, path, input_sha256)
    }

    /// Return the attempt head so a host observer can bind its readback.
    pub fn pending_keyed(
        &self, scoped_key: &str, path: &str, input_sha256: &str,
    ) -> Result<Option<String>, RecordRefusal> {
        let log = self.log.lock().map_err(|_| refusal("RECORD_LOG", "log lock poisoned"))?;
        log.pending_request(scoped_key, &keyed_binding(path, input_sha256))
            .map_err(|r| refusal(r.code, r.to_string()))
    }

    /// Resolve an attempt after an authorized host independently confirms its
    /// outcome or absence. This is a host API and does not run the operation.
    pub fn resolve_keyed(
        &self, scoped_key: &str, path: &str, input_sha256: &str, attempt_head: &str,
        readback: KeyedReadback,
    ) -> Result<(), RecordRefusal> {
        let mut log = self.log.lock().map_err(|_| refusal("RECORD_LOG", "log lock poisoned"))?;
        let readback = match readback {
            KeyedReadback::Completed { status, response, sealed } => {
                let output = serde_json::to_vec(&response).map_err(|e| refusal("RECORD_ENCODING", e.to_string()))?;
                let operation = OperationId::from_path(path.trim_start_matches(PATH_PREFIX)).map(OperationId::as_str);
                if sealed.record.input_sha256.strip_prefix("sha256:") != Some(input_sha256)
                    || sealed.record.output_sha256 != sha256_ref(&output)
                    || sealed.record.operation.as_deref() != operation
                {
                    return Err(refusal("RECORD_READBACK_MISMATCH", "sealed record does not match the request and response bytes"));
                }
                RequestReadback::Completed(keyed_outcome(path, input_sha256, status, response, &sealed))
            }
            KeyedReadback::DidNotExecute => RequestReadback::DidNotExecute,
        };
        log.resolve_pending(scoped_key, &keyed_binding(path, input_sha256), attempt_head, readback)
            .map_err(|r| refusal(r.code, r.to_string()))
    }
}

fn keyed_binding(path: &str, input_sha256: &str) -> Value {
    json!({"path": path, "input_sha256": input_sha256})
}

fn keyed_outcome(path: &str, input_sha256: &str, status: u16, response: Value, sealed: &Sealed) -> Value {
    json!({
        "path": path,
        "input_sha256": input_sha256,
        "status": status,
        "response": response,
        "record": sealed.log_row("record"),
    })
}

/// A trusted host's observation of the keyed attempt.
pub enum KeyedReadback {
    Completed { status: u16, response: Value, sealed: Box<Sealed> },
    DidNotExecute,
}

/// Rebuild the HTTP answer from a request row. The response is the stored
/// one byte for byte, with `record_ref` naming the row's log position, plus
/// a `request_key` member saying whether it ran now or was served stored.
fn keyed_answer(
    row: RequestRow,
    stored: bool,
    root: &Path,
    log_run: &str,
    path: &str,
    input_sha256: &str,
) -> Result<Keyed, RecordRefusal> {
    let o = &row.outcome;
    let shape = || refusal("RECORD_LOG", "a stored request row has the wrong shape");
    let text = |v: &Value, key: &str| v.get(key).and_then(Value::as_str).map(str::to_owned).ok_or_else(shape);
    if text(o, "path")? != path || text(o, "input_sha256")? != input_sha256 {
        return Ok(Keyed::Reused);
    }
    let status = o
        .get("status")
        .and_then(Value::as_u64)
        .and_then(|s| u16::try_from(s).ok())
        .ok_or_else(shape)?;
    let record = o.get("record").ok_or_else(shape)?;
    let run_id = text(record, "run_id")?;
    let reference = RecordRef {
        path: root.join("records").join(format!("{run_id}.dsse.json")),
        run_id,
        record_custody: text(record, "record_custody")?,
        record_semantic: text(record, "record_semantic")?,
        log_run: log_run.to_owned(),
        log_segment: row.segment,
        log_len: row.len,
        log_head: row.head,
    };
    let mut response = o.get("response").cloned().ok_or_else(shape)?;
    response["record_ref"] = reference.to_json();
    response["request_key"] = json!({"served": if stored { "STORED" } else { "EXECUTED" }});
    Ok(Keyed::Answer { status, response })
}

/// What a keyed request gets back.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Keyed {
    /// Ran now, or served from the stored row.
    Answer { status: u16, response: Value },
    /// The key was used before for another path or other input bytes.
    Reused,
}

/// A sealed record whose log row is not yet written.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sealed {
    pub record: ExecutionRecord,
    pub record_custody: String,
    pub record_semantic: String,
    pub path: PathBuf,
}

impl Sealed {
    fn log_row(&self, kind: &str) -> Value {
        json!({
            "kind": kind,
            "run_id": self.record.run_id,
            "record_custody": self.record_custody,
            "record_semantic": self.record_semantic,
            // The record's own wall times, so a log reader (the OTLP
            // projection) has the request's recorded interval, not a guess.
            "wall_start": self.record.metadata.wall_start,
            "wall_end": self.record.metadata.wall_end,
        })
    }

    fn reference(&self, log_run: String, segment: u64, len: u64, head: String) -> RecordRef {
        RecordRef {
            run_id: self.record.run_id.clone(),
            record_custody: self.record_custody.clone(),
            record_semantic: self.record_semantic.clone(),
            path: self.path.clone(),
            log_run,
            log_segment: segment,
            log_len: len,
            log_head: head,
        }
    }
}

/// Read a sealed record back: ENV-01 verification, then the record shape.
pub fn read_record(envelope_bytes: &[u8], verifier: &dyn DsseVerifier) -> Result<ExecutionRecord, RecordRefusal> {
    let receipt = receipt_envelope::verify(envelope_bytes, verifier).map_err(|r| refusal("RECORD_ENVELOPE", r.to_string()))?;
    let _ = receipt.link(IdentityKind::Custody);
    ExecutionRecord::from_statement(&receipt.statement)
}

/// The result of re-executing a record from its replay material.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayReport {
    pub instance_sha256: Option<String>,
    pub agrees: bool,
}

fn execute(operation: OperationId, input: &[u8]) -> Result<(Option<String>, Value), RecordRefusal> {
    let tree = admit_body(input, operation).map_err(|r| refusal("REPLAY_REFUSED", format!("{}: {}", r.code.as_str(), r.scope)))?;
    let envelope = Envelope::read(&tree, operation).map_err(|r| refusal("REPLAY_REFUSED", format!("{}: {}", r.code.as_str(), r.scope)))?;
    let run = Registry::run(operation, &envelope);
    let outcome = serde_json::to_value(&run.outcome).map_err(|e| refusal("RECORD_ENCODING", e.to_string()))?;
    Ok((run.instance_sha256, outcome))
}

/// Re-execute `record` from the replay store. The binary pin (DX9) and the
/// retention status are checked first; then the stored input bytes are
/// admitted and run again, and the instance digest and outcome compared.
pub fn replay(
    records: &ContextRecords,
    record: &ExecutionRecord,
    mode: ReplayMode,
    current_executable: Option<&str>,
) -> Result<ReplayReport, RecordRefusal> {
    check_binary(record, mode, current_executable)?;
    check_retained(record)?;
    let operation = record
        .operation
        .as_deref()
        .and_then(OperationId::from_path)
        .ok_or_else(|| refusal("REPLAY_REFUSED", "the record names no operation"))?;
    let input = records.material(&record.replay.input_bytes)?;
    let (instance_sha256, outcome) = execute(operation, &input)?;
    let agrees = instance_sha256 == record.instance_sha256 && outcome == record.outcome;
    Ok(ReplayReport {
        instance_sha256,
        agrees,
    })
}

/// A redacted view: the scrubber over a copy of the record and of its input
/// text. It has its own digest and is never a replay input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RedactedView {
    pub bytes: Vec<u8>,
    pub sha256: String,
    pub redacted: usize,
}

pub fn redacted_view(records: &ContextRecords, record: &ExecutionRecord) -> Result<RedactedView, RecordRefusal> {
    let scrubber = SecretScrubber::new();
    let record_text = String::from_utf8(record.canonical_bytes()?).map_err(|e| refusal("RECORD_ENCODING", e.to_string()))?;
    let (record_view, a) = scrubber.scrub(&record_text);
    let input_view = match records.material(&record.replay.input_bytes) {
        Ok(bytes) => {
            let text = String::from_utf8_lossy(&bytes).into_owned();
            let (view, b) = scrubber.scrub(&text);
            (Value::from(view.into_owned()), b.redacted)
        }
        Err(_) => (Value::from(NOT_RETAINED), 0),
    };
    let redacted = a.redacted + input_view.1;
    let value = json!({
        "label": VIEW_LABEL,
        "record": record_view.into_owned(),
        "input": input_view.0,
        "scrub_report": {"redacted": redacted},
    });
    let bytes = serde_json::to_vec(&value).map_err(|e| refusal("RECORD_ENCODING", e.to_string()))?;
    Ok(RedactedView {
        sha256: sha256_ref(&bytes),
        bytes,
        redacted,
    })
}

/// Run supplied bytes as a replay input. A redacted view is refused by its
/// label before anything is admitted.
pub fn replay_input(operation: OperationId, bytes: &[u8]) -> Result<(Option<String>, Value), RecordRefusal> {
    let labelled = serde_json::from_slice::<Value>(bytes)
        .ok()
        .and_then(|v| v.get("label").and_then(Value::as_str).map(str::to_owned));
    if labelled.as_deref() == Some(VIEW_LABEL) {
        return Err(refusal(VIEW_LABEL, "a redacted view is never a replay input"));
    }
    execute(operation, bytes)
}
