//! Computation-context seam: one typed path from raw request bytes to a
//! defined operation and a total `ContextOutcome` (milestone M1).
//!
//! Order: bearer (checked by the caller), host-derived operator, byte
//! admission (EC-09a), typed command (CTX-04), accepted limits (CTX-03), the
//! closed registry (CTX-01), then the operation. The web and Python layers
//! compute nothing; they call this seam. Every response carries
//! `AuthorityEffect: None`: a resolved outcome is an answer, never a permit.

pub mod admission;
pub mod attestation;
pub mod limits;
pub mod observation_cost;
pub mod record;
pub mod replay;
pub mod refusal;
pub mod registry;

use r#type::context_outcome::ContextOutcome;
use r#type::execution_record::UnixSeconds;
use serde_json::{json, Value};

use crate::policy::MAX_IDEMPOTENCY_KEY_BYTES;
use crate::server::{App, Headers, REQUEST_KEY_HEADER};
use admission::{admit_body, Envelope};
use refusal::{ContextRefusal, RefusalCode};
use registry::{OperationId, Registry};

/// The response schema of every context route.
pub const RESPONSE_SCHEMA: &str = "omega.context.response.v1";
/// Path prefix of the context routes.
pub const PATH_PREFIX: &str = "/v1/context/";

/// The HTTP reader and byte admission use the same per-operation ceiling.
pub fn body_limit(path: &str) -> usize {
    let operation = OperationId::from_path(path.trim_start_matches(PATH_PREFIX))
        .unwrap_or(OperationId::ObservationCostSolve);
    admission::request_limits(operation).max_bytes
}

fn response(
    operation: Option<OperationId>,
    operator: Option<&str>,
    input_sha256: &str,
    instance_sha256: Option<String>,
    accepted_limits: Value,
    outcome: Value,
) -> Value {
    json!({
        "schema": RESPONSE_SCHEMA,
        "operation": operation.map(OperationId::as_str),
        "operator": operator,
        "input_sha256": input_sha256,
        "instance_sha256": instance_sha256,
        "instance_canon": instance_sha256_canon(operation),
        "accepted_limits": accepted_limits,
        "record_ref": Value::Null,
        "outcome": outcome,
        "authority_effect": "None",
    })
}

fn instance_sha256_canon(operation: Option<OperationId>) -> Value {
    match operation {
        Some(OperationId::ObservationCostSolve | OperationId::ObservationCostVerify) => {
            Value::from(observation_cost::INSTANCE_CANON)
        }
        None => Value::Null,
    }
}

fn refused(refusal: &ContextRefusal) -> Value {
    serde_json::to_value(ContextOutcome::<Value>::Refused {
        code: refusal.code.as_str().to_owned(),
        scope: refusal.scope.clone(),
    })
    .unwrap_or(Value::Null)
}

/// HTTP status for a refusal: 404 for an unknown operation, 413 for an
/// oversize body, 400 for a missing or invalid identity, 422 otherwise.
fn status_for(code: RefusalCode) -> u16 {
    match code {
        RefusalCode::UnknownOperation => 404,
        RefusalCode::Admission("INPUT_TOO_LARGE") => 413,
        RefusalCode::UserRequired | RefusalCode::UserInvalid | RefusalCode::RequestKeyInvalid => 400,
        RefusalCode::BuildUnbound | RefusalCode::RecordUnavailable | RefusalCode::RequestKeyUnavailable => 503,
        _ => 422,
    }
}

/// Route `POST /v1/context/<operation>`. The bearer token is checked before
/// this is called. The build attestation (EXE-03) is checked first: a release
/// build that is not bound refuses with `BUILD_UNBOUND`; otherwise every
/// response carries the `evidence` value.
pub fn handle(app: &App, path: &str, h: &Headers, body: &[u8]) -> (u16, Value) {
    handle_with_evidence(app, path, h, body, attestation::startup(), attestation::RELEASE)
}

/// [`handle`] with the build evidence and profile supplied, for tests.
pub fn handle_with_evidence(
    app: &App,
    path: &str,
    h: &Headers,
    body: &[u8],
    build: &contracts::build_attestation::BuildEvidence,
    release: bool,
) -> (u16, Value) {
    let evidence = match attestation::gate(build, release) {
        Ok(evidence) => evidence,
        Err(reason) => {
            let refusal = ContextRefusal::new(RefusalCode::BuildUnbound, reason);
            let mut value = response(
                OperationId::from_path(path.trim_start_matches(PATH_PREFIX)),
                None,
                &admission::input_sha256(body),
                None,
                Value::Null,
                refused(&refusal),
            );
            value["evidence"] = json!({"status": "UNBOUND", "reason": reason});
            return (status_for(refusal.code), value);
        }
    };
    let wall_start = UnixSeconds(app.deps.clock.now_secs());
    let key = match request_key(h) {
        Ok(key) => key,
        Err(refusal) => {
            let value = refusal_response(path, body, &refusal, &evidence);
            return finish(app, path, body, build, wall_start, status_for(refusal.code), value, None);
        }
    };
    match (key, &app.records) {
        (None, _) => {
            let (status, mut value, command) = handle_bound(app, path, h, body);
            value["evidence"] = evidence;
            finish(app, path, body, build, wall_start, status, value, command)
        }
        // A key promises that a retry is not run twice. With no record log
        // there is nothing to deduplicate against, so it is refused rather
        // than silently ignored.
        (Some(_), None) => {
            let refusal = ContextRefusal::new(RefusalCode::RequestKeyUnavailable, REQUEST_KEY_HEADER);
            (status_for(refusal.code), refusal_response(path, body, &refusal, &evidence))
        }
        (Some(key), Some(records)) => keyed(app, records, path, h, body, build, wall_start, &key, evidence),
    }
}

/// Read `Idempotency-Key`: absent is `None`; present, it must be 1 to
/// [`MAX_IDEMPOTENCY_KEY_BYTES`] bytes of letters, digits and `_ - . :`,
/// the same alphabet as the workbench body key.
fn request_key(h: &Headers) -> Result<Option<String>, ContextRefusal> {
    let Some(key) = h.request_key.as_deref() else {
        return Ok(None);
    };
    let ok = !key.is_empty()
        && key.len() <= MAX_IDEMPOTENCY_KEY_BYTES
        && key
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b':'));
    if ok {
        Ok(Some(key.to_owned()))
    } else {
        Err(ContextRefusal::new(RefusalCode::RequestKeyInvalid, REQUEST_KEY_HEADER))
    }
}

/// The key as the log stores it: scoped to the host-derived operator, so
/// two operators who pick the same key never see each other's answers.
fn scoped_key(operator: &str, key: &str) -> String {
    admission::input_sha256(format!("omega.context.request_key.v1\0{operator}\0{key}").as_bytes())
}

fn refusal_response(path: &str, body: &[u8], refusal: &ContextRefusal, evidence: &Value) -> Value {
    let mut value = response(
        OperationId::from_path(path.trim_start_matches(PATH_PREFIX)),
        None,
        &admission::input_sha256(body),
        None,
        Value::Null,
        refused(refusal),
    );
    value["evidence"] = evidence.clone();
    value
}

/// EXE-01: with records configured, no answer leaves without its record.
#[allow(clippy::too_many_arguments)]
fn finish(
    app: &App,
    path: &str,
    body: &[u8],
    build: &contracts::build_attestation::BuildEvidence,
    wall_start: UnixSeconds,
    status: u16,
    mut value: Value,
    command: Option<Vec<u8>>,
) -> (u16, Value) {
    let Some(records) = &app.records else {
        return (status, value);
    };
    let done = record::Finished {
        path,
        input: body,
        command: command.as_deref(),
        response: &value,
        build: attestation::build_ref(build),
        wall_start,
        wall_end: UnixSeconds(app.deps.clock.now_secs()),
    };
    match records.record(done) {
        Ok((_, reference)) => {
            value["record_ref"] = reference.to_json();
            (status, value)
        }
        Err(e) => record_unavailable(path, body, e.code, &value["evidence"]),
    }
}

fn record_unavailable(path: &str, body: &[u8], code: &str, evidence: &Value) -> (u16, Value) {
    let refusal = ContextRefusal::new(RefusalCode::RecordUnavailable, code);
    (status_for(refusal.code), refusal_response(path, body, &refusal, evidence))
}

/// A keyed request replays its stored response after acknowledgement. Before
/// dispatch the journal binds the operator's key to the path and input. A
/// pending attempt returns an unavailable response until trusted readback
/// resolves it. A missing or invalid operator is handled unkeyed.
#[allow(clippy::too_many_arguments)]
fn keyed(
    app: &App,
    records: &record::ContextRecords,
    path: &str,
    h: &Headers,
    body: &[u8],
    build: &contracts::build_attestation::BuildEvidence,
    wall_start: UnixSeconds,
    key: &str,
    evidence: Value,
) -> (u16, Value) {
    let Ok(operator) = app.user(h) else {
        let (status, mut value, command) = handle_bound(app, path, h, body);
        value["evidence"] = evidence;
        return finish(app, path, body, build, wall_start, status, value, command);
    };
    let scoped = scoped_key(operator.digest(), key);
    let input_sha256 = admission::input_sha256(body);
    let served = records.serve_keyed(&scoped, path, &input_sha256, || {
        let (status, mut value, command) = handle_bound(app, path, h, body);
        value["evidence"] = evidence.clone();
        let sealed = records.seal(record::Finished {
            path,
            input: body,
            command: command.as_deref(),
            response: &value,
            build: attestation::build_ref(build),
            wall_start,
            wall_end: UnixSeconds(app.deps.clock.now_secs()),
        })?;
        Ok((status, value, sealed))
    });
    match served {
        Ok(record::Keyed::Answer { status, response }) => (status, response),
        Ok(record::Keyed::Reused) => {
            let refusal = ContextRefusal::new(RefusalCode::RequestKeyReused, REQUEST_KEY_HEADER);
            let value = refusal_response(path, body, &refusal, &evidence);
            finish(app, path, body, build, wall_start, status_for(refusal.code), value, None)
        }
        Err(e) => record_unavailable(path, body, e.code, &evidence),
    }
}

fn handle_bound(app: &App, path: &str, h: &Headers, body: &[u8]) -> (u16, Value, Option<Vec<u8>>) {
    let input_sha256 = admission::input_sha256(body);
    let fail = |op: Option<OperationId>, operator: Option<&str>, r: ContextRefusal| {
        (
            status_for(r.code),
            response(op, operator, &input_sha256, None, Value::Null, refused(&r)),
            None,
        )
    };
    let Some(operation) = OperationId::from_path(path.trim_start_matches(PATH_PREFIX)) else {
        return fail(
            None,
            None,
            ContextRefusal::new(RefusalCode::UnknownOperation, path),
        );
    };
    let operator = match app.user(h) {
        Ok(user) => user,
        Err(denial) => {
            let code = if denial.code == "USER_REQUIRED" {
                RefusalCode::UserRequired
            } else {
                RefusalCode::UserInvalid
            };
            return fail(
                Some(operation),
                None,
                ContextRefusal::new(code, "X-Anomalon-User"),
            );
        }
    };
    let operator = operator.digest();
    let tree = match admit_body(body, operation) {
        Ok(tree) => tree,
        Err(r) => return fail(Some(operation), Some(operator), r),
    };
    let envelope = match Envelope::read(&tree, operation) {
        Ok(envelope) => envelope,
        Err(r) => return fail(Some(operation), Some(operator), r),
    };
    let command = tree.canonical_bytes().ok();
    let run = Registry::run(operation, &envelope);
    let status = match &run.outcome {
        ContextOutcome::Refused { code, .. } => status_for(RefusalCode::from_wire(code)),
        _ => 200,
    };
    (
        status,
        response(
            Some(operation),
            Some(operator),
            &input_sha256,
            run.instance_sha256,
            run.accepted_limits,
            serde_json::to_value(&run.outcome).unwrap_or(Value::Null),
        ),
        command,
    )
}
