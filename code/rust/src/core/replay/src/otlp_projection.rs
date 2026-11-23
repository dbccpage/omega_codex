//! OTLP projection of a record log (ticket EXP-02, plan
//! `https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf636686ef58484dcc72fbd69d1/omega_engine_ppo/plans/event_log.md`; idea OTEL-01; C6, C7, C9, C25, C26, C40, C44).
//!
//! One-way and deterministic. [`project`] reads a recovered [`RecordLog`]
//! and writes an OTLP/JSON `ExportTraceServiceRequest`; nothing reads OTLP
//! back, and the OTLP bytes are never hashed or treated as canonical (C9).
//!
//! - `traceId` is derived from the run id and the run's genesis root;
//!   `spanId` from the trace id and the row's chained `record_sha256`, so the
//!   same log exports to the same bytes and a changed byte anywhere before a
//!   row changes that row's span id (C6).
//! - No time is invented, inferred or repaired. A row that records a wall
//!   time is a span over that time: an intent and its outcome are one span;
//!   an intent with no outcome is an `Error` span with `error.type =
//!   omega.orphan_intent`; an outcome with no intent is a zero-length
//!   `Error` span at its own `wall_end` with `error.type =
//!   omega.unpaired_outcome`; a request or record row is a span over the
//!   `wall_start`/`wall_end` its record carries. An end before its start is
//!   refused (`EXPORT_TIME_REVERSED`), never clamped; a wall time of 0 is
//!   refused (`EXPORT_TIME_UNSET`); a run with no timed row is refused
//!   (`EXPORT_NO_TIMED_ROWS`), since the root span would have no time.
//! - A row that records no time (a selection, a segment start, an older
//!   request or record row, anything else) is not a span and not a link.
//!   It is an OTLP log record, `event_name = omega.untimed_row`, with no
//!   time member at all, on the root span of this same export. A log record
//!   never names a span that is not exported. The [`OtlpExport`] is
//!   therefore two OTLP requests: `traces` and `logs`.
//! - A rolled-over segment's first row names the previous segment's head by
//!   `omega.segment.previous_head_record_sha256`, the record hash its span
//!   or log record carries as `omega.record.sha256`. Only a run whose log
//!   matches its retained pin (`COMPLETE`) exports; `UNVERIFIABLE` and an
//!   unacknowledged `RECOVERABLE_PARTIAL` tail are refused until the host
//!   has reopened the run (C7).
//! - No double is ever written: [`AnyValue`] has no double variant. Decimal
//!   strings in the log stay strings here. This departs from C9 ("doubles
//!   only in the projection") under the project's no-floats rule.
//! - Every span and log record carries `omega.authorization.ceiling`. A
//!   decision id is display-only (C25).
//! - A `selection` row carries `omega.span.kind = plan` and
//!   `omega.selection.*` (C26). It records no time, so it is a log record
//!   named `plan <id>`, not a span.
//! - A row's `prompt_contract {id, digest}` maps to `gen_ai.prompt.name` and
//!   `gen_ai.prompt.version`. Content capture is `NO_CONTENT`: payload content
//!   leaves only as `omega+sha256://` references to its canonical bytes, and
//!   there is no hook that may change content (C40).
//! - Root verdict fields come only from a VRD-01 [`LggrExport`]; a span
//!   status is a VRD-01 [`SpanStatus`], which has no `Ok`. A verdict records
//!   no time, so each local and global verdict row is a log record on the
//!   root span, not a span event dated at the last effect.
//! - `omega.export.semconv_commit` names the pinned
//!   `semantic-conventions-genai` commit in `data/semconv_genai_pin.json`, not
//!   a version (C44).
//!
//! No row in any current log writer has kind `selection` or a
//! `prompt_contract` member; those two mappings are this projection's input
//! contract and are exercised by synthetic rows only.
//!
//! A projection for outside tools. It is never evidence, never hashed, never
//! read back. AuthorityEffect: None.

use crate::append_log::AppendLogRecordV1;
use crate::record_log::{genesis, Completeness, RecordLog};
use engine_types::execution_record::{canonical_bytes, EffectIntent, EffectOutcome, UnixSeconds};
use engine_types::verdict_encoding::{EncodedVerdict, LggrExport, SpanStatus};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

pub const EXPORT_SCHEMA: &str = "omega.otlp_projection.v1";
pub const SCOPE_NAME: &str = "engine_replay.otlp_projection";
pub const SERVICE_NAME: &str = "omega_engine";
pub const CONTENT_CAPTURE: &str = "NO_CONTENT";
pub const CONTENT_REF_SCHEME: &str = "omega+sha256://";
pub const ORPHAN_INTENT: &str = "omega.orphan_intent";
pub const UNPAIRED_OUTCOME: &str = "omega.unpaired_outcome";
/// The `event_name` of a log record that stands for a log row with no
/// recorded wall time.
pub const EVENT_UNTIMED_ROW: &str = "omega.untimed_row";
/// The projection grants no authority, and no log row carries an
/// authorization decision, so every span's ceiling is `NONE`.
pub const AUTHORIZATION_CEILING: &str = "NONE";
pub const CLAIM_LIMITS: &str = "projection for outside tools; never evidence, never hashed, never read back";
/// A selection string longer than this leaves only as a content reference.
pub const MAX_INLINE_STRING: usize = 256;
const SPAN_KIND_INTERNAL: u8 = 1;
const SEMCONV_PIN: &str = include_str!("../data/semconv_genai_pin.json");
const SEMCONV_PIN_SCHEMA: &str = "omega.semconv_pin.v1";

/// A typed refusal from the projection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportRefusal {
    pub code: &'static str,
    pub detail: String,
}

fn refuse(code: &'static str, detail: impl Into<String>) -> ExportRefusal {
    ExportRefusal {
        code,
        detail: detail.into(),
    }
}

impl std::fmt::Display for ExportRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for ExportRefusal {}

/// The pinned GenAI semantic-conventions commit.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SemconvPin {
    pub schema: String,
    pub repository: String,
    pub commit: String,
    pub commit_date: String,
    pub status: String,
    pub attributes_used: Vec<String>,
}

fn is_hex(text: &str, len: usize) -> bool {
    text.len() == len && text.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Read and check the pin: a 40-digit lowercase commit, never a version.
pub fn semconv_pin() -> Result<SemconvPin, ExportRefusal> {
    let pin: SemconvPin =
        serde_json::from_str(SEMCONV_PIN).map_err(|e| refuse("EXPORT_SEMCONV_PIN", e.to_string()))?;
    if pin.schema != SEMCONV_PIN_SCHEMA {
        return Err(refuse("EXPORT_SEMCONV_PIN", pin.schema));
    }
    if !is_hex(&pin.commit, 40) {
        return Err(refuse("EXPORT_SEMCONV_PIN", format!("{} is not a commit", pin.commit)));
    }
    Ok(pin)
}

/// An OTLP attribute value. There is deliberately no double variant.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum AnyValue {
    #[serde(rename = "stringValue")]
    Str(String),
    /// An int64 as decimal text (proto3 JSON mapping).
    #[serde(rename = "intValue")]
    Int(String),
    #[serde(rename = "boolValue")]
    Bool(bool),
    #[serde(rename = "arrayValue")]
    Array(ArrayValue),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ArrayValue {
    pub values: Vec<AnyValue>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct KeyValue {
    pub key: String,
    pub value: AnyValue,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct OtlpStatus {
    pub code: u8,
    #[serde(skip_serializing_if = "String::is_empty")]
    pub message: String,
}

/// OTLP status code for a VRD-01 span status: `UNSET` (0) or `ERROR` (2).
/// `OK` (1) is unreachable because [`SpanStatus`] has no such variant.
pub const fn status_code(status: SpanStatus) -> u8 {
    match status {
        SpanStatus::Unset => 0,
        SpanStatus::Error => 2,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct OtlpEvent {
    pub time_unix_nano: String,
    pub name: String,
    pub attributes: Vec<KeyValue>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct OtlpLink {
    pub trace_id: String,
    pub span_id: String,
    pub attributes: Vec<KeyValue>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct OtlpSpan {
    pub trace_id: String,
    pub span_id: String,
    #[serde(skip_serializing_if = "String::is_empty")]
    pub parent_span_id: String,
    pub name: String,
    pub kind: u8,
    pub start_time_unix_nano: String,
    pub end_time_unix_nano: String,
    pub attributes: Vec<KeyValue>,
    pub events: Vec<OtlpEvent>,
    pub links: Vec<OtlpLink>,
    pub status: OtlpStatus,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Scope {
    pub name: String,
    pub version: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ScopeSpans {
    pub scope: Scope,
    pub spans: Vec<OtlpSpan>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Resource {
    pub attributes: Vec<KeyValue>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ResourceSpans {
    pub resource: Resource,
    pub scope_spans: Vec<ScopeSpans>,
}

/// `ExportTraceServiceRequest` in OTLP/JSON.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ExportTraceServiceRequest {
    pub resource_spans: Vec<ResourceSpans>,
}

/// An OTLP log record for something that recorded no time: a log row with
/// no wall time, or a verdict event. There is no `timeUnixNano` or
/// `observedTimeUnixNano` member at all; proto3 JSON omits a zero field and
/// the OTLP data model reads a missing time as unknown, so none is written.
/// `spanId` is always the root span, which this export contains: a log
/// record never names a span that does not exist.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct OtlpLogRecord {
    pub trace_id: String,
    pub span_id: String,
    pub event_name: String,
    pub attributes: Vec<KeyValue>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ScopeLogs {
    pub scope: Scope,
    pub log_records: Vec<OtlpLogRecord>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ResourceLogs {
    pub resource: Resource,
    pub scope_logs: Vec<ScopeLogs>,
}

/// `ExportLogsServiceRequest` in OTLP/JSON.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ExportLogsServiceRequest {
    pub resource_logs: Vec<ResourceLogs>,
}

/// One run's projection: the timed rows as a trace, everything untimed as
/// log records on the trace's root span.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OtlpExport {
    pub traces: ExportTraceServiceRequest,
    pub logs: ExportLogsServiceRequest,
}

/// The two OTLP/JSON request bodies of one run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OtlpBytes {
    pub traces: Vec<u8>,
    pub logs: Vec<u8>,
}

/// Attribute builder: keys sorted, a repeated key refused.
#[derive(Default)]
struct Attrs(BTreeMap<String, AnyValue>);

impl Attrs {
    fn put(&mut self, key: &str, value: AnyValue) -> Result<(), ExportRefusal> {
        if self.0.insert(key.to_owned(), value).is_some() {
            return Err(refuse("EXPORT_DUPLICATE_ATTRIBUTE", key.to_owned()));
        }
        Ok(())
    }

    fn str(&mut self, key: &str, value: impl Into<String>) -> Result<(), ExportRefusal> {
        self.put(key, AnyValue::Str(value.into()))
    }

    fn int(&mut self, key: &str, value: u64) -> Result<(), ExportRefusal> {
        self.put(key, int_value(key, value)?)
    }

    fn bool(&mut self, key: &str, value: bool) -> Result<(), ExportRefusal> {
        self.put(key, AnyValue::Bool(value))
    }

    fn finish(self) -> Vec<KeyValue> {
        self.0.into_iter().map(|(key, value)| KeyValue { key, value }).collect()
    }
}

fn int_value(key: &str, value: u64) -> Result<AnyValue, ExportRefusal> {
    i64::try_from(value)
        .map(|v| AnyValue::Int(v.to_string()))
        .map_err(|_| refuse("EXPORT_INT_RANGE", format!("{key}: {value} exceeds int64")))
}

fn sha256_hex(parts: &[&[u8]]) -> String {
    let mut hasher = Sha256::new();
    for (i, part) in parts.iter().enumerate() {
        if i > 0 {
            hasher.update([0u8]);
        }
        hasher.update(part);
    }
    hasher.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

fn nonzero(id: String) -> Result<String, ExportRefusal> {
    if id.bytes().all(|b| b == b'0') {
        return Err(refuse("EXPORT_ZERO_ID", id));
    }
    Ok(id)
}

/// The run's trace id: 16 bytes of SHA-256 over the run id and its genesis root.
pub fn trace_id(run_id: &str) -> Result<String, ExportRefusal> {
    let root = genesis(run_id, 0).map_err(|r| refuse("EXPORT_LOG", r.to_string()))?;
    nonzero(sha256_hex(&[b"omega.otlp.trace.v1", run_id.as_bytes(), root.as_bytes()])[..32].to_owned())
}

/// A span id: 8 bytes of SHA-256 over the trace id and a tag (`root`, or a
/// row's `record_sha256`).
pub fn span_id(trace_id: &str, tag: &str) -> Result<String, ExportRefusal> {
    nonzero(sha256_hex(&[b"omega.otlp.span.v1", trace_id.as_bytes(), tag.as_bytes()])[..16].to_owned())
}

/// `omega+sha256://<hex>` over the canonical bytes of `value`.
pub fn content_ref(value: &Value) -> Result<String, ExportRefusal> {
    let bytes = canonical_bytes(value).map_err(|r| refuse("EXPORT_CONTENT_REF", r.to_string()))?;
    Ok(format!("{CONTENT_REF_SCHEME}{}", sha256_hex(&[&bytes])))
}

/// OTLP nanoseconds from a recorded wall time. Zero is an unset clock, not
/// 1970-01-01, and is refused.
fn nanos(seconds: UnixSeconds) -> Result<String, ExportRefusal> {
    if seconds.0 == 0 {
        return Err(refuse("EXPORT_TIME_UNSET", "a recorded wall time is 0"));
    }
    seconds
        .0
        .checked_mul(1_000_000_000)
        .map(|n| n.to_string())
        .ok_or_else(|| refuse("EXPORT_TIME_RANGE", seconds.0.to_string()))
}

/// A recorded interval as written: an end before its start is refused,
/// never clamped to the start.
fn interval(start: UnixSeconds, end: UnixSeconds, what: &str) -> Result<(String, String), ExportRefusal> {
    if end < start {
        return Err(refuse("EXPORT_TIME_REVERSED", format!("{what}: wall_end {} < wall_start {}", end.0, start.0)));
    }
    Ok((nanos(start)?, nanos(end)?))
}

/// The wall times a request or record row carries, when it carries both.
/// One without the other is a malformed row, not an untimed one.
fn row_times(value: &Value, row: &Row<'_>) -> Result<Option<(UnixSeconds, UnixSeconds)>, ExportRefusal> {
    let read = |key: &str| -> Result<Option<UnixSeconds>, ExportRefusal> {
        match value.get(key) {
            None => Ok(None),
            Some(v) => v
                .as_u64()
                .map(|n| Some(UnixSeconds(n)))
                .ok_or_else(|| refuse("EXPORT_ROW_SHAPE", format!("row {}: {key}", row.record.sequence))),
        }
    };
    match (read("wall_start")?, read("wall_end")?) {
        (Some(start), Some(end)) => Ok(Some((start, end))),
        (None, None) => Ok(None),
        _ => Err(refuse("EXPORT_ROW_SHAPE", format!("row {}: one wall time without the other", row.record.sequence))),
    }
}

struct Row<'a> {
    segment: u64,
    record: &'a AppendLogRecordV1,
    payload: Value,
}

impl Row<'_> {
    fn kind(&self) -> Option<&str> {
        self.payload.get("kind").and_then(Value::as_str)
    }
}

fn typed<T: for<'de> Deserialize<'de>>(row: &Row<'_>, member: &str) -> Result<T, ExportRefusal> {
    let value = row
        .payload
        .get(member)
        .cloned()
        .ok_or_else(|| refuse("EXPORT_ROW_SHAPE", format!("{} row {} has no {member}", row.kind().unwrap_or("?"), row.record.sequence)))?;
    serde_json::from_value(value).map_err(|e| refuse("EXPORT_ROW_SHAPE", format!("row {}: {e}", row.record.sequence)))
}

fn text<'v>(value: &'v Value, member: &str, row: &Row<'_>) -> Result<&'v str, ExportRefusal> {
    value
        .get(member)
        .and_then(Value::as_str)
        .ok_or_else(|| refuse("EXPORT_ROW_SHAPE", format!("row {} has no string {member}", row.record.sequence)))
}

fn common(attrs: &mut Attrs, row: &Row<'_>) -> Result<(), ExportRefusal> {
    attrs.str("omega.authorization.ceiling", AUTHORIZATION_CEILING)?;
    attrs.int("omega.log.segment", row.segment)?;
    attrs.int("omega.log.sequence", row.record.sequence)?;
    attrs.str("omega.record.sha256", row.record.record_sha256.clone())?;
    attrs.str("omega.row.kind", row.kind().unwrap_or("UNKINDED"))?;
    attrs.bool(
        "omega.log.payload_externalised",
        row.record.payload.get("kind").and_then(Value::as_str) == Some("blob"),
    )?;
    if let Some(contract) = row.payload.get("prompt_contract") {
        attrs.str("gen_ai.prompt.name", text(contract, "id", row)?)?;
        attrs.str("gen_ai.prompt.version", text(contract, "digest", row)?)?;
    }
    Ok(())
}

/// `omega.selection.<path>` for a selection row: integers and short strings
/// as values (a decimal string stays a string), arrays of those as arrays,
/// objects flattened by dotted path, and anything else, including a long
/// string, only as a content reference.
fn selection_attrs(attrs: &mut Attrs, prefix: &str, value: &Value) -> Result<(), ExportRefusal> {
    let scalar = |v: &Value| -> Result<Option<AnyValue>, ExportRefusal> {
        Ok(match v {
            Value::String(s) if s.len() <= MAX_INLINE_STRING => Some(AnyValue::Str(s.clone())),
            Value::Number(n) => match n.as_u64() {
                Some(u) => Some(int_value(prefix, u)?),
                None => n.as_i64().map(|i| AnyValue::Int(i.to_string())),
            },
            Value::Bool(b) => Some(AnyValue::Bool(*b)),
            _ => None,
        })
    };
    match value {
        Value::Object(map) => {
            for (key, member) in map {
                selection_attrs(attrs, &format!("{prefix}.{key}"), member)?;
            }
            Ok(())
        }
        Value::Array(items) => {
            let values: Option<Vec<AnyValue>> = items.iter().map(scalar).collect::<Result<_, _>>()?;
            match values {
                Some(values) => attrs.put(prefix, AnyValue::Array(ArrayValue { values })),
                None => attrs.str(&format!("{prefix}_ref"), content_ref(value)?),
            }
        }
        other => match scalar(other)? {
            Some(v) => attrs.put(prefix, v),
            None => attrs.str(&format!("{prefix}_ref"), content_ref(other)?),
        },
    }
}

fn verdict_attrs(encoded: &EncodedVerdict) -> Result<Vec<KeyValue>, ExportRefusal> {
    let mut attrs = Attrs::default();
    if let Value::Object(map) = encoded.otel_attributes() {
        for (key, value) in map {
            let s = value
                .as_str()
                .ok_or_else(|| refuse("EXPORT_VERDICT_SHAPE", key.clone()))?;
            attrs.str(&key, s)?;
        }
    }
    if attrs.0.get("omega.authorization.ceiling").is_none() {
        attrs.str("omega.authorization.ceiling", AUTHORIZATION_CEILING)?;
    }
    Ok(attrs.finish())
}

struct SpanParts {
    name: String,
    start: String,
    end: String,
    attrs: Attrs,
    status: SpanStatus,
    message: String,
}

/// What a row becomes: a span when the row records a wall time, otherwise a
/// log record on the root span. An OTLP span must have a start and an end
/// time, so an untimed row is never given an invented one.
enum Projected {
    Span(SpanParts),
    Untimed { name: String, attrs: Attrs },
}

fn untimed(name: String, attrs: Attrs) -> Projected {
    Projected::Untimed { name, attrs }
}

/// A request or record row: a span over its recorded times when it has
/// them, otherwise a log record.
fn maybe_timed(name: String, attrs: Attrs, times: Option<(UnixSeconds, UnixSeconds)>, what: &str) -> Result<Projected, ExportRefusal> {
    match times {
        None => Ok(untimed(name, attrs)),
        Some((start, end)) => {
            let (start, end) = interval(start, end, what)?;
            Ok(Projected::Span(SpanParts {
                name,
                start,
                end,
                attrs,
                status: SpanStatus::Unset,
                message: String::new(),
            }))
        }
    }
}

fn effect_span(intent: &EffectIntent, outcome: Option<(&Row<'_>, &EffectOutcome)>, mut attrs: Attrs) -> Result<SpanParts, ExportRefusal> {
    attrs.str("omega.effect.id", intent.effect_id.clone())?;
    attrs.str("omega.effect.type", intent.effect_type.clone())?;
    attrs.str(
        "omega.effect.tier",
        serde_json::to_value(intent.tier)
            .ok()
            .and_then(|v| v.as_str().map(str::to_owned))
            .unwrap_or_default(),
    )?;
    attrs.int("omega.effect.step_seq", intent.step_seq)?;
    attrs.str("omega.effect.idempotency_key", intent.idempotency_key.clone())?;
    attrs.str("omega.effect.input_digest", intent.input_digest.clone())?;
    attrs.str("omega.effect.capability_id", intent.capability_id.clone())?;
    attrs.str("omega.effect.capability_digest", intent.capability_digest.clone())?;
    attrs.str("omega.effect.arg_labels_ref", content_ref(&Value::Array(intent.arg_labels.clone()))?)?;
    attrs.str("omega.principal_ref", content_ref(&Value::String(intent.principal.clone()))?)?;
    if let Some(decision) = &intent.decision_id {
        attrs.str("omega.decision.id", decision.clone())?;
        attrs.bool("omega.decision.display_only", true)?;
    }
    let name = format!("omega.effect {}", intent.effect_type);
    match outcome {
        Some((row, outcome)) => {
            attrs.str("omega.effect.status", outcome.status.clone())?;
            attrs.str("omega.effect.output_digest", outcome.output_digest.clone())?;
            attrs.str("omega.outcome.record_sha256", row.record.record_sha256.clone())?;
            attrs.int("omega.outcome.sequence", row.record.sequence)?;
            let (start, end) = interval(intent.wall_start, outcome.wall_end, &intent.effect_id)?;
            Ok(SpanParts {
                name,
                start,
                end,
                attrs,
                status: SpanStatus::Unset,
                message: String::new(),
            })
        }
        None => {
            attrs.str("error.type", ORPHAN_INTENT)?;
            let start = nanos(intent.wall_start)?;
            Ok(SpanParts {
                name,
                end: start.clone(),
                start,
                attrs,
                status: SpanStatus::Error,
                message: "intent with no outcome; never a success".into(),
            })
        }
    }
}

fn note_times(first_start: &mut Option<UnixSeconds>, last_end: &mut UnixSeconds, times: Option<(UnixSeconds, UnixSeconds)>) {
    if let Some((start, end)) = times {
        *first_start = Some(first_start.map_or(start, |s| s.min(start)));
        *last_end = (*last_end).max(end);
    }
}

/// Project a recovered log. `verdict`, when given, is the VRD-01 encoding of
/// the run's checks and supplies the root span's `omega.verdict` and status,
/// and one log record per local and global verdict row; without it the root
/// carries no verdict.
pub fn project(log: &RecordLog, completeness: &Completeness, verdict: Option<&LggrExport>) -> Result<OtlpBytes, ExportRefusal> {
    let export = projection(log, completeness, verdict)?;
    Ok(OtlpBytes {
        traces: encode(&export.traces)?,
        logs: encode(&export.logs)?,
    })
}

fn encode<T: Serialize>(value: &T) -> Result<Vec<u8>, ExportRefusal> {
    serde_json::to_vec(value).map_err(|e| refuse("EXPORT_ENCODING", e.to_string()))
}

/// [`project`] before encoding.
pub fn projection(log: &RecordLog, completeness: &Completeness, verdict: Option<&LggrExport>) -> Result<OtlpExport, ExportRefusal> {
    match completeness {
        Completeness::Complete => {}
        Completeness::RecoverablePartial { .. } => {
            return Err(refuse("EXPORT_RUN_NOT_RECOVERED", "an unacknowledged tail; reopen the run through the host first"))
        }
        Completeness::Unverifiable => return Err(refuse("EXPORT_RUN_UNVERIFIABLE", "no head pin; freshness unknown")),
    }
    let pin = semconv_pin()?;
    let run_id = log.run_id();
    let trace = trace_id(run_id)?;
    let root_id = span_id(&trace, "root")?;

    let payloads = log.payloads().map_err(|r| refuse("EXPORT_LOG", r.to_string()))?;
    let mut payloads = payloads.into_iter();
    let mut rows: Vec<Row<'_>> = Vec::new();
    for (segment, records) in log.segments().iter().enumerate() {
        for record in records {
            let payload = payloads.next().ok_or_else(|| refuse("EXPORT_LOG", "payload count"))?;
            rows.push(Row {
                segment: segment as u64,
                record,
                payload,
            });
        }
    }
    let last = rows.last().ok_or_else(|| refuse("EXPORT_EMPTY_RUN", run_id.to_owned()))?;
    let (last_segment, last_len, last_head) = (last.segment, last.record.sequence + 1, last.record.record_sha256.clone());

    let mut intents: BTreeMap<String, usize> = BTreeMap::new();
    let mut outcomes: BTreeMap<String, (usize, EffectOutcome)> = BTreeMap::new();
    for (i, row) in rows.iter().enumerate() {
        match row.kind() {
            Some("intent") => {
                let intent: EffectIntent = typed(row, "intent")?;
                if intents.insert(intent.effect_id.clone(), i).is_some() {
                    return Err(refuse("EXPORT_DUPLICATE_INTENT", intent.effect_id));
                }
            }
            Some("outcome") => {
                let outcome: EffectOutcome = typed(row, "outcome")?;
                let id = outcome.effect_id.clone();
                if outcomes.insert(id.clone(), (i, outcome)).is_some() {
                    return Err(refuse("EXPORT_DUPLICATE_OUTCOME", id));
                }
            }
            _ => {}
        }
    }

    let mut spans: Vec<OtlpSpan> = Vec::new();
    let mut log_records: Vec<OtlpLogRecord> = Vec::new();
    let mut untimed_rows: u64 = 0;
    let mut first_start: Option<UnixSeconds> = None;
    let mut last_end = UnixSeconds(0);
    for (i, row) in rows.iter().enumerate() {
        let mut attrs = Attrs::default();
        common(&mut attrs, row)?;
        let projected = match row.kind() {
            Some("intent") => {
                let intent: EffectIntent = typed(row, "intent")?;
                let paired = outcomes
                    .get(&intent.effect_id)
                    .filter(|(at, _)| *at > i)
                    .map(|(at, outcome)| (&rows[*at], outcome));
                if paired.is_none() && outcomes.contains_key(&intent.effect_id) {
                    return Err(refuse("EXPORT_OUTCOME_BEFORE_INTENT", intent.effect_id));
                }
                let start = intent.wall_start;
                let end = paired.map_or(start, |(_, o)| o.wall_end);
                let parts = effect_span(&intent, paired, attrs)?;
                first_start = Some(first_start.map_or(start, |s| s.min(start)));
                last_end = last_end.max(end);
                Projected::Span(parts)
            }
            Some("outcome") => {
                let outcome: EffectOutcome = typed(row, "outcome")?;
                if intents.contains_key(&outcome.effect_id) {
                    continue;
                }
                attrs.str("omega.effect.id", outcome.effect_id.clone())?;
                attrs.str("omega.effect.status", outcome.status.clone())?;
                attrs.str("error.type", UNPAIRED_OUTCOME)?;
                // The outcome's own wall_end is its only time: a zero-length
                // span at that instant.
                let at = nanos(outcome.wall_end)?;
                first_start = Some(first_start.map_or(outcome.wall_end, |s| s.min(outcome.wall_end)));
                last_end = last_end.max(outcome.wall_end);
                Projected::Span(SpanParts {
                    name: format!("omega.outcome {}", outcome.effect_id),
                    start: at.clone(),
                    end: at,
                    attrs,
                        status: SpanStatus::Error,
                    message: "outcome with no intent".into(),
                })
            }
            Some("segment_start") => {
                let p = &row.payload;
                let head = text(p, "previous_head", row)?;
                if !is_hex(head, 64) {
                    return Err(refuse("EXPORT_ROW_SHAPE", format!("row {}: previous_head", row.record.sequence)));
                }
                for key in ["previous_segment", "previous_len"] {
                    let n = p
                        .get(key)
                        .and_then(Value::as_u64)
                        .ok_or_else(|| refuse("EXPORT_ROW_SHAPE", format!("row {}: {key}", row.record.sequence)))?;
                    attrs.int(&format!("omega.segment.{key}"), n)?;
                }
                // The previous head is named as a record, by the
                // `omega.record.sha256` that its span or log record carries.
                attrs.str("omega.segment.previous_head_record_sha256", head)?;
                untimed("omega.segment_start".into(), attrs)
            }
            Some("request") => {
                // `RecordLog::serve_once` rows: {kind, request_key, outcome};
                // the context host's outcome holds path, input_sha256,
                // status, response and record.
                let p = &row.payload;
                attrs.str("omega.request.key_ref", content_ref(&Value::String(text(p, "request_key", row)?.to_owned()))?)?;
                let outcome = p
                    .get("outcome")
                    .ok_or_else(|| refuse("EXPORT_ROW_SHAPE", format!("row {}: outcome", row.record.sequence)))?;
                attrs.str("omega.request.outcome_ref", content_ref(outcome)?)?;
                let path = outcome.get("path").and_then(Value::as_str).unwrap_or("UNNAMED");
                attrs.str("omega.request.path", path)?;
                if let Some(input) = outcome.get("input_sha256").and_then(Value::as_str) {
                    attrs.str("omega.request.input_sha256", input)?;
                }
                if let Some(status) = outcome.get("status").and_then(Value::as_u64) {
                    attrs.int("omega.request.status", status)?;
                }
                let mut times = None;
                if let Some(record) = outcome.get("record") {
                    for (member, key) in [
                        ("run_id", "omega.record.run_id"),
                        ("record_custody", "omega.record.custody"),
                        ("record_semantic", "omega.record.semantic"),
                    ] {
                        attrs.str(key, text(record, member, row)?)?;
                    }
                    times = row_times(record, row)?;
                }
                note_times(&mut first_start, &mut last_end, times);
                maybe_timed(format!("omega.request {path}"), attrs, times, "request")?
            }
            Some("record") => {
                let p = &row.payload;
                for (member, key) in [
                    ("run_id", "omega.record.run_id"),
                    ("record_custody", "omega.record.custody"),
                    ("record_semantic", "omega.record.semantic"),
                ] {
                    attrs.str(key, text(p, member, row)?)?;
                }
                let times = row_times(p, row)?;
                note_times(&mut first_start, &mut last_end, times);
                maybe_timed("omega.record".into(), attrs, times, "record")?
            }
            Some("selection") => {
                let p = &row.payload;
                let id = text(p, "selection_id", row)?.to_owned();
                attrs.str("omega.span.kind", "plan")?;
                if let Value::Object(map) = p {
                    for (key, value) in map {
                        if key == "kind" || key == "prompt_contract" {
                            continue;
                        }
                        selection_attrs(&mut attrs, &format!("omega.selection.{key}"), value)?;
                    }
                }
                untimed(format!("plan {id}"), attrs)
            }
            _ => {
                attrs.str("omega.row.payload_ref", content_ref(&row.payload)?)?;
                untimed("omega.row".into(), attrs)
            }
        };
        let parts = match projected {
            Projected::Span(parts) => parts,
            Projected::Untimed { name, mut attrs } => {
                attrs.str("omega.row.name", name)?;
                untimed_rows += 1;
                log_records.push(OtlpLogRecord {
                    trace_id: trace.clone(),
                    span_id: root_id.clone(),
                    event_name: EVENT_UNTIMED_ROW.into(),
                    attributes: attrs.finish(),
                });
                continue;
            }
        };
        let id = span_id(&trace, &row.record.record_sha256)?;
        spans.push(OtlpSpan {
            trace_id: trace.clone(),
            span_id: id,
            parent_span_id: root_id.clone(),
            name: parts.name,
            kind: SPAN_KIND_INTERNAL,
            start_time_unix_nano: parts.start,
            end_time_unix_nano: parts.end,
            attributes: parts.attrs.finish(),
            events: Vec::new(),
            links: Vec::new(),
            status: OtlpStatus {
                code: status_code(parts.status),
                message: parts.message,
            },
        });
    }

    // The root spans the run's recorded times. A run with none has no time
    // OTLP can carry, and is refused rather than dated 1970.
    let first_start = first_start.ok_or_else(|| {
        refuse(
            "EXPORT_NO_TIMED_ROWS",
            format!("{run_id}: no row records a wall time; an OTLP span needs one"),
        )
    })?;
    let (root_start, root_end) = (nanos(first_start)?, nanos(last_end)?);
    let mut attrs = Attrs::default();
    attrs.str("omega.authorization.ceiling", AUTHORIZATION_CEILING)?;
    attrs.str("omega.run.id", run_id)?;
    attrs.str("omega.log.completeness", completeness.as_str())?;
    attrs.int("omega.log.segment", last_segment)?;
    attrs.int("omega.log.len", last_len)?;
    attrs.str("omega.log.head", last_head)?;
    attrs.int("omega.log.records", rows.len() as u64)?;
    attrs.int("omega.log.untimed_rows", untimed_rows)?;
    // A verdict records no time of its own, so its rows are log records on
    // the root span, not span events dated at the last effect.
    let mut status = SpanStatus::Unset;
    if let Some(v) = verdict {
        attrs.str("omega.verdict", v.root_label.clone())?;
        status = v.root_span_status;
        let named = |prefix: &str, e: &EncodedVerdict| -> Result<OtlpLogRecord, ExportRefusal> {
            Ok(OtlpLogRecord {
                trace_id: trace.clone(),
                span_id: root_id.clone(),
                event_name: format!("{prefix}.{}", e.name),
                attributes: verdict_attrs(e)?,
            })
        };
        for local in &v.local_events {
            log_records.push(named("omega.local", local)?);
        }
        log_records.push(named("omega.global", &v.global_event)?);
    }
    let root = OtlpSpan {
        trace_id: trace.clone(),
        span_id: root_id,
        parent_span_id: String::new(),
        name: format!("omega.run {run_id}"),
        kind: SPAN_KIND_INTERNAL,
        start_time_unix_nano: root_start,
        end_time_unix_nano: root_end,
        attributes: attrs.finish(),
        events: Vec::new(),
        links: Vec::new(),
        status: OtlpStatus {
            code: status_code(status),
            message: String::new(),
        },
    };
    let mut all = vec![root];
    all.extend(spans);

    let mut resource = Attrs::default();
    resource.str("service.name", SERVICE_NAME)?;
    resource.str("omega.export.schema", EXPORT_SCHEMA)?;
    resource.str("omega.export.semconv_repository", pin.repository)?;
    resource.str("omega.export.semconv_commit", pin.commit)?;
    resource.str("omega.export.content_capture", CONTENT_CAPTURE)?;
    resource.str("omega.export.claim_limits", CLAIM_LIMITS)?;
    let resource = Resource {
        attributes: resource.finish(),
    };
    let scope = Scope {
        name: SCOPE_NAME.into(),
        version: env!("CARGO_PKG_VERSION").into(),
    };
    Ok(OtlpExport {
        traces: ExportTraceServiceRequest {
            resource_spans: vec![ResourceSpans {
                resource: resource.clone(),
                scope_spans: vec![ScopeSpans {
                    scope: scope.clone(),
                    spans: all,
                }],
            }],
        },
        logs: ExportLogsServiceRequest {
            resource_logs: vec![ResourceLogs {
                resource,
                scope_logs: vec![ScopeLogs {
                    scope,
                    log_records,
                }],
            }],
        },
    })
}

/// Recover a run from disk and project it. Recovery never writes the pin;
/// a run that needs reopening is refused, not repaired.
pub fn export_run(dir: &std::path::Path, pin_dir: &std::path::Path, run_id: &str, verdict: Option<&LggrExport>) -> Result<OtlpBytes, ExportRefusal> {
    let (log, completeness) = RecordLog::recover(dir, pin_dir, run_id, crate::record_log::LogConfig::default())
        .map_err(|r| refuse(r.code, r.detail))?;
    project(&log, &completeness, verdict)
}
