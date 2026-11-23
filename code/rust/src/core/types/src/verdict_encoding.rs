//! One verdict-encoding rule for every exporter (ticket VRD-01, plan
//! `https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf636686ef58484dcc72fbd69d1/omega_engine_ppo/plans/identity_links_and_evidence_status.md`; C13, C14, C16, C17,
//! B04-06, B09-19, B02-38).
//!
//! Every exporter (OTLP, in-toto, web) encodes a verdict through this module
//! and nowhere else:
//!
//! - a status maps to a categorical label from [`LABELS`], never a number,
//!   and an OTel span is never given status `Ok` ([`SpanStatus`] has no such
//!   variant) (C13);
//! - an outward PASS-only summary is refused when any input is not PASS
//!   (C14). SLSA VSA and in-toto test-result predicates are not verdict
//!   carriers;
//! - an LGGR run exports one `omega.local.*` event per local check, one
//!   `omega.global.*` event and one trace-level `omega.verdict` (C16). Local
//!   greens with a refuting global check export
//!   [`REFUTED_PANEL_ILLUSION`], never PASS;
//! - no verdict is synthesized: PASS needs a checker event carrying
//!   `omega.checker.id` and `omega.evidence.hash`, and scripted or simulated
//!   rows are not exported (C17; DX5 default).
//!
//! An encoding rule. It does not make any verdict true; it only refuses to
//! round one up. AuthorityEffect: None.

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

/// DX6: the one refuted-verdict label for local greens over a refuting
/// global check (B09-19 "panel illusion"). Used by every encoding.
pub const REFUTED_PANEL_ILLUSION: &str = "REFUTED_PANEL_ILLUSION";
/// A checker refuted the claim.
pub const REFUTED: &str = "REFUTED";
/// The in-toto predicate type that carries an Omega verdict.
pub const VERDICT_PREDICATE: &str = "omega-verdict/v1";
/// Predicate types that must never carry a verdict (C14).
pub const NOT_VERDICT_CARRIERS: [&str; 2] = [
    "https://slsa.dev/verification_summary/v1",
    "https://in-toto.io/attestation/test-result/v0.1",
];

/// The B04-06 evidence status, one Rust enum (twin of the Python
/// `EvidenceStatus`), plus the two refutations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Verdict {
    Pass,
    Skip,
    Bypass,
    Missing,
    Unknown,
    NotAttempted,
    StaleAfterRebase,
    NotRerunAfterReconciliation,
    Refuted,
    RefutedPanelIllusion,
}

/// The immutable label table. A label is the only exported form of a
/// verdict.
pub const LABELS: [(Verdict, &str); 10] = [
    (Verdict::Pass, "PASS"),
    (Verdict::Skip, "SKIP"),
    (Verdict::Bypass, "BYPASS"),
    (Verdict::Missing, "MISSING"),
    (Verdict::Unknown, "UNKNOWN"),
    (Verdict::NotAttempted, "NOT_ATTEMPTED"),
    (Verdict::StaleAfterRebase, "STALE_AFTER_REBASE"),
    (Verdict::NotRerunAfterReconciliation, "NOT_RERUN_AFTER_RECONCILIATION"),
    (Verdict::Refuted, REFUTED),
    (Verdict::RefutedPanelIllusion, REFUTED_PANEL_ILLUSION),
];

impl Verdict {
    pub fn label(self) -> &'static str {
        LABELS
            .iter()
            .find(|(v, _)| *v == self)
            .map(|(_, l)| *l)
            .expect("every verdict has a label")
    }

    pub const fn is_refutation(self) -> bool {
        matches!(self, Self::Refuted | Self::RefutedPanelIllusion)
    }
}

/// OTel span status as Omega sets it. There is no `Ok`: a span is left
/// unset, or marked an error for a refutation (C13).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum SpanStatus {
    Unset,
    Error,
}

/// Where a row came from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum RowOrigin {
    /// A checker ran and emitted an event.
    Checker,
    /// A scripted row: never exported.
    Scripted,
    /// A simulated row: never exported (DX5 default).
    Simulated,
}

/// One row to export.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerdictRow {
    pub name: String,
    pub verdict: Verdict,
    pub origin: RowOrigin,
    pub checker_id: Option<String>,
    pub evidence_hash: Option<String>,
}

/// A typed refusal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerdictRefusal {
    pub code: &'static str,
    pub detail: String,
}

fn refuse(code: &'static str, detail: impl Into<String>) -> VerdictRefusal {
    VerdictRefusal {
        code,
        detail: detail.into(),
    }
}

impl std::fmt::Display for VerdictRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for VerdictRefusal {}

fn is_evidence_hash(text: &str) -> bool {
    text.split_once(':').is_some_and(|(name, hex)| {
        !name.is_empty() && hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    })
}

/// One encoded row: the label, the span status and the attributes every
/// exporter writes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EncodedVerdict {
    pub name: String,
    pub label: String,
    pub span_status: SpanStatus,
    pub checker_id: Option<String>,
    pub evidence_hash: Option<String>,
}

impl EncodedVerdict {
    /// OTel attributes: strings only.
    pub fn otel_attributes(&self) -> Value {
        let mut map = serde_json::Map::new();
        map.insert("omega.verdict".into(), Value::String(self.label.clone()));
        if let Some(id) = &self.checker_id {
            map.insert("omega.checker.id".into(), Value::String(id.clone()));
        }
        if let Some(hash) = &self.evidence_hash {
            map.insert("omega.evidence.hash".into(), Value::String(hash.clone()));
        }
        Value::Object(map)
    }
}

/// Encode one row. Refuses scripted and simulated rows, and a PASS or a
/// refutation with no checker event (C17). Other statuses (SKIP, MISSING and
/// the rest) are exported as what they are, with or without a checker.
pub fn encode_row(row: &VerdictRow) -> Result<EncodedVerdict, VerdictRefusal> {
    match row.origin {
        RowOrigin::Scripted => return Err(refuse("VERDICT_SCRIPTED_NOT_EXPORTED", row.name.clone())),
        RowOrigin::Simulated => return Err(refuse("VERDICT_SIMULATED_NOT_EXPORTED", row.name.clone())),
        RowOrigin::Checker => {}
    }
    if row.name.is_empty() {
        return Err(refuse("VERDICT_FIELD", "a row is named"));
    }
    let has_checker_event = row.checker_id.as_deref().is_some_and(|id| !id.is_empty())
        && row.evidence_hash.as_deref().is_some_and(is_evidence_hash);
    if (row.verdict == Verdict::Pass || row.verdict.is_refutation()) && !has_checker_event {
        return Err(refuse(
            "VERDICT_WITHOUT_CHECKER_EVENT",
            format!("{}: {} needs omega.checker.id and omega.evidence.hash", row.name, row.verdict.label()),
        ));
    }
    if let Some(hash) = row.evidence_hash.as_deref() {
        if !is_evidence_hash(hash) {
            return Err(refuse("VERDICT_EVIDENCE_HASH", format!("{}: {hash}", row.name)));
        }
    }
    Ok(EncodedVerdict {
        name: row.name.clone(),
        label: row.verdict.label().to_owned(),
        span_status: if row.verdict.is_refutation() {
            SpanStatus::Error
        } else {
            SpanStatus::Unset
        },
        checker_id: row.checker_id.clone(),
        evidence_hash: row.evidence_hash.clone(),
    })
}

/// An outward PASS-only summary: refused unless every input is PASS (C14).
pub fn pass_only_summary(inputs: &[Verdict]) -> Result<&'static str, VerdictRefusal> {
    if inputs.is_empty() {
        return Err(refuse("SUMMARY_NO_INPUTS", "a summary needs at least one input"));
    }
    if let Some(v) = inputs.iter().find(|v| **v != Verdict::Pass) {
        return Err(refuse("SUMMARY_NOT_ALL_PASS", v.label()));
    }
    Ok(Verdict::Pass.label())
}

/// Refuse a predicate type that is not a verdict carrier (C14).
pub fn check_verdict_carrier(predicate_type: &str) -> Result<(), VerdictRefusal> {
    if NOT_VERDICT_CARRIERS.contains(&predicate_type) || predicate_type != VERDICT_PREDICATE {
        return Err(refuse("NOT_A_VERDICT_CARRIER", predicate_type.to_owned()));
    }
    Ok(())
}

/// An LGGR run's export (C16).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LggrExport {
    /// `omega.local.<name>` events.
    pub local_events: Vec<EncodedVerdict>,
    /// The one `omega.global.<name>` event.
    pub global_event: EncodedVerdict,
    /// The trace-level `omega.verdict`.
    pub root_verdict: Verdict,
    pub root_label: String,
    pub root_span_status: SpanStatus,
}

/// Encode an LGGR run. The root is PASS only when the global check and every
/// local check pass. A refuting global over all-PASS locals is
/// [`REFUTED_PANEL_ILLUSION`]; a refuting global otherwise is [`REFUTED`];
/// any other non-PASS is the global's own label, or else the first
/// non-PASS local's label. Nothing rounds up.
pub fn encode_lggr(locals: &[VerdictRow], global: &VerdictRow) -> Result<LggrExport, VerdictRefusal> {
    if locals.is_empty() {
        return Err(refuse("LGGR_NO_LOCALS", "an LGGR run has at least one local check"));
    }
    if global.verdict == Verdict::RefutedPanelIllusion {
        return Err(refuse(
            "LGGR_GLOBAL_LABEL",
            "the global check reports REFUTED; the panel label is derived, not supplied",
        ));
    }
    let local_events = locals.iter().map(encode_row).collect::<Result<Vec<_>, _>>()?;
    let global_event = encode_row(global)?;
    let all_local_pass = locals.iter().all(|r| r.verdict == Verdict::Pass);
    let root_verdict = if global.verdict.is_refutation() {
        if all_local_pass {
            Verdict::RefutedPanelIllusion
        } else {
            Verdict::Refuted
        }
    } else if global.verdict != Verdict::Pass {
        global.verdict
    } else if let Some(local) = locals.iter().find(|r| r.verdict != Verdict::Pass) {
        local.verdict
    } else {
        Verdict::Pass
    };
    Ok(LggrExport {
        local_events,
        global_event,
        root_verdict,
        root_label: root_verdict.label().to_owned(),
        root_span_status: if root_verdict.is_refutation() {
            SpanStatus::Error
        } else {
            SpanStatus::Unset
        },
    })
}

impl LggrExport {
    /// The OTLP projection: event names and string attributes only.
    pub fn otlp_events(&self) -> Value {
        let local: Vec<Value> = self
            .local_events
            .iter()
            .map(|e| json!({"name": format!("omega.local.{}", e.name), "attributes": e.otel_attributes()}))
            .collect();
        json!({
            "events": local,
            "global": {"name": format!("omega.global.{}", self.global_event.name), "attributes": self.global_event.otel_attributes()},
            "trace_attributes": {"omega.verdict": self.root_label},
            "span_status": self.root_span_status,
        })
    }

    /// The in-toto predicate (type [`VERDICT_PREDICATE`]) with the same labels.
    pub fn in_toto_predicate(&self) -> Value {
        json!({
            "predicateType": VERDICT_PREDICATE,
            "predicate": {
                "omega.verdict": self.root_label,
                "local": self.local_events.iter().map(|e| e.otel_attributes()).collect::<Vec<_>>(),
                "global": self.global_event.otel_attributes(),
            }
        })
    }
}
