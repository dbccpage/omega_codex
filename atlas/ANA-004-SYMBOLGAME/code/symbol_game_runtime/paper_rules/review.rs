//! Adversarial paper-review adjudication over declared attestations. AuthorityEffect: None.
//!
//! Ported from `paper_review_rules.adjudicate`. The bundle arrives as the
//! validated `ReviewBundle.payload()` JSON; validation stays with the model.
//! This is not a filesystem check and runs no command or proof checker.
//! Response/recheck array order declares chronology; newest records control.

use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};

fn s<'a>(v: &'a Value, key: &str) -> &'a str {
    v.get(key).and_then(Value::as_str).unwrap_or("")
}

fn list<'a>(v: &'a Value, key: &str) -> &'a [Value] {
    v.get(key)
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[])
}

fn strs<'a>(v: &'a Value, key: &str) -> Vec<&'a str> {
    list(v, key).iter().filter_map(Value::as_str).collect()
}

/// Python `json.dumps(sort_keys=True, separators=(",", ":"), ensure_ascii=False)`.
fn sorted_json(value: &Value) -> String {
    match value {
        Value::Object(map) => {
            let sorted: BTreeMap<&String, &Value> = map.iter().collect();
            let parts: Vec<String> = sorted
                .into_iter()
                .map(|(k, v)| format!("{}:{}", Value::String(k.clone()), sorted_json(v)))
                .collect();
            format!("{{{}}}", parts.join(","))
        }
        Value::Array(items) => format!(
            "[{}]",
            items.iter().map(sorted_json).collect::<Vec<_>>().join(",")
        ),
        other => other.to_string(),
    }
}

fn digest(value: &Value) -> String {
    use sha2::{Digest, Sha256};
    hex::encode(Sha256::digest(sorted_json(value).as_bytes()))
}

/// `ReviewBundle.snapshot_sha256`: the digest of the source-bearing fields.
pub fn snapshot_sha256(bundle: &Value) -> String {
    let mut scope = Map::new();
    for key in [
        "schema_version",
        "root_paper_ids",
        "papers",
        "sources",
        "claims",
    ] {
        if let Some(v) = bundle.get(key) {
            scope.insert(key.to_owned(), v.clone());
        }
    }
    digest(&Value::Object(scope))
}

struct Ctx<'a> {
    bundle: &'a Value,
    evidence: BTreeMap<&'a str, &'a Value>,
    snapshot: String,
    authors: BTreeSet<&'a str>,
}

impl<'a> Ctx<'a> {
    fn usable(&self, ids: &[&str]) -> bool {
        !ids.is_empty()
            && ids.iter().all(|id| {
                self.evidence.get(id).is_some_and(|e| {
                    s(e, "status") == "pass"
                        && s(e, "snapshot_sha256") == self.snapshot
                        && s(e, "grade") != "attestation"
                })
            })
    }

    fn supported(&self, claim: &Value, ids: &[&str]) -> bool {
        let claim_id = s(claim, "claim_id");
        ids.iter().any(|id| {
            self.evidence.get(id).is_some_and(|e| {
                s(e, "grade") == s(claim, "evidence_grade")
                    && strs(e, "claim_ids").contains(&claim_id)
            })
        })
    }
}

fn coverage(ctx: &Ctx) -> Vec<Value> {
    let b = ctx.bundle;
    list(b, "papers")
        .iter()
        .map(|paper| {
            let paper_id = s(paper, "paper_id");
            let claims: Vec<&Value> = list(b, "claims").iter().filter(|c| s(c, "paper_id") == paper_id).collect();
            let expected: BTreeSet<&str> = claims.iter().map(|c| s(c, "claim_id")).collect();
            let accepted: Vec<&Value> = list(b, "coverage")
                .iter()
                .filter(|item| s(item, "paper_id") == paper_id)
                .filter(|item| {
                    let ids = strs(item, "evidence_ids");
                    s(item, "snapshot_sha256") == ctx.snapshot
                        && !ctx.authors.contains(s(item, "reviewer_id"))
                        && s(item, "scope") == s(paper, "review_scope")
                        && strs(item, "claim_ids").into_iter().collect::<BTreeSet<_>>() == expected
                        && ctx.usable(&ids)
                        && claims.iter().all(|c| ctx.supported(c, &ids))
                })
                .collect();
            let reviewers: BTreeSet<&str> = accepted.iter().map(|i| s(i, "reviewer_id")).collect();
            json!({
                "paper_id": paper_id,
                "review_scope": paper.get("review_scope").cloned().unwrap_or(Value::Null),
                "unreviewed_scope": paper.get("unreviewed_scope").cloned().unwrap_or(json!([])),
                "declared_claim_ids": expected,
                "status": if accepted.is_empty() { "MISSING_CURRENT_INDEPENDENT_COVERAGE" } else { "COVERED_ATTESTATION" },
                "reviewer_ids": reviewers,
            })
        })
        .collect()
}

fn resolution(ctx: &Ctx, challenge: &Value, response: &Value, recheck: &Value) -> String {
    if s(response, "snapshot_sha256") != ctx.snapshot
        || s(recheck, "snapshot_sha256") != ctx.snapshot
    {
        return "STALE_RESPONSE_OR_RECHECK".to_owned();
    }
    let reviewer = s(recheck, "reviewer_id");
    if ctx.authors.contains(reviewer) || reviewer == s(response, "responder_id") {
        return "NONINDEPENDENT_RECHECK".to_owned();
    }
    let verdict = s(recheck, "verdict");
    if verdict != "resolved" {
        return verdict.to_uppercase();
    }
    if !(ctx.usable(&strs(response, "evidence_ids")) && ctx.usable(&strs(recheck, "evidence_ids")))
    {
        return "UNVERIFIED_RESPONSE_OR_RECHECK_EVIDENCE".to_owned();
    }
    let claim = list(ctx.bundle, "claims")
        .iter()
        .find(|c| s(c, "claim_id") == s(challenge, "claim_id"));
    match claim {
        Some(claim) if ctx.supported(claim, &strs(recheck, "evidence_ids")) => {
            "RESOLVED_ATTESTATION".to_owned()
        }
        _ => "RECHECK_EVIDENCE_GRADE_MISMATCH".to_owned(),
    }
}

fn challenge_result(ctx: &Ctx, challenge: &Value) -> Value {
    let b = ctx.bundle;
    let challenge_id = s(challenge, "challenge_id");
    let mut result = json!({
        "challenge_id": challenge_id,
        "claim_id": s(challenge, "claim_id"),
        "blocking": challenge.get("blocking").cloned().unwrap_or(Value::Bool(false)),
        "status": "OPEN",
        "response_id": null,
        "recheck_id": null,
    });
    if s(challenge, "snapshot_sha256") != ctx.snapshot {
        result["status"] = json!("STALE_CHALLENGE");
        return result;
    }
    let Some(response) = list(b, "responses")
        .iter()
        .filter(|r| s(r, "challenge_id") == challenge_id)
        .last()
    else {
        return result;
    };
    let response_id = s(response, "response_id");
    result["response_id"] = json!(response_id);
    let Some(recheck) = list(b, "rechecks")
        .iter()
        .filter(|r| s(r, "response_id") == response_id)
        .last()
    else {
        result["status"] = json!("AWAITING_INDEPENDENT_RECHECK");
        return result;
    };
    result["recheck_id"] = json!(s(recheck, "recheck_id"));
    result["status"] = json!(resolution(ctx, challenge, response, recheck));
    result
}

/// `paper_review_adjudicate`: `{bundle, custody_errors}` -> the review receipt.
pub fn adjudicate(payload: &Value) -> Result<Value, String> {
    let Some(bundle) = payload.get("bundle").filter(|b| b.is_object()) else {
        return Err("PAPER_REVIEW_REQUEST_INVALID: bundle must be an object".to_owned());
    };
    let Some(raw_errors) = payload.get("custody_errors").and_then(Value::as_array) else {
        return Err("PAPER_REVIEW_REQUEST_INVALID: custody_errors must be an array".to_owned());
    };
    let mut custody = Vec::new();
    for item in raw_errors {
        match item.as_str() {
            Some(text)
                if text.starts_with("UNREADABLE_ARTIFACT:")
                    || text.starts_with("STALE_ARTIFACT:") =>
            {
                custody.push(text.to_owned())
            }
            _ => {
                return Err(
                    "PAPER_REVIEW_INVALID_CUSTODY_ERROR: invalid recorded custody error".to_owned(),
                )
            }
        }
    }
    let ctx = Ctx {
        bundle,
        evidence: list(bundle, "evidence")
            .iter()
            .map(|e| (s(e, "evidence_id"), e))
            .collect(),
        snapshot: snapshot_sha256(bundle),
        authors: list(bundle, "papers")
            .iter()
            .flat_map(|p| strs(p, "author_ids"))
            .collect(),
    };
    let components = coverage(&ctx);
    let challenges: Vec<Value> = list(bundle, "challenges")
        .iter()
        .map(|c| challenge_result(&ctx, c))
        .collect();
    let mut blockers: BTreeSet<String> = custody.iter().cloned().collect();
    for item in &components {
        let paper_id = s(item, "paper_id");
        if s(item, "status") != "COVERED_ATTESTATION" {
            blockers.insert(format!("COVERAGE:{paper_id}"));
        }
        for scope in list(item, "unreviewed_scope") {
            blockers.insert(format!(
                "UNREVIEWED_SCOPE:{paper_id}:{}",
                super::text::py_str(scope)
            ));
        }
    }
    for item in &challenges {
        let blocking = item.get("blocking").is_some_and(super::text::truthy);
        if blocking && s(item, "status") != "RESOLVED_ATTESTATION" {
            blockers.insert(format!(
                "CHALLENGE:{}:{}",
                s(item, "challenge_id"),
                s(item, "status")
            ));
        }
    }
    let unresolved: Vec<&str> = challenges
        .iter()
        .filter(|c| s(c, "status") != "RESOLVED_ATTESTATION")
        .map(|c| s(c, "challenge_id"))
        .collect();
    let custody_sorted: BTreeSet<String> = custody.into_iter().collect();
    Ok(json!({
        "schema_version": "omega.paper_adversarial_review.receipt.v1",
        "snapshot_sha256": ctx.snapshot,
        "bundle_sha256": digest(bundle),
        "status": if blockers.is_empty() { "READY_FOR_HUMAN_REVIEW" } else { "BLOCKED" },
        "publication_authorized": false,
        "authority_effect": "None",
        "blockers": blockers,
        "custody_errors": custody_sorted,
        "components": components,
        "challenges": challenges,
        "unresolved_challenge_ids": unresolved,
        "limits": [
            "Review events are attestations; identity strings are not authentication.",
            "Hashes establish byte custody, not semantic correctness or authentic execution.",
            "Only explicitly declared claims and component scopes are covered.",
            "No command or proof checker is executed by this replay.",
            "Ready for human review is not publication approval or proof of a paper.",
        ],
    }))
}
