//! Prepare: from a seed to a run record with prompts, binding, lineage and
//! stages. No provider call. Deterministic given (request, env, analyzer).
//! AuthorityEffect: None.

use crate::apply::{apply_healthy, residual_delta, Applied};
use crate::check::CheckReport;
use crate::extract::{choose_family, probes, FamilyChoice, FamilyDecision, Probe};
use crate::ops::{ops_catalogue, resolve_ids, select_for_family, HealthyRef, WorkbenchOp};
use crate::prompts::{
    build_prompts, contract, ensure_no_host_placeholders, evaluator_prompts, quote_tag,
    wire_objective, PromptInputs, Prompts, Unresolved,
};
use crate::util::{canonical_json, secret_shapes, sha256_hex};
use crate::{
    check_schema_version, quantum, refuse, GENERIC_FAMILY, MAX_SEED_BYTES, PROCUREMENT_FAMILY,
    RUN_SCHEMA,
};
use omega_prompt_civilization::forge::organize_prompt;
use omega_prompt_civilization::prompt_family::{canonical_digest, text_digest, PromptNode, Shape};
use omega_symbol_game_runtime::pfp_task_turn::PreparedTaskTurn;
use omega_symbol_game_runtime::refusal::Refusal;
use omega_types::routing::PfpTerminal;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Mode {
    #[serde(rename = "offline")]
    Offline,
    #[serde(rename = "live")]
    Live,
}

impl Mode {
    pub fn as_str(self) -> &'static str {
        match self {
            Mode::Offline => "offline",
            Mode::Live => "live",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PrepareRequest {
    pub seed: String,
    #[serde(default)]
    pub family: FamilyChoice,
    #[serde(default)]
    pub apply_ops: Vec<String>,
    #[serde(default)]
    pub parent_run: Option<String>,
    pub mode: Mode,
}

/// Parse the wire request. Unknown fields are refused.
pub fn parse_prepare_request(v: &Value) -> Result<PrepareRequest, Refusal> {
    serde_json::from_value(v.clone()).map_err(|e| {
        refuse(
            "REQUEST_INVALID",
            format!("the prepare request is not valid: {e}"),
        )
    })
}

/// The parent run, looked up and ownership-checked by the engine.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParentRef {
    pub run_id: String,
    pub node_id: String,
    pub seed_sha256: String,
}

/// Everything the caller supplies that the crate must not invent.
#[derive(Debug, Clone)]
pub struct PrepareEnv {
    pub run_id: String,
    pub nonce: String,
    /// RFC 3339 UTC text from the engine's clock. Recorded, never interpreted.
    pub now: String,
    pub mode_granted: Mode,
    pub mode_reason: String,
    pub healthy_catalog: Vec<HealthyRef>,
    pub parent: Option<ParentRef>,
    pub engine_version: String,
    pub catalog_versions: BTreeMap<String, String>,
}

/// The engine's existing analysis, passed in because this crate cannot depend
/// on the engine. `mine` is the engine's operads output for a text.
pub trait Analyzer {
    fn mine(&self, text: &str) -> Value;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct Usage {
    pub provider_calls: u32,
    pub reserved_calls: u32,
    pub outcome_unknown_calls: u32,
}

/// The funding lane names a run may record.
pub const LANE_BYOK: &str = "byok";
pub const LANE_SPONSOR_FREE: &str = "sponsor_free";
pub const LANE_WORK_ANTHROPIC: &str = "work_anthropic";
pub const LANE_OFFLINE: &str = "offline";

/// Who paid for the provider call this run made, and who served it. Written
/// only by the engine, from what actually happened: a run that made no call
/// stays `offline` with no provider and no model. The record holds no key,
/// token or user id. Costs are integer micro-dollars.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FundingRecord {
    /// `byok`, `sponsor_free`, `work_anthropic` or `offline`.
    pub lane: String,
    /// The provider the call went to (`openrouter` or `anthropic`); `None` when no call was sent.
    pub provider: Option<String>,
    /// The model the engine asked for.
    pub requested_model: Option<String>,
    /// The model the provider reported serving the call, when it reported one.
    pub served_by: Option<String>,
    /// Work lane only: micro-dollars reserved before dispatch.
    pub reserved_microusd: Option<u64>,
    /// Work lane only: micro-dollars the ledger kept after the reply (the
    /// provider's reported usage priced from the catalog, else the full reservation).
    pub settled_microusd: Option<u64>,
}

impl Default for FundingRecord {
    fn default() -> Self {
        Self {
            lane: LANE_OFFLINE.to_owned(),
            provider: None,
            requested_model: None,
            served_by: None,
            reserved_microusd: None,
            settled_microusd: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stage {
    pub id: String,
    pub label: String,
    /// done | skipped | not_run | refused
    pub status: String,
    pub detail: String,
}

/// The PFP wire form: system and user text for `PreparedTaskTurn` plus binding.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Wire {
    pub system: String,
    pub user: String,
    pub binding: Value,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Evaluator {
    pub status: String,
    pub system: String,
    pub user: String,
    pub note: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Run {
    pub schema_version: String,
    pub authority_effect: String,
    pub run_id: String,
    pub parent_run: Option<String>,
    pub nonce: String,
    pub prepared_at: String,
    pub engine_version: String,
    pub catalog_versions: BTreeMap<String, String>,
    pub mode_requested: Mode,
    pub mode_granted: Mode,
    pub mode_reason: String,
    pub seed_text: String,
    pub seed_sha256: String,
    #[serde(default)]
    pub revision: Option<crate::revision::Revision>,
    pub edited: Option<Applied>,
    pub seed_used_sha256: String,
    pub family: FamilyDecision,
    pub probes: Vec<Probe>,
    pub unresolved: Vec<Unresolved>,
    pub selected_ops: Vec<WorkbenchOp>,
    pub applied_healthy: Vec<String>,
    pub operads: Value,
    pub operads_edited: Option<Value>,
    pub residual_delta: Option<Value>,
    pub residual_statement: String,
    pub lineage: Vec<PromptNode>,
    pub lineage_node_ids: Vec<String>,
    pub canonical_input: Value,
    pub input_digest: String,
    pub task_id: String,
    pub attempt_id: String,
    pub checker_id: String,
    pub contract: Value,
    pub forge: Value,
    pub prompts: Prompts,
    pub wire: Wire,
    pub evaluator: Evaluator,
    pub quantum: Value,
    pub stages: Vec<Stage>,
    pub checks: Option<CheckReport>,
    pub usage: Usage,
    /// Who funded the call this run made (default: offline, nothing sent).
    #[serde(default)]
    pub funding: FundingRecord,
    pub terminal: Option<PfpTerminal>,
    pub detail_code: Option<String>,
    pub cancelled: bool,
}

fn hex_ok(s: &str, min: usize, max: usize) -> bool {
    (min..=max).contains(&s.len())
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn validate_env(env: &PrepareEnv) -> Result<(), Refusal> {
    if !hex_ok(&env.nonce, 16, 64) {
        return Err(refuse(
            "NONCE_INVALID",
            "the run nonce must be 16 to 64 lowercase hexadecimal characters",
        ));
    }
    if !hex_ok(&env.run_id, 16, 64) {
        return Err(refuse(
            "RUN_ID_INVALID",
            "the run id must be 16 to 64 lowercase hexadecimal characters",
        ));
    }
    let now_ok = Regex::new(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d{1,9})?Z$")
        .map(|re| re.is_match(&env.now))
        .unwrap_or(false);
    if !now_ok {
        return Err(refuse(
            "NOW_INVALID",
            "the supplied time must be RFC 3339 UTC text ending in Z",
        ));
    }
    Ok(())
}

fn validate_seed(seed: &str) -> Result<(), Refusal> {
    if seed.trim().is_empty() {
        return Err(refuse("SEED_EMPTY", "the prompt is empty"));
    }
    if seed.len() > MAX_SEED_BYTES {
        return Err(refuse(
            "SEED_TOO_LARGE",
            format!(
                "the prompt is {} bytes; the limit is {MAX_SEED_BYTES}",
                seed.len()
            ),
        ));
    }
    let shapes = secret_shapes(seed);
    if !shapes.is_empty() {
        return Err(refuse(
            "SEED_CONTAINS_SECRET",
            format!(
                "the prompt contains text shaped like a secret ({}); nothing was prepared and nothing was stored. Remove it and try again",
                shapes.join(", ")
            ),
        ));
    }
    Ok(())
}

fn lineage_refusal(e: omega_prompt_civilization::prompt_family::Refusal) -> Refusal {
    refuse("LINEAGE_FAILED", e.message)
}

fn node(
    text: &str,
    relation: &str,
    parent: Option<String>,
) -> Result<(PromptNode, String), Refusal> {
    let n = PromptNode {
        prompt_digest: text_digest(text),
        relation: relation.to_owned(),
        shape: Some(Shape::from_text(text)),
        parent_id: parent,
        reader_digest: None,
        domain_labels: Vec::new(),
    };
    let id = n.node_id().map_err(lineage_refusal)?;
    Ok((n, id))
}

fn residual_sentence(operads: &Value) -> String {
    let n = operads["witnesses"].as_array().map_or(0, Vec::len);
    let v = crate::apply::reported_l1(operads)
        .map_or_else(|| "not reported".to_owned(), |v| v.to_string());
    format!(
        "The catalogue's word checks found {n} witnessed anti-pattern(s) in the prompt (weighted residual {v}). This counts patterns the word lists recognise. It is not a score of prompt quality, and a prompt with residual 0 can still be a poor prompt."
    )
}

fn facts_json(family: &FamilyDecision) -> Value {
    Value::Array(
        family
            .facts
            .iter()
            .map(|f| {
                json!({
                    "name": f.name,
                    "value": f.value,
                    "span": {"start_byte": f.span.start_byte, "end_byte": f.span.end_byte},
                })
            })
            .collect(),
    )
}

fn stage(id: &str, label: &str, status: &str, detail: impl Into<String>) -> Stage {
    Stage {
        id: id.to_owned(),
        label: label.to_owned(),
        status: status.to_owned(),
        detail: detail.into(),
    }
}

/// Prepare a run. No provider call, no clock, no randomness.
pub fn prepare(
    req: &PrepareRequest,
    env: &PrepareEnv,
    analyzer: &dyn Analyzer,
) -> Result<Run, Refusal> {
    validate_env(env)?;
    validate_seed(&req.seed)?;
    match (&req.parent_run, &env.parent) {
        (None, None) => {}
        (Some(id), Some(p)) if *id == p.run_id => {}
        _ => {
            return Err(refuse(
                "PARENT_MISMATCH",
                "the parent run named in the request is not the parent run the engine supplied",
            ))
        }
    }
    let catalog = ops_catalogue()?;
    let resolved = resolve_ids(&req.apply_ops, catalog, &env.healthy_catalog)?;

    let operads = analyzer.mine(&req.seed);
    if !operads.is_object() {
        return Err(refuse(
            "OPERADS_INVALID",
            "the analyzer returned no operads object",
        ));
    }
    let seed_sha256 = sha256_hex(req.seed.as_bytes());

    let (edited, operads_edited, delta) = if resolved.healthy.is_empty() {
        (None, None, None)
    } else {
        let applied = apply_healthy(&req.seed, &operads, &resolved.healthy, &env.healthy_catalog)?;
        let after = analyzer.mine(&applied.text);
        if !after.is_object() {
            return Err(refuse(
                "OPERADS_INVALID",
                "the analyzer returned no operads object for the edit",
            ));
        }
        let delta = residual_delta(&operads, &after);
        (Some(applied), Some(after), Some(delta))
    };
    let seed_used: &str = edited
        .as_ref()
        .map_or(req.seed.as_str(), |e| e.text.as_str());
    let seed_used_sha256 = sha256_hex(seed_used.as_bytes());

    let family = choose_family(
        seed_used,
        req.family,
        if edited.is_some() {
            "edited_seed"
        } else {
            "seed"
        },
    )?;
    let mut selected: Vec<&WorkbenchOp> =
        select_for_family(catalog, &family.id, &resolved.workbench)?;
    if family.id == PROCUREMENT_FAMILY && family.procurement.is_none() {
        // These operations require a host facts block or definitive unknown
        // list that does not exist on the fallback path.
        let requires_extraction = |op: &&WorkbenchOp| {
            matches!(
                op.name.as_str(),
                "extract_supplied_facts"
                    | "compute_quoted_totals"
                    | "check_deadline_and_budget"
                    | "typed_result_with_unresolved"
            )
        };
        if selected
            .iter()
            .any(|op| requires_extraction(op) && resolved.workbench.contains(&op.id))
        {
            return Err(refuse("OP_PREREQUISITE_UNAVAILABLE", "a requested operation requires complete host extraction or a host-declared unknown list; neither is available for this wording. Use the default fallback preparation or choose the proposal/no-authority operation."));
        }
        selected.retain(|op| !requires_extraction(op));
    }

    let all_probes = if family.id == crate::tiered::FAMILY {
        crate::tiered::probes(seed_used)
    } else if family.id == PROCUREMENT_FAMILY {
        probes(seed_used)
    } else {
        Vec::new()
    };
    let unresolved: Vec<Unresolved> = all_probes
        .iter()
        .filter(|p| p.status == "unresolved")
        .map(|p| Unresolved {
            id: p.id.clone(),
            topic: p.topic.clone(),
            question: p.question.clone(),
            consequence: p.consequence.clone(),
            source: "host_probe".to_owned(),
        })
        .collect();

    let op_ids: Vec<&str> = selected.iter().map(|o| o.id.as_str()).collect();
    let canonical_input = json!({
        "schema": "omega.pfp.workbench-input.v1",
        "family": family.id,
        "seed_sha256": seed_used_sha256,
        "seed": seed_used,
        "facts": facts_json(&family),
        "unresolved": unresolved.iter().map(|u| json!({"id": u.id, "question": u.question, "consequence": u.consequence})).collect::<Vec<_>>(),
        "operations": op_ids,
    });
    let input_digest = sha256_hex(canonical_json(&canonical_input, false).as_bytes());
    let digest16: String = input_digest.chars().take(16).collect();
    let task_id = format!("wb-task-{digest16}");
    let attempt_id = format!(
        "wb-{}-{}",
        env.nonce,
        seed_sha256.chars().take(16).collect::<String>()
    );
    let checker_id = format!("omega.pfp.workbench.checker.{}", family.id);

    let inputs = PromptInputs {
        family: &family.id,
        task_id: &task_id,
        input_digest: &input_digest,
        seed_used,
        procurement: family.procurement.as_ref(),
        tiered: family.tiered.as_ref(),
        unresolved: &unresolved,
        ops: &selected,
        declared_tail: "",
    };
    let prompts = build_prompts(&inputs)?;
    let contract_value = contract(&inputs);

    // Forge organization: the seed is a protected span at the start; declared
    // fields follow. Recorded, and checked so the seed bytes are intact.
    let organized = organize_prompt(&json!({
        "seed": seed_used,
        "task": "Answer the original request within the response contract.",
        "constraints": selected.iter().map(|o| o.user_clause.clone()).collect::<Vec<_>>(),
        "acceptance": [],
        "response_contract": contract_value,
    }))
    .map_err(|e| refuse("TEMPLATE_REFUSED", e))?;
    let organized_text = organized["organized_text"].as_str().unwrap_or_default();
    if !organized_text.as_bytes().starts_with(seed_used.as_bytes()) {
        return Err(refuse(
            "TEMPLATE_REFUSED",
            "forge organization did not keep the prompt bytes at the start",
        ));
    }
    let forge = json!({
        "operation_id": organized["operation_id"],
        "request_sha256": organized["request_sha256"],
        "seed_sha256": organized["seed_sha256"],
        "organized_sha256": organized["organized_sha256"],
        "protected_spans": organized["protected_spans"],
        "source_bytes": organized["source_bytes"],
        "rendered_bytes": organized["rendered_bytes"],
    });

    let context = json!({
        "family": family.id,
        "input_digest": input_digest,
        "operations": op_ids,
    });
    let turn = PreparedTaskTurn::prepare(
        &wire_objective(&prompts.system),
        &prompts.user,
        &task_id,
        &attempt_id,
        context,
        &checker_id,
    )
    .map_err(|e| refuse("TEMPLATE_REFUSED", e.message))?;
    let mut binding = turn.binding.clone();
    if let Some(obj) = binding.as_object_mut() {
        obj.insert("input_digest".to_owned(), json!(input_digest));
        obj.insert(
            "envelope_input_sha256".to_owned(),
            obj["input_sha256"].clone(),
        );
    }
    let wire = Wire {
        system: turn.system,
        user: turn.user,
        binding,
    };

    let (eval_system, eval_user) = evaluator_prompts(
        &task_id,
        &input_digest,
        &canonical_json(&canonical_input, false),
        seed_used,
        &canonical_json(&contract_value, false),
    )?;
    let evaluator = Evaluator {
        status: "not_run".to_owned(),
        system: eval_system,
        user: eval_user,
        note: "Copy-ready text for a separate evaluator seat. The workbench did not run it. Paste the candidate and the host-check report where the brackets say, and run it yourself if you want a second reading.".to_owned(),
    };

    // Lineage: the original seed, then the edit that was repaired from it.
    let (mut nodes, mut ids) = (Vec::new(), Vec::new());
    let (root_node, root_id) = match &env.parent {
        // `contains` is recorded only when this seed is the parent's seed, which
        // the engine can check. Any other seed is linked under an honest label.
        Some(p) if p.seed_sha256 == seed_sha256 => {
            node(&req.seed, "contains", Some(p.node_id.clone()))?
        }
        Some(p) => node(&req.seed, "unverified_parent", Some(p.node_id.clone()))?,
        None => node(&req.seed, "root", None)?,
    };
    nodes.push(root_node);
    ids.push(root_id.clone());
    if let Some(e) = &edited {
        let (n, id) = node(&e.text, "repaired_from", Some(root_id))?;
        nodes.push(n);
        ids.push(id);
    }

    // A candidate is a separate branch from the original, not the prepared wire
    // prompt or a checked answer. Link it without changing the existing run lineage.
    let revision = if edited.is_none() && family.id == GENERIC_FAMILY {
        if let Some(mut proposal) = crate::revision::research_procedure(&req.seed, &ids[0], "") {
            let (_, candidate_id) = node(&proposal.text, "contains", Some(ids[0].clone()))?;
            proposal.candidate_node_id = candidate_id;
            Some(proposal)
        } else {
            None
        }
    } else {
        None
    };

    let quantum_value = serde_json::to_value(quantum::read(
        &req.seed,
        edited.as_ref().map(|e| e.text.as_str()),
        &prompts.system,
        &prompts.user,
    ))
    .map_err(|e| refuse("QUANTUM_FAILED", e.to_string()))?;

    let stages = vec![
        stage(
            "input",
            "Input received",
            "done",
            format!("{} bytes", req.seed.len()),
        ),
        stage(
            "family",
            "Task family chosen",
            "done",
            family.reason.clone(),
        ),
        stage(
            "facts",
            "Facts read from the request",
            if family.comparison().is_some() {
                "done"
            } else {
                "skipped"
            },
            if family.comparison().is_some() {
                format!("{} facts with byte spans", family.facts.len())
            } else if family.id == PROCUREMENT_FAMILY {
                format!("Incomplete extraction: {} partial facts retained with byte spans. Domain checks unavailable; read figures and constraints from the original request. Topic probes are only diagnostic candidates.", family.facts.len())
            } else {
                "the generic family reads no task-specific facts".to_owned()
            },
        ),
        stage(
            "mine",
            "Anti-patterns mined",
            "done",
            residual_sentence(&operads),
        ),
        stage(
            "apply",
            "Operations applied to a copy",
            if edited.is_some() { "done" } else { "skipped" },
            if edited.is_some() {
                "an edited copy was made; the original is unchanged"
            } else {
                "no healthy operation was requested"
            },
        ),
        stage(
            "compose",
            "Prompts composed and bound",
            "done",
            format!("attempt {attempt_id}"),
        ),
        stage(
            "execute",
            "Model called",
            "not_run",
            "no model has run for this record",
        ),
        stage(
            "check",
            "Reply checked",
            "not_run",
            "no reply has been checked yet",
        ),
        stage(
            "evaluator",
            "Evaluator seat",
            "not_run",
            "copy-ready evaluator prompts are provided; the workbench did not run them",
        ),
        stage(
            "package",
            "Package",
            "not_run",
            "build the package when you want the files",
        ),
    ];

    let residual_statement = residual_sentence(&operads);
    let mut selected_ops: Vec<WorkbenchOp> = selected.iter().map(|o| (*o).clone()).collect();
    selected_ops.shrink_to_fit();

    let run = Run {
        schema_version: RUN_SCHEMA.to_owned(),
        authority_effect: "None".to_owned(),
        run_id: env.run_id.clone(),
        parent_run: req.parent_run.clone(),
        nonce: env.nonce.clone(),
        prepared_at: env.now.clone(),
        engine_version: env.engine_version.clone(),
        catalog_versions: env.catalog_versions.clone(),
        mode_requested: req.mode,
        mode_granted: env.mode_granted,
        mode_reason: env.mode_reason.clone(),
        seed_text: req.seed.clone(),
        seed_sha256,
        revision,
        applied_healthy: edited
            .as_ref()
            .map(|e| e.applied_ops.clone())
            .unwrap_or_default(),
        edited,
        seed_used_sha256,
        family,
        probes: all_probes,
        unresolved,
        selected_ops,
        operads,
        operads_edited,
        residual_delta: delta,
        residual_statement,
        lineage: nodes,
        lineage_node_ids: ids,
        canonical_input,
        input_digest,
        task_id,
        attempt_id,
        checker_id,
        contract: contract_value,
        forge,
        prompts,
        wire,
        evaluator,
        quantum: quantum_value,
        stages,
        checks: None,
        usage: Usage::default(),
        funding: FundingRecord::default(),
        terminal: None,
        detail_code: None,
        cancelled: false,
    };
    run.dispatch_guard()?;
    Ok(run)
}

impl Run {
    /// Family id, for callers that only need the name.
    pub fn family_id(&self) -> &str {
        &self.family.id
    }

    pub fn is_procurement(&self) -> bool {
        self.family.id == PROCUREMENT_FAMILY || self.family.id == crate::tiered::FAMILY
    }

    pub fn is_generic(&self) -> bool {
        self.family.id == GENERIC_FAMILY
    }

    /// Re-scan what would be sent: no `{{...}}` may remain in host text, and the
    /// PFP wire user message must carry exactly the human user prompt. Call
    /// right before a provider send.
    pub fn dispatch_guard(&self) -> Result<(), Refusal> {
        let tag = quote_tag(&self.input_digest);
        ensure_no_host_placeholders(&self.prompts.system, &tag)?;
        ensure_no_host_placeholders(&self.prompts.user, &tag)?;
        ensure_no_host_placeholders(&self.prompts.portable, &tag)?;
        let wire_user: Value = serde_json::from_str(&self.wire.user)
            .map_err(|_| refuse("TEMPLATE_REFUSED", "the wire user message is not JSON"))?;
        if wire_user["input"]["prompt"].as_str() != Some(self.prompts.user.as_str()) {
            return Err(refuse(
                "UNRESOLVED_PLACEHOLDER",
                "the wire user message differs from the prepared user prompt; nothing was sent",
            ));
        }
        ensure_no_host_placeholders(&self.wire.system, &tag)?;
        Ok(())
    }

    fn set_stage(&mut self, id: &str, status: &str, detail: impl Into<String>) {
        if let Some(s) = self.stages.iter_mut().find(|s| s.id == id) {
            s.status = status.to_owned();
            s.detail = detail.into();
        }
    }

    /// Record a check report: sets the terminal, detail code and stages.
    pub fn attach_check(&mut self, report: CheckReport) {
        // A provider call whose outcome is unknown stays the run's terminal; a
        // later check is attached beside it (`checks.terminal`) and never erases it.
        let unknown = self.detail_code.as_deref() == Some("PFP_OUTCOME_UNKNOWN");
        if !unknown {
            self.terminal = Some(report.terminal);
            self.detail_code = Some(report.detail_code.clone());
        }
        let origin = report.origin.clone();
        self.set_stage(
            "check",
            "done",
            format!("{} (reply origin: {origin})", report.summary_text),
        );
        if unknown {
            // The "execute" stage already says the call's outcome is unknown.
        } else if origin == "model" {
            self.set_stage("execute", "done", "a model reply was checked");
        } else if origin == "recorded_fixture" {
            self.set_stage(
                "execute",
                "skipped",
                "a recorded fixture reply was used; no model ran",
            );
        } else {
            self.set_stage(
                "execute",
                "skipped",
                "the reply was pasted; no model ran here",
            );
        }
        self.checks = Some(report);
    }

    pub fn set_usage(&mut self, usage: Usage) {
        self.usage = usage;
    }

    /// Engine-owned: record the funding lane and the provider and model of the
    /// call this run made.
    pub fn set_funding(&mut self, funding: FundingRecord) {
        self.funding = funding;
    }

    /// Engine-decided terminal, e.g. `InfrastructureFailure` / `PFP_OUTCOME_UNKNOWN`.
    pub fn set_terminal(&mut self, terminal: PfpTerminal, detail_code: &str) {
        self.terminal = Some(terminal);
        self.detail_code = Some(detail_code.to_owned());
        if detail_code == "PFP_OUTCOME_UNKNOWN" {
            self.set_stage(
                "execute",
                "done",
                "the provider call was sent and its outcome is unknown; it was not retried",
            );
        }
    }

    pub fn mark_cancelled(&mut self) {
        self.cancelled = true;
        self.terminal = Some(PfpTerminal::Refused);
        self.detail_code = Some("RUN_CANCELLED".to_owned());
    }

    pub fn mark_package_built(&mut self) {
        self.set_stage("package", "done", "package built");
    }

    /// The response body of `prepare`: everything the page shows, without the
    /// raw seed duplicated (the prompts and the original-prompt file carry it).
    pub fn to_wire_value(&self) -> Value {
        let facts: Vec<Value> = self
            .family
            .facts
            .iter()
            .map(|f| {
                json!({"name": f.name, "value": f.value, "text": f.text,
                       "span": {"start_byte": f.span.start_byte, "end_byte": f.span.end_byte}})
            })
            .collect();
        let edited = self.edited.as_ref().map(|e| {
            json!({
                "sha256": e.sha256, "bytes": e.bytes, "text": e.text,
                "diffs": e.diffs, "applied_ops": e.applied_ops, "rule": e.rule,
            })
        });
        json!({
            "schema_version": RUN_SCHEMA,
            "authority_effect": "None",
            "run_id": self.run_id,
            "parent_run": self.parent_run,
            "prepared_at": self.prepared_at,
            "lineage": {
                "node_id": self.lineage_node_ids.last(),
                "parent_id": self.lineage.last().and_then(|n| n.parent_id.clone()),
                "relation": self.lineage.last().map(|n| n.relation.clone()),
                "nodes": self.lineage.iter().zip(&self.lineage_node_ids).map(|(n, id)| json!({
                    "node_id": id, "parent_id": n.parent_id, "relation": n.relation, "prompt_digest": n.prompt_digest,
                })).collect::<Vec<_>>(),
            },
            "seed": {"sha256": self.seed_sha256, "bytes": self.seed_text.len()},
            "revision": self.revision,
            "edited_seed": edited,
            "family": {
                "id": self.family.id, "reason": self.family.reason, "forced": self.family.forced,
                "read_from": self.family.read_from, "facts": facts, "notes": self.family.notes,
            },
            "operads": self.operads,
            "operads_edited": self.operads_edited,
            "residual": {"statement": self.residual_statement, "delta": self.residual_delta},
            "ops": self.selected_ops,
            "applied_healthy_ops": self.applied_healthy,
            "probes": self.probes,
            "unresolved": self.unresolved,
            "prompts": self.prompts,
            "binding": {
                "task_id": self.task_id, "attempt_id": self.attempt_id,
                "input_digest": self.input_digest, "checker_id": self.checker_id,
                "envelope_input_sha256": self.wire.binding["input_sha256"],
            },
            "wire": self.wire,
            "contract": self.contract,
            "forge": self.forge,
            "evaluator": self.evaluator,
            "quantum": self.quantum,
            "trajectory": crate::trajectory::of_run(self),
            "stages": self.stages,
            "mode_requested": self.mode_requested,
            "mode_granted": self.mode_granted,
            "mode_reason": self.mode_reason,
            "checks": self.checks,
            "usage": self.usage,
            "funding": self.funding,
            "terminal": self.terminal,
            "detail_code": self.detail_code,
            "cancelled": self.cancelled,
        })
    }

    /// Full, round-trippable form for the engine's store.
    pub fn to_store_value(&self) -> Value {
        serde_json::to_value(self).unwrap_or(Value::Null)
    }

    pub fn from_store_value(v: &Value) -> Result<Run, Refusal> {
        check_schema_version(v)?;
        if v["schema_version"] != RUN_SCHEMA {
            return Err(refuse(
                "SCHEMA_VERSION_MISMATCH",
                "a stored run must carry the run schema",
            ));
        }
        serde_json::from_value(v.clone()).map_err(|e| {
            refuse(
                "SCHEMA_VERSION_MISMATCH",
                format!("the stored run does not match this version of the workbench: {e}"),
            )
        })
    }

    /// Digest of the whole stored form, for the engine to detect store drift.
    pub fn store_digest(&self) -> Result<String, Refusal> {
        canonical_digest(&self.to_store_value()).map_err(lineage_refusal)
    }
}
