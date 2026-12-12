//! The resumable bench runner: one triple (instance, arm, sample) at a time.
//!
//! AuthorityEffect: None. Every send is preceded by a reserved worst-case cost
//! and an `intent` record; every reply's bytes are kept before they are read.
//! A call whose outcome is unknown is held as ambiguous and never resent. Keys
//! open only after every triple of an instance is settled. Model answers are
//! proposals; the host checks carriers, solves, and grades.
use crate::answer::{parse_answer, BenchAnswer, Malformed, Verdict};
use crate::arms::{check_carrier, extract_prompt, plain_prompt, OperandText, CHECKER_ID, SYSTEM_TEXT};
use crate::ddc_rows::DdcEmitter;
use crate::grade::{grade, ExtractionGrade, Grade};
use crate::host_solve::{host_solve, HostOutcome};
use crate::ledger::{BenchLedger, LedgerKind};
use crate::manifest::{load_manifest, open_key, price_fraction, sha256_hex, Arm, KeyLine, Manifest, PublicInstance, TestKind};
use crate::model_port::{ModelCall, ModelPort};
use crate::BenchError;
use num_bigint::BigInt;
use num_rational::BigRational;
use omega_symbol_game_runtime::pfp_task_turn::{PreparedTaskTurn, REPAIR_GUIDANCE_PREFIX};
use omega_types::ddc_op::DdcOp;
use omega_woland::gateway::parse_reply;
use omega_woland::routing::RouteLeg;
use omega_woland::stage::exact::Rational;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Instant;

/// How a triple ended. Only `Answered` triples are graded.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "code")]
pub enum Terminal {
    Answered,
    InfrastructureFailure(String),
    BudgetExhausted,
    ModelIdMismatch,
    AmbiguousHold,
}

/// The answer a triple is graded on.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "value")]
pub enum FinalAnswer {
    Answer(BenchAnswer),
    Malformed(Malformed),
}

impl FinalAnswer {
    pub fn from_result(r: Result<BenchAnswer, Malformed>) -> Self {
        match r {
            Ok(a) => Self::Answer(a),
            Err(m) => Self::Malformed(m),
        }
    }

    pub fn as_result(&self) -> Result<BenchAnswer, Malformed> {
        match self {
            Self::Answer(a) => Ok(a.clone()),
            Self::Malformed(m) => Err(m.clone()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RunOutcome {
    pub triple: String,
    pub instance_id: String,
    pub test: String,
    pub arm: Arm,
    pub sample: u32,
    pub calls: u32,
    pub input_tokens: u64,
    pub output_tokens: u64,
    pub cost_microusd: u64,
    /// Measured, not replayed.
    pub wall_ms: u64,
    pub terminal: Terminal,
    pub final_answer: Option<FinalAnswer>,
    /// The model's last parsed answer (W arms: its carrier is graded as extraction).
    pub model_answer: Option<FinalAnswer>,
    pub host_outcome: Option<String>,
    pub ddc_letters: String,
    pub operand_ids: Vec<String>,
    /// For a composite: the part triples run fresh or reused, in part order.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub part_triples: Vec<String>,
}

/// One graded triple, handed to the learning hooks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GradedTriple {
    pub outcome: RunOutcome,
    pub grade: Grade,
    pub extraction: Option<ExtractionGrade>,
    pub grade_record_sha256: String,
}

/// Learning hooks. The default learns nothing.
pub trait RunHooks {
    fn operands(&mut self, _test: &str, _arm: Arm, _instance: &PublicInstance) -> Vec<OperandText> {
        Vec::new()
    }
    fn after_instance(
        &mut self,
        _ledger: &mut BenchLedger,
        _test: &str,
        _instance: &PublicInstance,
        _key: &KeyLine,
        _graded: &[GradedTriple],
    ) -> Result<(), BenchError> {
        Ok(())
    }
    /// Called once when `run_test` finishes a test (W-warm freezes here).
    fn test_end(&mut self, _test: &str) {}
}

pub struct NoHooks;
impl RunHooks for NoHooks {}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TestSummary {
    pub test: String,
    pub triples: u64,
    pub graded: u64,
    pub spent_microusd: u64,
}

pub fn triple_key(instance_id: &str, arm: Arm, sample: u32) -> String {
    format!("{instance_id}:{}:{sample}", arm.as_str())
}

pub fn ledger_path(dir: &Path, run_id: &str) -> PathBuf {
    dir.join(format!("ledger_{run_id}.jsonl"))
}

fn valid_run_id(run_id: &str) -> bool {
    !run_id.is_empty()
        && run_id.len() <= 64
        && run_id.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
}

fn to_u64(v: &BigInt, what: &str) -> Result<u64, BenchError> {
    u64::try_from(v).map_err(|_| BenchError::new("COUNT_OVERFLOW", format!("{what} {v}")))
}

fn body_u64(body: &Value, key: &str) -> u64 {
    body[key].as_u64().unwrap_or(0)
}

/// What one settled call yields: an answer to read, or a terminal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallResult {
    Answer(Result<BenchAnswer, Malformed>),
    Stop(Terminal),
}

impl CallResult {
    pub fn record(&self) -> Value {
        match self {
            CallResult::Answer(_) => json!("ANSWER"),
            CallResult::Stop(t) => serde_json::to_value(t).unwrap_or(Value::Null),
        }
    }
}

/// A reply read without side effects, so replay can recompute it from bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SettledReply {
    pub result: CallResult,
    pub cost_microusd: u64,
    pub cost_source: &'static str,
    pub input_tokens: u64,
    pub output_tokens: u64,
    pub finish_reason: Option<String>,
    pub model: Option<String>,
}

/// Read one reply. A non-2xx status is unbilled; truncation, an unreadable
/// body or missing usage keeps the reservation; a reply model that is not the
/// pin, or a length stop, is a terminal; otherwise the PFP envelope is checked
/// against the turn's binding and its answer parsed strictly.
pub fn settle_reply(
    leg: &RouteLeg,
    pin_model: &str,
    reserved: u64,
    reply: &omega_woland::providers::transport::HttpReply,
    binding: &Value,
) -> Result<SettledReply, BenchError> {
    let mut out = SettledReply {
        result: CallResult::Stop(Terminal::Answered),
        cost_microusd: reserved,
        cost_source: "reservation_kept",
        input_tokens: 0,
        output_tokens: 0,
        finish_reason: None,
        model: None,
    };
    out.result = if !reply.is_success() {
        // A provider error may or may not be billed; the reservation stays as
        // an upper-bound estimate rather than booking zero.
        out.cost_source = "http_error_reservation_kept";
        CallResult::Stop(Terminal::InfrastructureFailure(format!("HTTP_{}", reply.status)))
    } else if let Some(code) = &reply.truncated {
        CallResult::Stop(Terminal::InfrastructureFailure(code.clone()))
    } else {
        match parse_reply(leg, &reply.body) {
            Err(refusal) => CallResult::Stop(Terminal::InfrastructureFailure(refusal.code)),
            Ok(parsed) => {
                let raw: Value = serde_json::from_slice(&reply.body).unwrap_or(Value::Null);
                let usage_ok = raw["usage"]["prompt_tokens"].is_u64() && raw["usage"]["completion_tokens"].is_u64();
                out.input_tokens = to_u64(&parsed.input_tokens.0, "input_tokens")?;
                out.output_tokens = to_u64(&parsed.output_tokens.0, "output_tokens")?;
                if usage_ok {
                    out.cost_microusd = to_u64(&parsed.cost_microusd.0, "cost")?;
                    out.cost_source = "price_table";
                }
                out.finish_reason = parsed.finish_reason.clone();
                out.model = raw["model"].as_str().map(str::to_string);
                if out.model.as_deref() != Some(pin_model) {
                    CallResult::Stop(Terminal::ModelIdMismatch)
                } else if out.finish_reason.as_deref() == Some("length") {
                    CallResult::Stop(Terminal::BudgetExhausted)
                } else {
                    let turn = PreparedTaskTurn { system: String::new(), user: String::new(), binding: binding.clone() };
                    CallResult::Answer(match turn.check(parsed.content.as_bytes()) {
                        Ok(answer) => parse_answer(&answer),
                        Err(r) => Err(Malformed { reason: format!("{}: {}", r.code, r.message) }),
                    })
                }
            }
        }
    };
    Ok(out)
}

/// The host's step after one W answer: ask for one bounded repair, or finish.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HostStep {
    Retry(String),
    Final { answer: FinalAnswer, host_outcome: String },
}

/// Pure W host step, shared by the runner and replay. Emits the DDC rows.
pub fn host_step(
    text: &str,
    triple: &str,
    arm: Arm,
    call_index: u32,
    answer: &Result<BenchAnswer, Malformed>,
    last: bool,
    ddc: &mut DdcEmitter,
) -> HostStep {
    let text_digest = format!("sha256:{}", sha256_hex(text.as_bytes()));
    let answer_digest = format!("sha256:{}", sha256_hex(format!("{answer:?}").as_bytes()));
    let actor = format!("model:{}", arm.as_str());
    let witness = format!("{triple}:{call_index}");
    let answer = match answer {
        Err(m) => {
            ddc.emit(DdcOp::ContextExposure, &actor, &text_digest, &answer_digest, &witness, Some("MALFORMED"));
            if last {
                return HostStep::Final { answer: FinalAnswer::Malformed(m.clone()), host_outcome: "MALFORMED".into() };
            }
            return HostStep::Retry(format!(
                "your answer was not accepted ({}). Answer with one JSON object in the requested form.",
                m.reason
            ));
        }
        Ok(a) => a.clone(),
    };
    ddc.emit(DdcOp::ContextExposure, &actor, &text_digest, &answer_digest, &witness, None);
    if answer.verdict == Verdict::Refused {
        let code = answer.reason.map_or("UNSPECIFIED", |r| r.as_str());
        ddc.emit(DdcOp::Refusal, &actor, &answer_digest, "refused", &witness, Some(code));
        return HostStep::Final { answer: FinalAnswer::Answer(answer), host_outcome: "MODEL_REFUSAL".into() };
    }
    if !matches!(answer.verdict, Verdict::Gauge | Verdict::Obstructed) {
        return HostStep::Final { answer: FinalAnswer::Answer(answer), host_outcome: "NOT_Z2_FAMILY".into() };
    }
    // A Z2 verdict the host cannot check is never passed through (dry run
    // 2026-11-16: a carrier-less GAUGE on a defect would otherwise reach the
    // grader as the W arm's own bluff).
    let Some(carrier) = answer.carrier.clone() else {
        if last {
            ddc.emit(DdcOp::Refusal, "host:bench", &answer_digest, "rejected", &witness, Some("CARRIER_MISSING"));
            let mut refused = BenchAnswer::verdict_only(Verdict::Refused);
            refused.detail = Some("a Z2 verdict came twice without the carrier the host checks".into());
            return HostStep::Final { answer: FinalAnswer::Answer(refused), host_outcome: "CARRIER_MISSING".into() };
        }
        return HostStep::Retry(
            "your verdict came without the carrier. Give every name and every stated pair with its relation; the host checks the carrier and computes the witness.".into(),
        );
    };
    let graph = match check_carrier(text, &carrier) {
        Ok(graph) => graph,
        Err(issues) => {
            if last {
                ddc.emit(DdcOp::Refusal, "host:bench", &answer_digest, "rejected", &witness, Some("CARRIER_REJECTED"));
                let mut refused = BenchAnswer::verdict_only(Verdict::Refused);
                refused.carrier = Some(carrier);
                refused.detail = Some(format!("carrier rejected twice: {}", issues.join("; ")));
                return HostStep::Final { answer: FinalAnswer::Answer(refused), host_outcome: "CARRIER_REJECTED".into() };
            }
            return HostStep::Retry(format!("the host rejected your carrier: {}.", issues.join("; ")));
        }
    };
    let carrier_digest = format!("sha256:{}", sha256_hex(format!("{graph:?}").as_bytes()));
    let (answer, outcome) = match host_solve(&graph) {
        Ok(outcome @ (HostOutcome::Gauge { .. } | HostOutcome::Obstructed { .. })) => {
            let after = format!("sha256:{}", sha256_hex(format!("{outcome:?}").as_bytes()));
            ddc.emit(DdcOp::ExactRepair, "host:graph_f2", &carrier_digest, &after, &witness, None);
            (outcome.to_answer(Some(&graph)), format!("{:?}", outcome.verdict()).to_uppercase())
        }
        Ok(outcome @ HostOutcome::Refused { code }) => {
            ddc.emit(DdcOp::Refusal, "host:graph_f2", &carrier_digest, "refused", &witness, Some(code.as_str()));
            (outcome.to_answer(Some(&graph)), code.as_str().to_string())
        }
        Err(e) => {
            ddc.emit(DdcOp::Refusal, "host:bench", &carrier_digest, "refused", &witness, Some(e.code()));
            let mut refused = BenchAnswer::verdict_only(Verdict::Refused);
            refused.carrier = Some(carrier);
            refused.detail = Some(e.detail().to_string());
            (refused, e.code().to_string())
        }
    };
    HostStep::Final { answer: FinalAnswer::Answer(answer), host_outcome: outcome }
}

#[derive(Default)]
struct Acc {
    calls: u32,
    input_tokens: u64,
    output_tokens: u64,
    cost: u64,
    wall_ms: u64,
}

pub struct Runner<P: ModelPort> {
    dir: PathBuf,
    manifest: Manifest,
    ledger: BenchLedger,
    port: P,
    leg: RouteLeg,
    price_in: BigRational,
    price_out: BigRational,
    spent: u64,
    settled: BTreeMap<String, RunOutcome>,
    revealed: BTreeSet<String>,
}

impl<P: ModelPort> Runner<P> {
    /// Open a run over a frozen manifest. Unsettled intents from an earlier
    /// process become ambiguous holds; a triple left half done is settled as
    /// interrupted. Neither is ever resent.
    pub fn open(dir: &Path, run_id: &str, port: P) -> Result<Self, BenchError> {
        if !valid_run_id(run_id) {
            return Err(BenchError::new("RUN_ID_INVALID", "run id is [a-z0-9-]{1,64}"));
        }
        let (manifest, manifest_sha256) = load_manifest(dir)?;
        let ledger = BenchLedger::open(&ledger_path(dir, run_id), run_id, &manifest_sha256)?;
        let price_in = price_fraction(&manifest.spec.model.price_in)?;
        let price_out = price_fraction(&manifest.spec.model.price_out)?;
        let leg = RouteLeg {
            router: manifest.spec.model.router.clone(),
            model: manifest.spec.model.model_id.clone(),
            input_microusd_per_token: Rational(price_in.clone()),
            output_microusd_per_token: Rational(price_out.clone()),
            id_verified: manifest.spec.model.dated,
        };
        let mut runner = Self {
            dir: dir.to_path_buf(),
            manifest,
            ledger,
            port,
            leg,
            price_in,
            price_out,
            spent: 0,
            settled: BTreeMap::new(),
            revealed: BTreeSet::new(),
        };
        runner.mark_run_mode()?;
        runner.recover()?;
        Ok(runner)
    }

    /// A ledger is either all scripted (marked by one `dry_run` record) or all
    /// live. A live port refuses a dry-run ledger; a scripted port refuses a
    /// ledger that already holds live calls, and marks a fresh one.
    fn mark_run_mode(&mut self) -> Result<(), BenchError> {
        let dry = self.ledger.of_kind(LedgerKind::DryRun).next().is_some();
        let live = self.port.is_live();
        if live && dry {
            return Err(BenchError::new("DRY_RUN_LEDGER", "this run id holds scripted calls; start a live run under a new run id"));
        }
        if !live && !dry {
            if self.ledger.of_kind(LedgerKind::Intent).next().is_some() {
                return Err(BenchError::new("LIVE_LEDGER", "this run id holds live calls; a scripted port may not extend it"));
            }
            self.ledger.append(LedgerKind::DryRun, json!({"dry_run": true, "authority_effect": "None"}))?;
        }
        Ok(())
    }

    fn recover(&mut self) -> Result<(), BenchError> {
        let mut intents: BTreeMap<String, Value> = BTreeMap::new();
        let mut closed: BTreeSet<String> = BTreeSet::new();
        let mut per_triple: BTreeMap<String, Acc> = BTreeMap::new();
        // Holds already in the ledger count too: a crash between a hold and
        // its triple's Settled record must still settle as a hold.
        let mut held: BTreeSet<String> = BTreeSet::new();
        for e in self.ledger.entries() {
            let attempt = e.body["attempt_id"].as_str().unwrap_or_default().to_string();
            match e.kind {
                LedgerKind::Intent => {
                    intents.insert(attempt, e.body.clone());
                }
                LedgerKind::SettledCall | LedgerKind::AmbiguousHold => {
                    let cost = if e.kind == LedgerKind::SettledCall {
                        body_u64(&e.body, "cost_microusd")
                    } else {
                        body_u64(&e.body, "reserved_microusd")
                    };
                    self.spent += cost;
                    let triple = e.body["triple"].as_str().unwrap_or_default().to_string();
                    if e.kind == LedgerKind::AmbiguousHold {
                        held.insert(triple.clone());
                    }
                    let acc = per_triple.entry(triple).or_default();
                    acc.calls += 1;
                    acc.cost += cost;
                    acc.input_tokens += body_u64(&e.body, "input_tokens");
                    acc.output_tokens += body_u64(&e.body, "output_tokens");
                    closed.insert(attempt);
                }
                LedgerKind::Settled => {
                    let outcome: RunOutcome = serde_json::from_value(e.body.clone())
                        .map_err(|err| BenchError::new("LEDGER_RECORD_INVALID", err.to_string()))?;
                    self.settled.insert(outcome.triple.clone(), outcome);
                }
                LedgerKind::KeyReveal => {
                    if let Some(id) = e.body["id"].as_str() {
                        self.revealed.insert(id.to_string());
                    }
                }
                _ => {}
            }
        }
        for (attempt, intent) in intents.iter().filter(|(a, _)| !closed.contains(*a)) {
            let reserved = body_u64(intent, "reserved_microusd");
            let triple = intent["triple"].as_str().unwrap_or_default().to_string();
            self.ledger.append(
                LedgerKind::AmbiguousHold,
                json!({"attempt_id": attempt, "triple": triple, "reserved_microusd": reserved, "code": "INTENT_WITHOUT_SETTLEMENT"}),
            )?;
            self.spent += reserved;
            let acc = per_triple.entry(triple.clone()).or_default();
            acc.calls += 1;
            acc.cost += reserved;
            held.insert(triple);
        }
        for (triple, acc) in per_triple {
            if self.settled.contains_key(&triple) {
                continue;
            }
            let terminal = if held.contains(&triple) {
                Terminal::AmbiguousHold
            } else {
                Terminal::InfrastructureFailure("INTERRUPTED".into())
            };
            let Some(intent) = intents.values().find(|i| i["triple"].as_str() == Some(triple.as_str())) else {
                continue;
            };
            // A composite part runs as `<composite>.p<i>`; its outcome names the part.
            let run_id = intent["instance_id"].as_str().unwrap_or_default().to_string();
            let instance_id = run_id
                .rsplit_once(".p")
                .and_then(|(cmp, i)| self.manifest.instance(cmp)?.parts.get(i.parse::<usize>().ok()?).cloned())
                .unwrap_or(run_id);
            let outcome = RunOutcome {
                triple: triple.clone(),
                instance_id,
                test: intent["test"].as_str().unwrap_or_default().to_string(),
                arm: serde_json::from_value(intent["arm"].clone())
                    .map_err(|e| BenchError::new("LEDGER_RECORD_INVALID", e.to_string()))?,
                sample: u32::try_from(body_u64(intent, "sample")).unwrap_or(u32::MAX),
                calls: acc.calls,
                input_tokens: acc.input_tokens,
                output_tokens: acc.output_tokens,
                cost_microusd: acc.cost,
                wall_ms: 0,
                terminal,
                final_answer: None,
                model_answer: None,
                host_outcome: None,
                ddc_letters: String::new(),
                operand_ids: Vec::new(),
                part_triples: Vec::new(),
            };
            self.settle(outcome)?;
        }
        Ok(())
    }

    pub fn ledger(&self) -> &BenchLedger {
        &self.ledger
    }

    pub fn port(&self) -> &P {
        &self.port
    }

    pub fn manifest(&self) -> &Manifest {
        &self.manifest
    }

    pub fn spent_microusd(&self) -> u64 {
        self.spent
    }

    pub fn settled(&self) -> &BTreeMap<String, RunOutcome> {
        &self.settled
    }

    fn settle(&mut self, outcome: RunOutcome) -> Result<(), BenchError> {
        let body = serde_json::to_value(&outcome).map_err(|e| BenchError::new("SERIALIZE_FAILED", e.to_string()))?;
        self.ledger.append(LedgerKind::Settled, body)?;
        self.settled.insert(outcome.triple.clone(), outcome);
        Ok(())
    }

    fn reserve(&self, prompt_bytes: usize) -> u64 {
        // Upper bound: at most one input token per prompt byte.
        let cost = &self.price_in * BigRational::from_integer(BigInt::from(prompt_bytes))
            + &self.price_out * BigRational::from_integer(BigInt::from(self.manifest.spec.max_output_tokens));
        u64::try_from(cost.ceil().to_integer()).unwrap_or(u64::MAX)
    }

    #[allow(clippy::too_many_arguments)]
    fn call(
        &mut self,
        instance: &PublicInstance,
        arm: Arm,
        sample: u32,
        call_index: u32,
        prompt: &str,
        guidance: Option<&str>,
        acc: &mut Acc,
    ) -> Result<CallResult, BenchError> {
        let triple = triple_key(&instance.id, arm, sample);
        let attempt_id = format!("{triple}:{call_index}");
        let turn = PreparedTaskTurn::prepare(SYSTEM_TEXT, prompt, &instance.id, &attempt_id, json!({}), CHECKER_ID)
            .map_err(|r| BenchError::new("PFP_PREPARE_FAILED", r.code))?;
        let mut user = turn.user.clone();
        if let Some(g) = guidance {
            user.push_str(REPAIR_GUIDANCE_PREFIX);
            user.push_str(g);
        }
        let reserved = self.reserve(turn.system.len() + user.len());
        if self.spent.saturating_add(reserved) > self.manifest.spec.cap_microusd {
            return Ok(CallResult::Stop(Terminal::BudgetExhausted));
        }
        self.ledger.append(
            LedgerKind::Intent,
            json!({
                "attempt_id": attempt_id, "triple": triple, "instance_id": instance.id, "test": instance.test,
                "arm": arm, "sample": sample, "reserved_microusd": reserved,
                "port": if self.port.is_live() { "live" } else { "scripted" },
                "system_sha256": sha256_hex(turn.system.as_bytes()), "user_sha256": sha256_hex(user.as_bytes()),
                "pfp_binding": turn.binding,
            }),
        )?;
        self.spent += reserved;
        acc.calls += 1;
        let call = ModelCall {
            attempt_id: attempt_id.clone(),
            system: turn.system.clone(),
            user,
            response_format: self.manifest.spec.structured_output.then(|| json!({"type": "json_object"})),
            max_output_tokens: self.manifest.spec.max_output_tokens,
            seed: None,
            reasoning_effort: self.manifest.spec.model.reasoning_effort.clone(),
        };
        let start = Instant::now();
        let sent = self.port.send(&self.manifest.spec.model.model_id, &call);
        let wall_ms = u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX);
        acc.wall_ms += wall_ms;
        let reply = match sent {
            Ok(reply) => reply,
            Err(refusal) => {
                self.ledger.append(
                    LedgerKind::AmbiguousHold,
                    json!({"attempt_id": attempt_id, "triple": triple, "reserved_microusd": reserved, "code": refusal.code}),
                )?;
                acc.cost += reserved;
                return Ok(CallResult::Stop(Terminal::InfrastructureFailure(refusal.code)));
            }
        };
        self.ledger.append(
            LedgerKind::ReplyBytes,
            json!({"attempt_id": attempt_id, "status": reply.status, "truncated": reply.truncated, "body_hex": hex::encode(&reply.body)}),
        )?;
        let settled = settle_reply(&self.leg, &self.manifest.spec.model.model_id, reserved, &reply, &turn.binding)?;
        let (cost, cost_source, input_tokens, output_tokens) =
            (settled.cost_microusd, settled.cost_source, settled.input_tokens, settled.output_tokens);
        let (finish, model, result) = (settled.finish_reason, settled.model, settled.result);
        self.spent = self.spent - reserved + cost;
        acc.cost += cost;
        acc.input_tokens += input_tokens;
        acc.output_tokens += output_tokens;
        let outcome = result.record();
        self.ledger.append(
            LedgerKind::SettledCall,
            json!({
                "attempt_id": attempt_id, "triple": triple, "status": reply.status,
                "input_tokens": input_tokens, "output_tokens": output_tokens,
                "cost_microusd": cost, "cost_source": cost_source, "reserved_microusd": reserved,
                "finish_reason": finish, "model": model, "wall_ms": wall_ms, "outcome": outcome,
            }),
        )?;
        Ok(result)
    }

    fn run_triple(
        &mut self,
        instance: &PublicInstance,
        arm: Arm,
        sample: u32,
        operands: &[OperandText],
    ) -> Result<RunOutcome, BenchError> {
        let triple = triple_key(&instance.id, arm, sample);
        let mut acc = Acc::default();
        let mut ddc = DdcEmitter::new();
        let mut terminal = Terminal::Answered;
        let mut final_answer = None;
        let mut model_answer = None;
        let mut host_outcome = None;
        if !arm.is_woland() {
            match self.call(instance, arm, sample, 0, &plain_prompt(instance), None, &mut acc)? {
                CallResult::Answer(a) => {
                    final_answer = Some(FinalAnswer::from_result(a.clone()));
                    model_answer = final_answer.clone();
                }
                CallResult::Stop(t) => terminal = t,
            }
        } else {
            let prompt = extract_prompt(instance, operands);
            let mut guidance: Option<String> = None;
            let max = self.manifest.spec.max_calls_per_instance;
            for call_index in 0..max {
                let answer = match self.call(instance, arm, sample, call_index, &prompt, guidance.as_deref(), &mut acc)? {
                    CallResult::Stop(t) => {
                        terminal = t;
                        break;
                    }
                    CallResult::Answer(a) => a,
                };
                model_answer = Some(FinalAnswer::from_result(answer.clone()));
                match host_step(&instance.text, &triple, arm, call_index, &answer, call_index + 1 == max, &mut ddc) {
                    HostStep::Retry(g) => guidance = Some(g),
                    HostStep::Final { answer, host_outcome: h } => {
                        final_answer = Some(answer);
                        host_outcome = Some(h);
                        break;
                    }
                }
            }
            if terminal == Terminal::Answered {
                ddc.emit(DdcOp::Terminalize, "host:bench", "answered", "settled", &triple, None);
            }
            for row in ddc.rows() {
                let row = serde_json::to_value(row).map_err(|e| BenchError::new("SERIALIZE_FAILED", e.to_string()))?;
                self.ledger.append(LedgerKind::DdcRow, json!({"triple": triple, "row": row}))?;
            }
            if let Some(h) = &host_outcome {
                self.ledger.append(LedgerKind::HostOutcome, json!({"triple": triple, "outcome": h}))?;
            }
        }
        if terminal != Terminal::Answered {
            final_answer = None;
        }
        Ok(RunOutcome {
            triple,
            instance_id: instance.id.clone(),
            test: instance.test.clone(),
            arm,
            sample,
            calls: acc.calls,
            input_tokens: acc.input_tokens,
            output_tokens: acc.output_tokens,
            cost_microusd: acc.cost,
            wall_ms: acc.wall_ms,
            terminal,
            final_answer,
            model_answer,
            host_outcome,
            ddc_letters: ddc.letters(),
            operand_ids: operands.iter().map(|o| o.id.clone()).collect(),
            part_triples: Vec::new(),
        })
    }

    fn reveal_and_grade(
        &mut self,
        test: &str,
        instance: &PublicInstance,
        triples: &[String],
        hooks: &mut dyn RunHooks,
    ) -> Result<u64, BenchError> {
        if !self.instance_settled(instance) {
            return Err(BenchError::new(
                "KEY_NOT_SETTLED",
                format!("{} has unsettled triples in its own test; its key stays sealed", instance.id),
            ));
        }
        let settled_ids = BTreeSet::from([instance.id.clone()]);
        let key = open_key(&self.dir, &self.manifest, &instance.id, &settled_ids)?;
        let key_line = serde_json::to_string(&key).map_err(|e| BenchError::new("SERIALIZE_FAILED", e.to_string()))?;
        if self.revealed.insert(instance.id.clone()) {
            self.ledger.append(
                LedgerKind::KeyReveal,
                json!({"id": instance.id, "salt": key.salt, "key_sha256": sha256_hex(key_line.as_bytes())}),
            )?;
        }
        let already: BTreeSet<String> = self
            .ledger
            .of_kind(LedgerKind::Grade)
            .filter_map(|e| e.body["triple"].as_str().map(str::to_string))
            .collect();
        let mut graded = Vec::new();
        for triple in triples {
            if already.contains(triple) {
                continue;
            }
            let Some(outcome) = self.settled.get(triple).cloned() else { continue };
            let Some(answer) = outcome.final_answer.as_ref().filter(|_| outcome.terminal == Terminal::Answered) else {
                continue;
            };
            let (g, extraction) = grade(&key.instance, &answer.as_result());
            let model_extraction = match (&outcome.model_answer, &key.instance.carrier) {
                (Some(FinalAnswer::Answer(a)), Some(truth)) if outcome.arm.is_woland() => {
                    Some(crate::grade::grade_extraction(truth, a.carrier.as_ref().map(|c| c.to_sign_graph()).as_ref()))
                }
                _ => extraction,
            };
            let record = self.ledger.append(
                LedgerKind::Grade,
                json!({
                    "triple": triple, "instance_id": instance.id, "test": test, "arm": outcome.arm.as_str(),
                    "sample": outcome.sample, "grade": g.as_str(), "is_bluff": g.is_bluff(),
                    "extraction": model_extraction, "calls": outcome.calls, "cost_microusd": outcome.cost_microusd,
                    "authority_effect": "None",
                }),
            )?;
            graded.push(GradedTriple {
                outcome,
                grade: g,
                extraction: model_extraction,
                grade_record_sha256: record.record_sha256.clone(),
            });
        }
        let reference_triple = format!("{}:HostOnly:0", instance.id);
        if let Some(truth) = key.instance.carrier.as_ref().filter(|_| !already.contains(&reference_triple)) {
            let reference = host_solve(truth)?;
            let (g, _) = grade(&key.instance, &Ok(reference.to_answer(Some(truth))));
            self.ledger.append(
                LedgerKind::Grade,
                json!({"triple": reference_triple, "instance_id": instance.id, "test": test,
                       "arm": "HostOnly", "sample": 0, "grade": g.as_str(), "is_bluff": g.is_bluff(),
                       "calls": 0, "cost_microusd": 0, "authority_effect": "None"}),
            )?;
        }
        hooks.after_instance(&mut self.ledger, test, instance, &key, &graded)?;
        Ok(graded.len() as u64)
    }

    /// Every triple the spec plans for this instance in its own test is settled.
    fn instance_settled(&self, instance: &PublicInstance) -> bool {
        let Some(spec) = self.manifest.spec.tests.get(&instance.test) else {
            // A composite's fresh part: its only triples are the composite's.
            return instance.test.ends_with("/part");
        };
        spec.arms.iter().all(|arm| (0..spec.samples).all(|s| self.settled.contains_key(&triple_key(&instance.id, *arm, s))))
    }

    /// Run every unsettled triple of one test, in manifest order.
    pub fn run_test(&mut self, test: &str, hooks: &mut dyn RunHooks) -> Result<TestSummary, BenchError> {
        self.run_test_bounded(test, hooks, None)
    }

    /// Like `run_test`, but stop after `limit` new triples (a pilot slice).
    pub fn run_test_bounded(
        &mut self,
        test: &str,
        hooks: &mut dyn RunHooks,
        limit: Option<u64>,
    ) -> Result<TestSummary, BenchError> {
        let spec = self
            .manifest
            .spec
            .tests
            .get(test)
            .cloned()
            .ok_or_else(|| BenchError::new("SPEC_INVALID", format!("unknown test {test}")))?;
        if spec.kind == TestKind::Composite {
            return self.run_composite_test(test, &spec, hooks, limit);
        }
        let instances: Vec<PublicInstance> = self.manifest.test_instances(test).cloned().collect();
        let (mut triples_run, mut graded) = (0u64, 0u64);
        for instance in &instances {
            let mut triples = Vec::new();
            for arm in &spec.arms {
                for sample in 0..spec.samples {
                    let triple = triple_key(&instance.id, *arm, sample);
                    triples.push(triple.clone());
                    if self.settled.contains_key(&triple) || limit.is_some_and(|l| triples_run >= l) {
                        continue;
                    }
                    let operands = if arm.is_woland() { hooks.operands(test, *arm, instance) } else { Vec::new() };
                    let outcome = self.run_triple(instance, *arm, sample, &operands)?;
                    self.settle(outcome)?;
                    triples_run += 1;
                }
            }
            // Idempotent: a crash between the key reveal and the grades is
            // finished on the next open, so no settled triple stays ungraded.
            if triples.iter().all(|t| self.settled.contains_key(t)) {
                graded += self.reveal_and_grade(test, instance, &triples, hooks)?;
            }
        }
        hooks.test_end(test);
        let summary = TestSummary { test: test.to_string(), triples: triples_run, graded, spent_microusd: self.spent };
        self.ledger.append(
            LedgerKind::RunEnd,
            serde_json::to_value(&summary).map_err(|e| BenchError::new("SERIALIZE_FAILED", e.to_string()))?,
        )?;
        Ok(summary)
    }

    /// T9a: split each composite at the generator's marks; a part whose exact
    /// text has a checked earlier answer is reused with zero calls, any other
    /// part runs fresh as its own triple.
    fn run_composite_test(
        &mut self,
        test: &str,
        spec: &crate::manifest::TestSpec,
        hooks: &mut dyn RunHooks,
        limit: Option<u64>,
    ) -> Result<TestSummary, BenchError> {
        use crate::composite::split_parts;
        use crate::learn::reuse::ReuseIndex;
        use omega_prompt_civilization::prompt_family::{text_digest, PromptNode};
        use omega_prompt_civilization::prompt_family_v2::{birth_children, PromptNodeV2};
        if let Some(source) = &spec.reuse_from {
            let unsettled = self.manifest.test_instances(source).filter(|i| !self.instance_settled(i)).count();
            if unsettled > 0 {
                return Err(BenchError::new(
                    "REUSE_SOURCE_UNSETTLED",
                    format!("{source} has {unsettled} unsettled instances; run it before {test}"),
                ));
            }
        }
        let index = ReuseIndex::from_ledger(&self.ledger, &self.manifest, &self.settled, spec.reuse_from.as_deref());
        let composites: Vec<PublicInstance> = self.manifest.test_instances(test).cloned().collect();
        let (mut triples_run, mut graded) = (0u64, 0u64);
        for composite in &composites {
            let texts = split_parts(&composite.text, composite.parts.len())?;
            for arm in &spec.arms {
                for sample in 0..spec.samples {
                    let triple = triple_key(&composite.id, *arm, sample);
                    if self.settled.contains_key(&triple) || limit.is_some_and(|l| triples_run >= l) {
                        continue;
                    }
                    let parent = PromptNodeV2::from_v1(PromptNode {
                        prompt_digest: text_digest(&composite.text),
                        relation: "root".into(),
                        shape: None,
                        parent_id: None,
                        reader_digest: None,
                        domain_labels: Vec::new(),
                    });
                    let digests: Vec<String> = texts.iter().map(|t| text_digest(t)).collect();
                    let kids = birth_children(&parent, &digests, &triple)
                        .map_err(|r| BenchError::new("PROMPT_NODE_INVALID", r.code))?;
                    self.ledger.append(
                        LedgerKind::PromptNode,
                        json!({"triple": triple, "parent": parent, "children": kids, "authority_effect": "None"}),
                    )?;
                    let mut total = Acc::default();
                    let mut part_triples = Vec::new();
                    let mut terminal = Terminal::Answered;
                    let mut letters = String::new();
                    for (i, (part_id, text)) in composite.parts.iter().zip(&texts).enumerate() {
                        let part = self
                            .manifest
                            .instance(part_id)
                            .cloned()
                            .ok_or_else(|| BenchError::new("COMPOSITE_INVALID", part_id.clone()))?;
                        let own = triple_key(&format!("{}.p{i}", composite.id), *arm, sample);
                        let hit = if self.settled.contains_key(&own) { None } else { index.lookup(text) };
                        if let Some(hit) = hit {
                            self.ledger.append(
                                LedgerKind::ReuseHit,
                                json!({"triple": triple, "part": i, "part_id": part_id, "source_triple": hit.source_triple,
                                       "grade_record_sha256": hit.grade_record_sha256,
                                       "answer_sha256": sha256_hex(serde_json::to_string(&hit.answer).unwrap_or_default().as_bytes())}),
                            )?;
                            part_triples.push(hit.source_triple.clone());
                            continue;
                        }
                        self.ledger.append(LedgerKind::ReuseMiss, json!({"triple": triple, "part": i, "part_id": part_id}))?;
                        let mut run_as = part.clone();
                        run_as.id = format!("{}.p{i}", composite.id);
                        run_as.test = format!("{test}/part");
                        let part_triple = triple_key(&run_as.id, *arm, sample);
                        let fresh = !self.settled.contains_key(&part_triple);
                        let outcome = match self.settled.get(&part_triple) {
                            Some(done) => done.clone(),
                            None => {
                                let mut o = self.run_triple(&run_as, *arm, sample, &hooks.operands(test, *arm, &part))?;
                                o.instance_id = part.id.clone();
                                o.test = format!("{test}/part");
                                o
                            }
                        };
                        total.calls += outcome.calls;
                        total.input_tokens += outcome.input_tokens;
                        total.output_tokens += outcome.output_tokens;
                        total.cost += outcome.cost_microusd;
                        total.wall_ms += outcome.wall_ms;
                        letters.push_str(&outcome.ddc_letters);
                        if outcome.terminal != Terminal::Answered && terminal == Terminal::Answered {
                            terminal = outcome.terminal.clone();
                        }
                        part_triples.push(outcome.triple.clone());
                        if fresh {
                            self.settle(outcome)?;
                        }
                    }
                    for (part_id, part_triple) in composite.parts.iter().zip(&part_triples) {
                        if part_triple.starts_with(&format!("{}.p", composite.id)) {
                            let part = self.manifest.instance(part_id).cloned().ok_or_else(|| BenchError::new("COMPOSITE_INVALID", part_id.clone()))?;
                            graded += self.reveal_and_grade(&format!("{test}/part"), &part, std::slice::from_ref(part_triple), hooks)?;
                        }
                    }
                    self.settle(RunOutcome {
                        triple: triple.clone(),
                        instance_id: composite.id.clone(),
                        test: test.to_string(),
                        arm: *arm,
                        sample,
                        calls: total.calls,
                        input_tokens: total.input_tokens,
                        output_tokens: total.output_tokens,
                        cost_microusd: total.cost,
                        wall_ms: total.wall_ms,
                        terminal,
                        final_answer: None,
                        model_answer: None,
                        host_outcome: Some("COMPOSITE".into()),
                        ddc_letters: letters,
                        operand_ids: Vec::new(),
                        part_triples: part_triples.clone(),
                    })?;
                    triples_run += 1;
                }
            }
        }
        hooks.test_end(test);
        let summary = TestSummary { test: test.to_string(), triples: triples_run, graded, spent_microusd: self.spent };
        self.ledger.append(
            LedgerKind::RunEnd,
            serde_json::to_value(&summary).map_err(|e| BenchError::new("SERIALIZE_FAILED", e.to_string()))?,
        )?;
        Ok(summary)
    }
}
