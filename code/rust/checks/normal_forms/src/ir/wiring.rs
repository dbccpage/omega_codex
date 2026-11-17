//! Operadic pipeline wiring (NF-IR layer 3). Ports `normal_forms/ir_wiring.py`.
//!
//! Kernel passes compose sequentially ([`seq_passes`], fail-closed, with
//! dead-check elimination), in parallel ([`par_passes`], joined in the
//! terminal severity semilattice
//! `Preserve < Repair < Quarantine < Recompute < Invalidate < Reject < Refuse`)
//! and behind an authority gate ([`guard_pass`]). Lossy CODA_MUR hops chain
//! their ledger digests into a SHA-256 loss chain.
//!
//! The Python `NFWiringNode` dataclass carries a `kind` string; here the node
//! is an enum, so the Python `ValueError` paths (unknown kind, guard without a
//! child) cannot arise. The Python `policy_verifier: Any` is an
//! `Option<serde_json::Value>`: a JSON string is the bare-string case, a JSON
//! object the verifier record, anything else counts as absent.
//!
//! AuthorityEffect: None. certified_implies_authorized: false.

use serde_json::Value;
use sha2::{Digest, Sha256};

use super::kernel::{evaluate_nf_kernel, ConstructiveWitnessPair, KernelEvaluationReceipt, NFKernelSpec, Row};
use super::subsumption::{subsumes_kernel_spec, ElidedCheckRecord};
use crate::cochain::pyval::{py_repr, py_str, py_strip};

/// The seven canonical terminals in severity order (Python `TERMINAL_SEVERITY_RANK`).
pub const TERMINAL_SEVERITY_ORDER: [&str; 7] =
    ["Preserve", "Repair", "Quarantine", "Recompute", "Invalidate", "Reject", "Refuse"];

/// Severity rank of a terminal; unknown terminals rank as `Refuse` (6).
pub fn terminal_severity_rank(terminal: &str) -> usize {
    TERMINAL_SEVERITY_ORDER.iter().position(|t| *t == terminal).unwrap_or(6)
}

/// Least upper bound in the terminal severity semilattice (`Preserve` for none).
/// On equal rank the first terminal seen is kept.
pub fn join_canonical_terminals<S: AsRef<str>>(terminals: &[S]) -> String {
    let mut best = "Preserve";
    let mut best_rank: i64 = -1;
    for t in terminals {
        let rank = terminal_severity_rank(t.as_ref()) as i64;
        if rank > best_rank {
            best_rank = rank;
            best = t.as_ref();
        }
    }
    best.to_string()
}

/// True for the admitted terminals `Preserve`, `Repair`, `Quarantine`.
pub fn is_admitted_terminal(terminal: &str) -> bool {
    matches!(terminal, "Preserve" | "Repair" | "Quarantine")
}

/// Default producer identity of a guard node.
pub const DEFAULT_PRODUCER_IDENTITY: &str = "nf_wiring_producer";

/// A node of an operadic normal-form wiring DAG.
#[derive(Clone, Debug, PartialEq)]
pub enum NFWiringNode {
    Leaf(NFKernelSpec),
    Seq { children: Vec<NFWiringNode>, enable_dce: bool },
    Par(Vec<NFWiringNode>),
    Guard { child: Box<NFWiringNode>, policy_verifier: Option<Value>, producer_identity: String },
}

impl NFWiringNode {
    /// The Python `kind` string.
    pub fn kind(&self) -> &'static str {
        match self {
            NFWiringNode::Leaf(_) => "leaf",
            NFWiringNode::Seq { .. } => "seq",
            NFWiringNode::Par(_) => "par",
            NFWiringNode::Guard { .. } => "guard",
        }
    }
}

/// One hop of the cumulative SHA-256 chain of CODA_MUR loss ledgers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerkleLossChainEntry {
    pub step_index: usize,
    pub contract_id: String,
    pub erased_attributes: Vec<String>,
    pub ledger_digest: String,
    pub cumulative_chain_digest: String,
}

/// Receipt emitted by [`evaluate_wiring_dag`].
#[derive(Clone, Debug, PartialEq)]
pub struct WiringEvaluationReceipt {
    pub node_kind: String,
    pub executed_specs_count: usize,
    pub elided_specs_count: usize,
    pub leaf_receipts: Vec<KernelEvaluationReceipt>,
    pub elided_records: Vec<ElidedCheckRecord>,
    pub loss_chain: Vec<MerkleLossChainEntry>,
    pub loss_chain_head_digest: Option<String>,
    pub counterexamples: Vec<ConstructiveWitnessPair>,
    pub canonical_terminal: String,
    pub admitted: bool,
    pub certified: bool,
    pub authorized: bool,
    pub authorization_status: String,
    pub authority_effect: String,
    pub certified_implies_authorized: bool,
    pub reason: String,
}

/// Wraps one kernel spec as an atomic node.
pub fn leaf_pass(spec: NFKernelSpec) -> NFWiringNode {
    NFWiringNode::Leaf(spec)
}

/// Sequential composition with fail-closed short-circuiting and optional DCE.
pub fn seq_passes(nodes: Vec<NFWiringNode>, enable_dce: bool) -> NFWiringNode {
    NFWiringNode::Seq { children: nodes, enable_dce }
}

/// Parallel fan-out / fan-in over the terminal severity semilattice.
pub fn par_passes(nodes: Vec<NFWiringNode>) -> NFWiringNode {
    NFWiringNode::Par(nodes)
}

/// Wraps a DAG in an authority gate checked by an independent verifier.
pub fn guard_pass(node: NFWiringNode, policy_verifier: Option<Value>, producer_identity: &str) -> NFWiringNode {
    NFWiringNode::Guard { child: Box::new(node), policy_verifier, producer_identity: producer_identity.to_string() }
}

fn sha256_hex(text: &str) -> String {
    Sha256::digest(text.as_bytes()).iter().map(|b| format!("{b:02x}")).collect()
}

fn advance_merkle_chain(
    prev_head: Option<&str>,
    step_index: usize,
    contract_id: &str,
    erased_attributes: &[String],
    ledger_digest: &str,
) -> MerkleLossChainEntry {
    let genesis = prev_head.map(str::to_string).unwrap_or_else(|| "0".repeat(64));
    let mut erased = erased_attributes.to_vec();
    erased.sort();
    let payload = format!("{genesis}:{contract_id}:{}:{ledger_digest}", erased.join(","));
    MerkleLossChainEntry {
        step_index,
        contract_id: contract_id.to_string(),
        erased_attributes: erased,
        ledger_digest: ledger_digest.to_string(),
        cumulative_chain_digest: sha256_hex(&payload),
    }
}

fn witness_sort_key(w: &ConstructiveWitnessPair) -> [String; 6] {
    [
        w.left_id.clone(),
        w.right_id.clone(),
        w.witness_kind.clone(),
        w.feature.clone(),
        py_repr(&w.left_value),
        py_repr(&w.right_value),
    ]
}

#[derive(Default)]
struct SeqState<'a> {
    admitted_specs: Vec<(usize, &'a NFKernelSpec)>,
    leaf_receipts: Vec<KernelEvaluationReceipt>,
    elided_records: Vec<ElidedCheckRecord>,
    loss_chain: Vec<MerkleLossChainEntry>,
    counterexamples: Vec<ConstructiveWitnessPair>,
    terminals: Vec<String>,
    step_counter: usize,
    halted: bool,
    halt_reason: String,
}

impl SeqState<'_> {
    fn head_digest(&self) -> Option<String> {
        self.loss_chain.last().map(|e| e.cumulative_chain_digest.clone())
    }
}

/// Python truthiness of a ledger's `merkle_digest`.
fn ledger_digest(ledger: &Value) -> Option<String> {
    let d = ledger.get("merkle_digest")?;
    crate::cochain::pyval::truthy(d).then(|| py_str(d))
}

fn ledger_erased(ledger: &Value) -> Vec<String> {
    ledger
        .get("erased_attributes")
        .and_then(Value::as_array)
        .map(|a| a.iter().map(py_str).collect())
        .unwrap_or_default()
}

fn eval_into_seq_state<'a>(node: &'a NFWiringNode, rows: &[Row], state: &mut SeqState<'a>, active_dce: bool) {
    if state.halted {
        return;
    }
    match node {
        NFWiringNode::Leaf(spec) => {
            let curr = state.step_counter;
            state.step_counter += 1;
            if active_dce {
                for (prev_idx, prev_spec) in &state.admitted_specs {
                    let (ok, reason) = subsumes_kernel_spec(prev_spec, spec, None);
                    if ok {
                        state.elided_records.push(ElidedCheckRecord {
                            elided_index: curr,
                            elided_contract_id: spec.contract_id.clone(),
                            subsumed_by_index: *prev_idx,
                            subsumed_by_contract_id: prev_spec.contract_id.clone(),
                            reason,
                        });
                        return;
                    }
                }
            }
            let r = evaluate_nf_kernel(spec, rows);
            state.terminals.push(r.canonical_terminal.clone());
            if let Some(ledger) = &r.loss_ledger {
                if let Some(digest) = ledger_digest(ledger) {
                    let entry = advance_merkle_chain(
                        state.head_digest().as_deref(),
                        state.loss_chain.len(),
                        &spec.contract_id,
                        &ledger_erased(ledger),
                        &digest,
                    );
                    state.loss_chain.push(entry);
                }
            }
            let admitted = r.admitted;
            if !admitted {
                if let Some(cx) = &r.minimal_counterexample {
                    state.counterexamples.push(cx.clone());
                }
                state.halted = true;
                state.halt_reason = r.reason.clone();
            }
            state.leaf_receipts.push(r);
            if admitted {
                state.admitted_specs.push((curr, spec));
            }
        }
        NFWiringNode::Seq { children, enable_dce } => {
            let child_dce = active_dce && *enable_dce;
            for child in children {
                eval_into_seq_state(child, rows, state, child_dce);
                if state.halted {
                    return;
                }
            }
        }
        NFWiringNode::Par(_) | NFWiringNode::Guard { .. } => {
            let sub = evaluate_wiring_dag(node, rows);
            state.step_counter += sub.executed_specs_count + sub.elided_specs_count;
            state.leaf_receipts.extend(sub.leaf_receipts.iter().cloned());
            state.elided_records.extend(sub.elided_records.iter().cloned());
            state.terminals.push(sub.canonical_terminal.clone());
            for le in &sub.loss_chain {
                let chained = advance_merkle_chain(
                    state.head_digest().as_deref(),
                    state.loss_chain.len(),
                    &le.contract_id,
                    &le.erased_attributes,
                    &le.ledger_digest,
                );
                state.loss_chain.push(chained);
            }
            if !sub.admitted {
                state.counterexamples.extend(sub.counterexamples.iter().cloned());
                state.halted = true;
                state.halt_reason = sub.reason.clone();
            }
        }
    }
}

fn status_for(admitted: bool) -> String {
    if admitted { "certified_not_authorized" } else { "rejected" }.to_string()
}

/// Copy of an inner receipt under a guard, with the gate's verdict.
fn guarded(
    inner: &WiringEvaluationReceipt,
    terminal: &str,
    admitted: bool,
    certified: bool,
    authorized: bool,
    status: &str,
    reason: String,
) -> WiringEvaluationReceipt {
    WiringEvaluationReceipt {
        node_kind: "guard".to_string(),
        canonical_terminal: terminal.to_string(),
        admitted,
        certified,
        authorized,
        authorization_status: status.to_string(),
        reason,
        ..inner.clone()
    }
}

/// Evaluates a wiring DAG over `carrier_rows`.
pub fn evaluate_wiring_dag(root: &NFWiringNode, carrier_rows: &[Row]) -> WiringEvaluationReceipt {
    match root {
        NFWiringNode::Leaf(_) | NFWiringNode::Seq { .. } => {
            let mut state = SeqState::default();
            let dce = matches!(root, NFWiringNode::Seq { enable_dce: true, .. });
            eval_into_seq_state(root, carrier_rows, &mut state, dce);
            let final_term = join_canonical_terminals(&state.terminals);
            let admitted = !state.halted && is_admitted_terminal(&final_term);
            let head = state.head_digest();
            WiringEvaluationReceipt {
                node_kind: root.kind().to_string(),
                executed_specs_count: state.leaf_receipts.len(),
                elided_specs_count: state.elided_records.len(),
                leaf_receipts: state.leaf_receipts,
                elided_records: state.elided_records,
                loss_chain: state.loss_chain,
                loss_chain_head_digest: head,
                counterexamples: state.counterexamples,
                canonical_terminal: final_term,
                admitted,
                certified: admitted,
                authorized: false,
                authorization_status: status_for(admitted),
                authority_effect: "None".to_string(),
                certified_implies_authorized: false,
                reason: if state.halted { state.halt_reason } else { "Sequential wiring admitted.".to_string() },
            }
        }
        NFWiringNode::Par(children) => {
            let branches: Vec<WiringEvaluationReceipt> =
                children.iter().map(|c| evaluate_wiring_dag(c, carrier_rows)).collect();
            let mut leafs = Vec::new();
            let mut elided = Vec::new();
            let mut raw_loss: Vec<(String, String, Vec<String>)> = Vec::new();
            let mut raw_cxs = Vec::new();
            let mut terminals = Vec::new();
            let mut reasons = Vec::new();
            for br in &branches {
                leafs.extend(br.leaf_receipts.iter().cloned());
                elided.extend(br.elided_records.iter().cloned());
                terminals.push(br.canonical_terminal.clone());
                raw_cxs.extend(br.counterexamples.iter().cloned());
                if !br.admitted && !br.reason.is_empty() {
                    reasons.push(br.reason.clone());
                }
                for le in &br.loss_chain {
                    raw_loss.push((le.ledger_digest.clone(), le.contract_id.clone(), le.erased_attributes.clone()));
                }
            }
            raw_loss.sort();
            let mut chain: Vec<MerkleLossChainEntry> = Vec::new();
            let mut prev: Option<String> = None;
            for (idx, (digest, cid, erased)) in raw_loss.iter().enumerate() {
                let e = advance_merkle_chain(prev.as_deref(), idx, cid, erased, digest);
                prev = Some(e.cumulative_chain_digest.clone());
                chain.push(e);
            }
            raw_cxs.sort_by_key(witness_sort_key);
            let joined = join_canonical_terminals(&terminals);
            let admitted = branches.iter().all(|b| b.admitted) && is_admitted_terminal(&joined);
            WiringEvaluationReceipt {
                node_kind: "par".to_string(),
                executed_specs_count: leafs.len(),
                elided_specs_count: elided.len(),
                leaf_receipts: leafs,
                elided_records: elided,
                loss_chain: chain,
                loss_chain_head_digest: prev,
                counterexamples: raw_cxs,
                canonical_terminal: joined,
                admitted,
                certified: admitted,
                authorized: false,
                authorization_status: status_for(admitted),
                authority_effect: "None".to_string(),
                certified_implies_authorized: false,
                reason: if reasons.is_empty() { "Parallel wiring admitted.".to_string() } else { reasons.join("; ") },
            }
        }
        NFWiringNode::Guard { child, policy_verifier, producer_identity } => {
            let inner = evaluate_wiring_dag(child, carrier_rows);
            if !inner.admitted || !inner.certified {
                let t = inner.canonical_terminal.clone();
                return guarded(&inner, &t, false, false, false, "rejected_upstream", inner.reason.clone());
            }
            let record = match policy_verifier {
                Some(Value::String(_)) => {
                    return guarded(
                        &inner,
                        "Refuse",
                        false,
                        true,
                        false,
                        "unauthenticated_verifier_string",
                        "Bare string policy_verifier refused; independent verifier record required.".to_string(),
                    );
                }
                Some(Value::Object(m)) => m,
                _ => {
                    return guarded(
                        &inner,
                        "Refuse",
                        true,
                        true,
                        false,
                        "certified_not_authorized",
                        "Wiring DAG is certified, but policy_verifier is absent.".to_string(),
                    );
                }
            };
            let field = |k: &str| record.get(k).map(|v| py_strip(&py_str(v)).to_string()).unwrap_or_default();
            let verifier_id = field("verifier_identity");
            let outcome = field("outcome");
            if verifier_id.is_empty() || verifier_id == *producer_identity {
                return guarded(
                    &inner,
                    "Refuse",
                    false,
                    true,
                    false,
                    "self_authorized_violation",
                    format!(
                        "Policy verifier identity '{verifier_id}' is missing or matches producer_identity '{producer_identity}'."
                    ),
                );
            }
            if outcome != "authorized" {
                return guarded(
                    &inner,
                    "Refuse",
                    true,
                    true,
                    false,
                    "certified_not_authorized",
                    format!("Policy verifier outcome is '{outcome}' (requires 'authorized')."),
                );
            }
            let t = inner.canonical_terminal.clone();
            guarded(&inner, &t, true, true, true, "authorized", format!("Authorized by independent policy_verifier '{verifier_id}'."))
        }
    }
}
