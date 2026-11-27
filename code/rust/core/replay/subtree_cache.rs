//! Typed subtree cache on execution records (ticket SH-09a, plan
//! `https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf636686ef58484dcc72fbd69d1/omega_engine_ppo/plans/shepherd_gap_reversible_scopes.md`, S9a; N20).
//!
//! An entry is keyed by `(contract digest, input digest, binary digest)`,
//! read from EXE-01 records: `declaration_digest`, `input_sha256` and
//! `build.executable_sha256`. Its value is the recorded `output_sha256`.
//!
//! [`plan_edit`] takes a run (records in record order, each with the indices
//! of the earlier records whose outputs it reads) and one edited node, and
//! says for every node whether it is kept, reused or re-run:
//!
//! - the edited node and every node that reads from it, directly or through
//!   other nodes, re-run;
//! - a node recorded before the edited node is kept as recorded history. It
//!   is not a cache lookup and is not counted as reuse;
//! - every other node is looked up under its recorded contract and input
//!   digests and the current binary digest. A hit is reuse, a miss re-runs.
//!
//! A changed binary digest matches no entry, so every node re-runs and the
//! prefix is not kept either (DX9: no replay across binaries).
//!
//! Weak-coupling rule: when the edited node feeds every later node, nothing
//! after it can be reused and the receipt says `FULL_RERUN` ("full re-run,
//! reuse 0"), never a counterfactual. Suffix replay on a branchable trace is
//! S9b (SH-09) and is not built here.
//!
//! A cache hit is reuse of a recorded output under equal keys. It is not a
//! claim about what the edited run would have produced. AuthorityEffect: None.

use engine_types::execution_record::{ExecutionRecord, NOT_RETAINED};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const SUBTREE_RECEIPT_SCHEMA: &str = "omega.subtree_reuse_receipt.v1";
pub const CLAIM_LIMIT: &str = "A cache hit is reuse of a recorded output under equal keys, not a counterfactual claim about the edited run.";

/// A typed refusal from the cache.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CacheRefusal {
    pub code: &'static str,
    pub detail: String,
}

fn refuse(code: &'static str, detail: impl Into<String>) -> CacheRefusal {
    CacheRefusal {
        code,
        detail: detail.into(),
    }
}

impl std::fmt::Display for CacheRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for CacheRefusal {}

/// The three digests an entry is keyed by.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CacheKey {
    pub contract_digest: String,
    pub input_digest: String,
    pub binary_digest: String,
}

/// Why a record could not become an entry. Such a node can never be reused.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Uncacheable {
    /// The record has no declaration digest.
    NoContractDigest,
    /// The record names no executable digest (build `UNBOUND` without one).
    NoBinaryDigest,
    /// The replay material was not retained, so the output bytes are gone.
    NotRetained,
}

impl Uncacheable {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NoContractDigest => "NO_CONTRACT_DIGEST",
            Self::NoBinaryDigest => "NO_BINARY_DIGEST",
            Self::NotRetained => NOT_RETAINED,
        }
    }
}

/// The key of a record, or why it has none.
pub fn record_key(record: &ExecutionRecord) -> Result<CacheKey, Uncacheable> {
    if record.replay.retention == NOT_RETAINED {
        return Err(Uncacheable::NotRetained);
    }
    let contract_digest = record.declaration_digest.clone().ok_or(Uncacheable::NoContractDigest)?;
    let binary_digest = record.build.executable_sha256.clone().ok_or(Uncacheable::NoBinaryDigest)?;
    Ok(CacheKey {
        contract_digest,
        input_digest: record.input_sha256.clone(),
        binary_digest,
    })
}

/// Recorded outputs by key.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SubtreeCache {
    entries: BTreeMap<CacheKey, String>,
}

impl SubtreeCache {
    pub fn new() -> Self {
        Self::default()
    }

    /// Add a record. Two records under one key with different outputs are
    /// refused: equal keys must mean equal outputs, or the cache would pick
    /// one silently.
    pub fn insert(&mut self, record: &ExecutionRecord) -> Result<Option<Uncacheable>, CacheRefusal> {
        let key = match record_key(record) {
            Ok(key) => key,
            Err(reason) => return Ok(Some(reason)),
        };
        match self.entries.get(&key) {
            Some(existing) if *existing != record.output_sha256 => Err(refuse(
                "CACHE_KEY_CONFLICT",
                format!("{key:?}: recorded outputs {existing} and {}", record.output_sha256),
            )),
            Some(_) => Ok(None),
            None => {
                self.entries.insert(key, record.output_sha256.clone());
                Ok(None)
            }
        }
    }

    pub fn from_records<'a>(records: impl IntoIterator<Item = &'a ExecutionRecord>) -> Result<Self, CacheRefusal> {
        let mut cache = Self::new();
        for record in records {
            cache.insert(record)?;
        }
        Ok(cache)
    }

    pub fn get(&self, key: &CacheKey) -> Option<&str> {
        self.entries.get(key).map(String::as_str)
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// One node of a recorded run: a record and the indices of the earlier
/// nodes whose outputs it reads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunNode {
    pub record: ExecutionRecord,
    pub reads: Vec<usize>,
}

/// The proposed edit of one node: a new contract digest, a new input digest,
/// or both. An edit that changes neither is refused.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NodeEdit {
    pub node: usize,
    pub contract_digest: Option<String>,
    pub input_digest: Option<String>,
}

/// What happens to one node.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "action", rename_all = "SCREAMING_SNAKE_CASE")]
pub enum NodeAction {
    /// Recorded before the edited node on the same binary; not re-executed.
    Kept,
    /// Outside the edit's reach; its recorded output is reused under its key.
    Reused { output_sha256: String },
    /// The edited node itself.
    RerunEdited,
    /// Reads, directly or transitively, from the edited node; `via` is the
    /// first node it reads that re-runs.
    RerunUpstream { via: usize },
    /// Outside the edit's reach but no entry under its key.
    RerunCacheMiss,
    /// Its record could not become an entry.
    RerunUncacheable { reason: Uncacheable },
}

impl NodeAction {
    pub const fn reruns(&self) -> bool {
        !matches!(self, Self::Kept | Self::Reused { .. })
    }
}

/// The receipt kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum ReuseKind {
    /// At least one node after the edited node is reused.
    PartialReuse,
    /// The edited node feeds every later node: full re-run, reuse 0.
    FullRerun,
    /// The current binary is not the recorded one: every node re-runs.
    BinaryChanged,
    /// No node after the edited node is in the edit's reach, and none is
    /// reused either (every later node missed or was uncacheable, or there is
    /// no later node).
    NoReuse,
}

/// What a plan reports. Counts are exact integers.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SubtreeReuseReceipt {
    pub schema: String,
    pub kind: ReuseKind,
    pub summary: String,
    pub edited_node: usize,
    pub current_binary_digest: String,
    pub kept: u64,
    pub reused: u64,
    pub rerun: u64,
    pub nodes: Vec<NodeAction>,
    pub claim_limit: String,
}

fn validate(run: &[RunNode]) -> Result<(), CacheRefusal> {
    for (index, node) in run.iter().enumerate() {
        let mut seen = BTreeSet::new();
        for &read in &node.reads {
            if read >= index {
                return Err(refuse(
                    "RUN_NOT_TOPOLOGICAL",
                    format!("node {index} reads node {read}; a node reads only earlier nodes"),
                ));
            }
            if !seen.insert(read) {
                return Err(refuse("RUN_DUPLICATE_READ", format!("node {index} reads node {read} twice")));
            }
        }
    }
    Ok(())
}

/// Plan the re-run of `run` after `edit`, on the binary `current_binary`.
pub fn plan_edit(
    run: &[RunNode],
    cache: &SubtreeCache,
    edit: &NodeEdit,
    current_binary: &str,
) -> Result<SubtreeReuseReceipt, CacheRefusal> {
    validate(run)?;
    if edit.node >= run.len() {
        return Err(refuse("EDIT_NODE_UNKNOWN", format!("node {} of {}", edit.node, run.len())));
    }
    let edited = &run[edit.node].record;
    let contract_changed = edit
        .contract_digest
        .as_deref()
        .is_some_and(|d| Some(d) != edited.declaration_digest.as_deref());
    let input_changed = edit.input_digest.as_deref().is_some_and(|d| d != edited.input_sha256);
    if !contract_changed && !input_changed {
        return Err(refuse(
            "EDIT_EMPTY",
            format!("node {}: the edit changes neither the contract nor the input digest", edit.node),
        ));
    }
    if current_binary.is_empty() {
        return Err(refuse("BINARY_UNKNOWN", "the current binary digest is required"));
    }

    let binary_changed = run
        .iter()
        .any(|n| n.record.build.executable_sha256.as_deref() != Some(current_binary));

    let mut nodes = Vec::with_capacity(run.len());
    for (index, node) in run.iter().enumerate() {
        let action = if index == edit.node {
            NodeAction::RerunEdited
        } else if let Some(&via) = node.reads.iter().find(|&&r| r >= edit.node && nodes_rerun_by_edit(&nodes, r)) {
            NodeAction::RerunUpstream { via }
        } else if index < edit.node && !binary_changed {
            NodeAction::Kept
        } else {
            match record_key(&node.record) {
                Err(reason) => NodeAction::RerunUncacheable { reason },
                Ok(mut key) => {
                    key.binary_digest = current_binary.to_owned();
                    match cache.get(&key) {
                        Some(output) => NodeAction::Reused {
                            output_sha256: output.to_owned(),
                        },
                        None => NodeAction::RerunCacheMiss,
                    }
                }
            }
        };
        nodes.push(action);
    }

    let count = |f: fn(&NodeAction) -> bool| nodes.iter().filter(|a| f(a)).count() as u64;
    let kept = count(|a| matches!(a, NodeAction::Kept));
    let reused = count(|a| matches!(a, NodeAction::Reused { .. }));
    let rerun = count(NodeAction::reruns);
    let later = &nodes[edit.node + 1..];
    let feeds_every_later = !later.is_empty() && later.iter().all(|a| matches!(a, NodeAction::RerunUpstream { .. }));

    let (kind, summary) = if binary_changed {
        (ReuseKind::BinaryChanged, format!("binary changed: full re-run, reuse {reused}"))
    } else if feeds_every_later {
        (ReuseKind::FullRerun, "full re-run, reuse 0".to_owned())
    } else if reused > 0 {
        (ReuseKind::PartialReuse, format!("partial re-run, reuse {reused}"))
    } else {
        (ReuseKind::NoReuse, "re-run, reuse 0".to_owned())
    };

    Ok(SubtreeReuseReceipt {
        schema: SUBTREE_RECEIPT_SCHEMA.to_owned(),
        kind,
        summary,
        edited_node: edit.node,
        current_binary_digest: current_binary.to_owned(),
        kept,
        reused,
        rerun,
        nodes,
        claim_limit: CLAIM_LIMIT.to_owned(),
    })
}

/// Whether node `index` (already planned) re-runs because of the edit, as
/// opposed to a cache miss, which leaves its recorded output in force.
fn nodes_rerun_by_edit(planned: &[NodeAction], index: usize) -> bool {
    matches!(planned.get(index), Some(NodeAction::RerunEdited | NodeAction::RerunUpstream { .. }))
}
