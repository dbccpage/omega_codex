//! Vacuum mark, rule-name admission guard, and a deterministic replay of
//! inscription events.
//!
//! Port of `code/python/src/wdp/genesis_bridges/vacuum_inscription.py`
//! (omega_codex 7871113). No legacy code reused: anomalon cdbd787a9f
//! `omega_wdp/src/genesis_construction.rs` also starts from a literal `<>` but
//! replays typed regimes, which this module does not model.
//!
//! What is checked: an admission guard compares a proposal's rule name with a
//! declared set; replay appends inscription values to the mark `<>` and refuses
//! on a `Refuse` event. Differences from the Python:
//! - Events are a typed enum. The Python treats any unknown `op` string as an
//!   idle step; here an unknown operation cannot be written.
//! - The Python also returned `history_digest = sha256(final_mark)`. It is a
//!   function of `final_mark` alone and no hashing crate is available, so it is
//!   dropped; compare `final_mark` instead.
//! - The Python docstring states an append-fold law. Nothing here checks it, and
//!   with a defaulted value (the absolute event index) a split replay would give
//!   different marks, so the law is not claimed.
//! - `ProposalAdmissionGuard::new(Some(&[]))` admits nothing. The Python
//!   replaced an empty rule list with the three default rules.

use std::collections::BTreeSet;

use super::core::{refuse, Outcome, RefusalCode};

/// The vacuum mark.
pub const VACUUM_MARK: &str = "<>";

/// One replay event.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum ReplayEvent {
    /// Append `:val` to the mark; `None` appends the event's index, as in Python.
    Inscribe(Option<String>),
    /// Stop the replay with a `NoRule` refusal.
    Refuse,
    /// No change to the mark.
    #[default]
    Idle,
}

/// The vacuum configuration: mark `<>`, empty carrier, no events.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VacuumState {
    pub mark: String,
    pub carrier_size: usize,
    pub admitted_events: Vec<ReplayEvent>,
}

impl Default for VacuumState {
    fn default() -> Self {
        Self {
            mark: VACUUM_MARK.to_string(),
            carrier_size: 0,
            admitted_events: Vec::new(),
        }
    }
}

/// Result of [`deterministic_replay`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayState {
    pub final_mark: String,
    /// Number of events read, idle events included.
    pub event_count: usize,
}

/// A proposal: an optional rule name and the event it carries.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Proposal {
    pub rule: Option<String>,
    pub event: ReplayEvent,
}

/// Admits a proposal exactly when its rule name is non-empty and in the declared set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProposalAdmissionGuard {
    allowed_rules: BTreeSet<String>,
}

/// Rules used when no list is given.
pub const DEFAULT_RULES: [&str; 3] = ["RULE_INSCRIBE", "RULE_EXTEND", "RULE_REPAIR"];

impl ProposalAdmissionGuard {
    /// `None` gives [`DEFAULT_RULES`]; `Some(list)` admits exactly that list.
    pub fn new(allowed_rules: Option<&[&str]>) -> Self {
        let rules = allowed_rules.unwrap_or(&DEFAULT_RULES);
        Self {
            allowed_rules: rules.iter().map(|r| r.to_string()).collect(),
        }
    }

    pub fn allowed_rules(&self) -> &BTreeSet<String> {
        &self.allowed_rules
    }

    /// Exact, case- and whitespace-sensitive string membership. A missing or
    /// empty rule is refused even if `""` was declared, as in Python.
    pub fn evaluate_proposal<'a>(&self, proposal: &'a Proposal) -> Outcome<&'a Proposal> {
        match proposal.rule.as_deref() {
            Some(rule) if !rule.is_empty() && self.allowed_rules.contains(rule) => Ok(proposal),
            other => refuse(
                RefusalCode::NoRule,
                format!("Proposal rule '{}' is not admitted", other.unwrap_or("None")),
            ),
        }
    }
}

/// Replays `events` from the vacuum mark.
pub fn deterministic_replay(events: &[ReplayEvent]) -> Outcome<ReplayState> {
    let mut mark = VACUUM_MARK.to_string();
    for (idx, event) in events.iter().enumerate() {
        match event {
            ReplayEvent::Inscribe(val) => {
                mark.push(':');
                match val {
                    Some(v) => mark.push_str(v),
                    None => mark.push_str(&idx.to_string()),
                }
            }
            ReplayEvent::Refuse => {
                return refuse(
                    RefusalCode::NoRule,
                    format!("Refusal encountered during replay at step {idx}"),
                )
            }
            ReplayEvent::Idle => {}
        }
    }
    Ok(ReplayState {
        final_mark: mark,
        event_count: events.len(),
    })
}
