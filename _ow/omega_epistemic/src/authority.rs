//! The authority discipline, recovered from the historical estate and
//! enforced structurally.
//!
//! * `Diagnostic` floats carry no ordering: they cannot be compared into an
//!   acceptance decision by accident, and `try_promote_diagnostic` is the
//!   explicit, always-refusing boundary.
//! * `ExactVerdict` values are produced only by exact discrete arithmetic
//!   (brute-force SAT, F2 Gaussian elimination, exhaustive finite checks).
//! * `Ledger::accept` takes an `ExactVerdict` only; every proposed,
//!   evaluated, rejected, pruned and accepted candidate is recorded.

use crate::rng::digest_str;

/// A floating-point diagnostic value. Deliberately unordered.
#[derive(Clone, Copy, Debug)]
pub struct Diagnostic {
    value: f64,
    note: &'static str,
}

impl Diagnostic {
    pub fn new(value: f64, note: &'static str) -> Self {
        Diagnostic { value, note }
    }

    pub fn value(&self) -> f64 {
        self.value
    }

    pub fn note(&self) -> &'static str {
        self.note
    }
}

/// Verdicts established by exact discrete arithmetic.
#[derive(Clone, Debug, PartialEq)]
pub enum ExactVerdict {
    /// SAT instance satisfiable with the exhibited assignment.
    SatSatisfied { assignment: Vec<bool> },
    /// SAT instance unsatisfiable; the listed clauses are a verified
    /// unsatisfiable core.
    SatUnsat { core: Vec<usize> },
    /// Affine F2 system consistent with the exhibited solution.
    F2Satisfied { solution: Vec<bool> },
    /// Affine F2 system inconsistent; the listed equation indices XOR to
    /// the contradiction 0 = 1.
    F2Inconsistent { certificate: Vec<usize> },
    /// A global section (joint assignment) exists.
    GlobalSectionExists { assignment: Vec<bool> },
    /// No global section; the listed contexts have pairwise solutions but
    /// no joint one (verified exhaustively).
    NoGlobalSection { witness_contexts: Vec<usize> },
    /// A finite check passed by exhaustive enumeration (count of cases).
    DiscreteExhaustive { cases: u64 },
    /// A bitwise-exact zero residual (dyadic arithmetic).
    ExactZero { what: &'static str },
    /// Closed-walk sign parity was unchanged for every enumerated vertex gauge.
    CycleSignInvariant { parity: u8, gauges: u64 },
    /// A block-spin step erased a protected cycle of this fine parity.
    CycleSignErased { fine_parity: u8 },
    /// Edge-signing orbits under vertex gauge, accepted only when both counts agree.
    SignSectorOrbits { orbits: u64, group_order: u64 },
}

impl ExactVerdict {
    pub fn describe(&self) -> String {
        match self {
            ExactVerdict::SatSatisfied { assignment } => format!(
                "SAT satisfied: assignment {:?}",
                assignment.iter().map(|&b| if b { 1 } else { 0 }).collect::<Vec<_>>()
            ),
            ExactVerdict::SatUnsat { core } => {
                format!("SAT unsatisfiable: verified core clause indices {:?}", core)
            }
            ExactVerdict::F2Satisfied { solution } => format!(
                "F2 affine system consistent: solution {:?}",
                solution.iter().map(|&b| if b { 1 } else { 0 }).collect::<Vec<_>>()
            ),
            ExactVerdict::F2Inconsistent { certificate } => format!(
                "F2 affine system inconsistent: equations {:?} XOR to 0 = 1",
                certificate
            ),
            ExactVerdict::GlobalSectionExists { assignment } => format!(
                "global section exists: {:?}",
                assignment.iter().map(|&b| if b { 1 } else { 0 }).collect::<Vec<_>>()
            ),
            ExactVerdict::NoGlobalSection { witness_contexts } => format!(
                "no global section over contexts {:?} (local sections exist)",
                witness_contexts
            ),
            ExactVerdict::DiscreteExhaustive { cases } => {
                format!("discrete exhaustive check passed over {} cases", cases)
            }
            ExactVerdict::ExactZero { what } => {
                format!("bitwise-exact zero residual: {}", what)
            }
            ExactVerdict::CycleSignInvariant { parity, gauges } => {
                format!("cycle sign parity {parity} is invariant across {gauges} gauges")
            }
            ExactVerdict::CycleSignErased { fine_parity } => {
                format!("block-spin erased a cycle of fine parity {fine_parity}")
            }
            ExactVerdict::SignSectorOrbits { orbits, group_order } => format!(
                "edge-signing gauge orbits: {orbits} orbits, group order {group_order}"
            ),
        }
    }
}

/// The refusal boundary: diagnostics never become verdicts.
pub fn try_promote_diagnostic(_d: &Diagnostic) -> Result<ExactVerdict, &'static str> {
    Err("refused: diagnostic values cannot be promoted to exact verdicts")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EventKind {
    Proposed,
    Evaluated,
    Rejected,
    Pruned,
    AcceptedExact,
    Obligation,
    Diagnostic,
    Refusal,
}

impl EventKind {
    fn tag(&self) -> &'static str {
        match self {
            EventKind::Proposed => "proposed",
            EventKind::Evaluated => "evaluated",
            EventKind::Rejected => "rejected",
            EventKind::Pruned => "pruned",
            EventKind::AcceptedExact => "accepted-exact",
            EventKind::Obligation => "obligation",
            EventKind::Diagnostic => "diagnostic",
            EventKind::Refusal => "refusal",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Entry {
    pub seq: u64,
    pub kind: EventKind,
    pub subject: String,
    pub detail: String,
}

/// The investigation ledger: every candidate accounted for.
#[derive(Clone, Debug, Default)]
pub struct Ledger {
    entries: Vec<Entry>,
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

impl Ledger {
    pub fn new() -> Self {
        Ledger { entries: Vec::new() }
    }

    fn push(&mut self, kind: EventKind, subject: &str, detail: &str) {
        let seq = self.entries.len() as u64 + 1;
        self.entries.push(Entry {
            seq,
            kind,
            subject: subject.to_string(),
            detail: detail.to_string(),
        });
    }

    pub fn propose(&mut self, subject: &str, detail: &str) {
        self.push(EventKind::Proposed, subject, detail);
    }

    pub fn evaluate(&mut self, subject: &str, detail: &str) {
        self.push(EventKind::Evaluated, subject, detail);
    }

    pub fn reject(&mut self, subject: &str, detail: &str) {
        self.push(EventKind::Rejected, subject, detail);
    }

    pub fn prune(&mut self, subject: &str, detail: &str) {
        self.push(EventKind::Pruned, subject, detail);
    }

    pub fn obligation(&mut self, subject: &str, detail: &str) {
        self.push(EventKind::Obligation, subject, detail);
    }

    pub fn diagnostic(&mut self, subject: &str, d: &Diagnostic) {
        self.push(
            EventKind::Diagnostic,
            subject,
            &format!("{:.6} [{}] (diagnostic; not a verdict)", d.value(), d.note()),
        );
    }

    /// Record an explicit refusal (authority boundary, coarse-graining
    /// refusal, zero-evidence refusal, ...).
    pub fn refusal(&mut self, subject: &str, detail: &str) {
        self.push(EventKind::Refusal, subject, detail);
    }

    /// Accept a result. Only exact verdicts can be accepted.
    pub fn accept(&mut self, verdict: &ExactVerdict, subject: &str) {
        self.push(EventKind::AcceptedExact, subject, &verdict.describe());
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }

    /// Serialize to JSONL (one entry per line).
    pub fn to_jsonl(&self) -> String {
        let mut out = String::new();
        for e in &self.entries {
            out.push_str(&format!(
                "{{\"seq\":{},\"event\":\"{}\",\"subject\":\"{}\",\"detail\":\"{}\"}}\n",
                e.seq,
                e.kind.tag(),
                json_escape(&e.subject),
                json_escape(&e.detail)
            ));
        }
        out
    }

    /// Determinism digest of the receipt stream.
    pub fn digest(&self) -> u64 {
        digest_str(&self.to_jsonl())
    }

    /// Accounting invariant: every proposed candidate is evaluated,
    /// rejected, pruned or accepted. Returns the number of proposals that
    /// were never evaluated and never resolved.
    pub fn unaccounted_proposals(&self) -> u64 {
        use std::collections::HashMap;
        let mut state: HashMap<String, u8> = HashMap::new();
        for e in &self.entries {
            let s = state.entry(e.subject.clone()).or_insert(0);
            match e.kind {
                EventKind::Proposed => *s = 1,
                EventKind::Evaluated => *s = 2,
                EventKind::Rejected | EventKind::Pruned | EventKind::AcceptedExact => *s = 3,
                _ => {}
            }
        }
        state.values().filter(|&&v| v == 1).count() as u64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diagnostics_cannot_be_promoted() {
        let d = Diagnostic::new(0.99, "confidence");
        assert!(try_promote_diagnostic(&d).is_err());
    }

    #[test]
    fn accept_requires_exact_verdict() {
        let mut l = Ledger::new();
        l.propose("candidate-1", "triangle argument 1");
        l.accept(
            &ExactVerdict::SatUnsat { core: vec![0, 1, 2] },
            "triangle argument set",
        );
        assert!(l.to_jsonl().contains("accepted-exact"));
        assert!(l.to_jsonl().contains("SAT unsatisfiable"));
    }

    #[test]
    fn accounting_invariant_detects_dangling_proposals() {
        let mut l = Ledger::new();
        l.propose("a", "dangling");
        assert_eq!(l.unaccounted_proposals(), 1);
        l.evaluate("a", "ok");
        assert_eq!(l.unaccounted_proposals(), 0);
        l.reject("a", "dominated");
        assert_eq!(l.unaccounted_proposals(), 0);
    }

    #[test]
    fn ledger_digest_is_deterministic() {
        let mut a = Ledger::new();
        let mut b = Ledger::new();
        a.propose("x", "1");
        b.propose("x", "1");
        assert_eq!(a.digest(), b.digest());
    }
}
