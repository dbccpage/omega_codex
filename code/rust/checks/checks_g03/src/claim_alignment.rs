//! The optional `claim_alignment` field of a DAG node: whether someone has compared the
//! node's statement with what its recorded evidence establishes, and what they found.
//!
//! Compilation, receipt validity and executed checks do not settle this; a node can pass
//! every facet while its statement says something its Lean theorems do not. The field keeps
//! that comparison separately visible (external review of 2026-11-17, finding 2).
//!
//! Shape: `{"status": S, "reviewed": "YYYY-MM-DD", "note": "..."}` with S one of
//! `MATCHED` (statement compared with the recorded theorems and restated or found to agree),
//! `MISMATCH` (the statement says more than, or other than, the evidence; the note says
//! what) or `UNREVIEWED`. A node without the field is `UNREVIEWED`.

use crate::pyjson::{py_repr_list, J};

pub const MATCHED: &str = "MATCHED";
pub const MISMATCH: &str = "MISMATCH";
pub const UNREVIEWED: &str = "UNREVIEWED";
pub const ALLOWED: [&str; 3] = [MATCHED, MISMATCH, UNREVIEWED];
const KEYS: [&str; 3] = ["status", "reviewed", "note"];

fn is_date(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() == 10
        && b[4] == b'-'
        && b[7] == b'-'
        && b.iter().enumerate().all(|(i, c)| i == 4 || i == 7 || c.is_ascii_digit())
}

/// The node's alignment status: the declared one, or `UNREVIEWED` when the field is absent.
/// A malformed field reads as `UNREVIEWED` here; `problems` reports it.
pub fn status(node: &J) -> &str {
    node.get("claim_alignment")
        .and_then(|a| a.get("status"))
        .and_then(J::as_str)
        .filter(|s| ALLOWED.contains(s))
        .unwrap_or(UNREVIEWED)
}

/// Why the node's `claim_alignment` field is malformed (empty when it is absent or well formed).
pub fn problems(node: &J) -> Vec<String> {
    let Some(field) = node.get("claim_alignment") else {
        return Vec::new();
    };
    let nid = node.g("id").as_str().unwrap_or("?");
    let J::Obj(members) = field else {
        return vec![format!("{nid}: claim_alignment must be an object")];
    };
    let mut out = Vec::new();
    for (k, _) in members {
        if !KEYS.contains(&k.as_str()) {
            out.push(format!("{nid}: claim_alignment has unknown key {k:?}"));
        }
    }
    let st = match field.get("status").and_then(J::as_str) {
        Some(s) if ALLOWED.contains(&s) => s,
        _ => {
            out.push(format!(
                "{nid}: claim_alignment.status {} is not one of {}",
                field.g("status").repr(),
                py_repr_list(&ALLOWED)
            ));
            return out;
        }
    };
    if st != UNREVIEWED {
        match field.get("reviewed").and_then(J::as_str) {
            Some(d) if is_date(d) => {}
            _ => out.push(format!("{nid}: claim_alignment {st} needs a reviewed date YYYY-MM-DD")),
        }
        match field.get("note").and_then(J::as_str) {
            Some(n) if !n.trim().is_empty() => {}
            _ => out.push(format!("{nid}: claim_alignment {st} needs a note saying what was compared")),
        }
    }
    if st == MISMATCH && node.get("evidence_class").and_then(J::as_str) == Some("FORMALLY_CORRESPONDENT") {
        out.push(format!("{nid}: a FORMALLY_CORRESPONDENT node cannot have claim_alignment MISMATCH"));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn node(field: &str) -> J {
        J::parse(&format!("{{\"id\": \"DER-1\", \"bucket\": \"DERIVED\"{field}}}")).unwrap()
    }

    #[test]
    fn absent_is_unreviewed_and_clean() {
        let n = node("");
        assert_eq!(status(&n), UNREVIEWED);
        assert!(problems(&n).is_empty());
    }

    #[test]
    fn well_formed_values_pass() {
        for st in [MATCHED, MISMATCH] {
            let n = node(&format!(", \"claim_alignment\": {{\"status\": \"{st}\", \"reviewed\": \"2026-11-17\", \"note\": \"x\"}}"));
            assert_eq!(status(&n), st);
            assert!(problems(&n).is_empty(), "{:?}", problems(&n));
        }
        let n = node(", \"claim_alignment\": {\"status\": \"UNREVIEWED\"}");
        assert!(problems(&n).is_empty());
    }

    #[test]
    fn malformed_values_are_refused() {
        let bad = [
            ", \"claim_alignment\": \"MATCHED\"",
            ", \"claim_alignment\": {\"status\": \"OK\"}",
            ", \"claim_alignment\": {\"status\": \"MATCHED\", \"note\": \"x\"}",
            ", \"claim_alignment\": {\"status\": \"MISMATCH\", \"reviewed\": \"2026-11-17\"}",
            ", \"claim_alignment\": {\"status\": \"MISMATCH\", \"reviewed\": \"17-11-2026\", \"note\": \"x\"}",
            ", \"claim_alignment\": {\"status\": \"MATCHED\", \"reviewed\": \"2026-11-17\", \"note\": \"x\", \"by\": \"y\"}",
            ", \"evidence_class\": \"FORMALLY_CORRESPONDENT\", \"claim_alignment\": {\"status\": \"MISMATCH\", \"reviewed\": \"2026-11-17\", \"note\": \"x\"}",
        ];
        for b in bad {
            assert!(!problems(&node(b)).is_empty(), "accepted {b}");
        }
        assert_eq!(status(&node(", \"claim_alignment\": {\"status\": \"OK\"}")), UNREVIEWED);
    }
}
