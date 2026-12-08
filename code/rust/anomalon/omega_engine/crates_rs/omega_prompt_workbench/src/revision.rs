//! A deliberately narrow, deterministic candidate. It is a proposal, not a quality verdict.
use crate::util::sha256_hex;
use omega_prompt_civilization::forge::PromptMutationEngineV1;
use omega_prompt_civilization::record::ProtectedSpanV1;
use serde::{Deserialize, Serialize};

const SUPPORTED: &str = "explain how to compare two research papers making conflicting claims. identify their assumptions, the evidence for each claim, and what additional observation could distinguish them. use plain language and flag uncertainty.";
const ADDITION: &str = "\n\nSuggested procedure details:\n- Explain how to identify each claim and its supporting passage, and align definitions and scope.\n- Compare assumptions, methods and evidence; distinguish a direct conflict from differences in scope or an unresolved disagreement.\n- For each unresolved disagreement, suggest an observation that could distinguish the claims and explain why. Separate evidence from inference and list missing evidence.\n- If papers are supplied, cite locations in them; do not invent papers, passages or citations. If they are not supplied, explain the procedure without pretending to have compared them.";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Evidence {
    pub text: String,
    pub start_byte: usize,
    pub end_byte: usize,
    pub rationale: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Revision {
    pub schema: String,
    pub status: String,
    pub text: String,
    pub sha256: String,
    pub seed_sha256: String,
    pub parent_node_id: String,
    pub candidate_node_id: String,
    pub evidence: Vec<Evidence>,
    pub changes: Vec<String>,
    pub limitation: String,
}

/// Only this fully recognized procedure request is supported. Additional instructions,
/// quoted papers, negations and other variants fall back without a proposed revision.
pub fn research_procedure(
    seed: &str,
    parent_node_id: &str,
    candidate_node_id: &str,
) -> Option<Revision> {
    let normalized = seed
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_ascii_lowercase();
    if normalized != SUPPORTED {
        return None;
    }
    let anchors = [
        (
            "explain how to compare two research papers making conflicting claims",
            "Retains the request for a comparison procedure.",
        ),
        ("assumptions", "Proposes comparing assumptions and methods."),
        (
            "evidence for each claim",
            "Proposes tracing evidence to supplied passages.",
        ),
        (
            "observation could distinguish them",
            "Expands the requested distinguishing observation.",
        ),
        (
            "plain language and flag uncertainty",
            "Preserves the requested style and uncertainty.",
        ),
    ];
    let mut evidence = Vec::new();
    for (needle, rationale) in anchors {
        let pattern = format!("(?i){}", needle.split(' ').map(regex::escape).collect::<Vec<_>>().join(r"\s+"));
        let found = regex::Regex::new(&pattern).ok()?.find(seed)?;
        let start = found.start();
        let end = found.end();
        evidence.push(Evidence {
            text: seed.get(start..end)?.to_owned(),
            start_byte: start,
            end_byte: end,
            rationale: rationale.to_owned(),
        });
    }
    let protected = [ProtectedSpanV1 {
        name: "original seed".into(),
        start_byte: 0,
        end_byte: seed.len(),
    }];
    let bytes = PromptMutationEngineV1::apply_mutation(
        seed.as_bytes(),
        &protected,
        seed.len(),
        seed.len(),
        ADDITION.as_bytes(),
    )
    .ok()?;
    let text = String::from_utf8(bytes).ok()?;
    Some(Revision {
        schema: "omega.pfp.workbench-revision.v1".into(), status: "proposed".into(),
        sha256: sha256_hex(text.as_bytes()), seed_sha256: sha256_hex(seed.as_bytes()), text,
        parent_node_id: parent_node_id.into(), candidate_node_id: candidate_node_id.into(), evidence,
        changes: vec!["Adds a claim-by-claim comparison procedure.".into(), "Distinguishes disagreement from differences in scope.".into(), "Requests source locations only when papers are supplied and identifies missing evidence.".into()],
        limitation: "This fixed proposal supports only the demonstrated research-procedure seed, ignoring case and whitespace. Semantic improvement and task success have not been measured. Review the additions before use.".into(),
    })
}
