//! Checks on the model's answer string. These read what the model wrote; a
//! DISCHARGED line is the model's own claim, never a verification.
//! AuthorityEffect: None.

use crate::mine::Witness;
use crate::turn::SECTIONS;
use prompt_civ::pharmacy::{detect, DetectionContext};
use serde_json::{json, Value};

/// Status the model declared for one obligation, read from its line under
/// `## Obligations`. MISSING when no line names the id.
fn declared(answer: &str, id: &str) -> (&'static str, Option<String>) {
    let section = answer
        .split("## Obligations")
        .nth(1)
        .map(|rest| rest.split("\n## ").next().unwrap_or(rest))
        .unwrap_or("");
    if let Some(line) = section.lines().find(|l| l.contains(id)) {
        let upper = line.to_ascii_uppercase();
        for status in ["DISCHARGED", "REFUSED", "OPEN"] {
            if upper.contains(status) {
                return (status, Some(line.trim().to_owned()));
            }
        }
        return ("UNREADABLE", Some(line.trim().to_owned()));
    }
    ("MISSING", None)
}

pub fn check(seed: &str, answer: &str, witnesses: &[Witness]) -> Value {
    let missing_sections: Vec<&str> = SECTIONS.iter().copied().filter(|s| !answer.contains(s)).collect();
    let mut residual = 0u64;
    let obligations: Vec<Value> = witnesses
        .iter()
        .map(|w| {
            let (status, line) = declared(answer, &w.anti_pattern);
            if !matches!(status, "DISCHARGED" | "REFUSED") {
                residual += w.weight;
            }
            json!({"anti_pattern": w.anti_pattern, "weight": w.weight, "declared": status, "line": line})
        })
        .collect();
    let context = DetectionContext { prompt: Some(seed.to_owned()), ..DetectionContext::default() };
    let report = detect(&json!({"answer": answer}), &context);
    json!({
        "sections": {"required": SECTIONS, "missing": missing_sections},
        "obligations": obligations,
        "declared_residual": {
            "value": residual,
            "reading": "Sum of weights of obligations the model left OPEN, MISSING or unreadable. It counts what the model declared; DISCHARGED is the model's claim and is not checked here."
        },
        "pharmacy": {
            "detectors_run": report.detectors_run,
            "findings": report.findings,
            "subject_digest": report.subject_digest,
            "scope": "prompt_civ::pharmacy over {\"answer\": <string>} with the seed as prompt context. A finding is evidence for a reader, not a verdict."
        },
        "authority_effect": "None",
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn declared_status_is_read_from_the_obligations_section() {
        let a = "## Answer\nx\n## Obligations\n- AP_PROMPT_003: REFUSED, no budget\n- AP_PROMPT_009: discharged\n## Not established\nnone";
        assert_eq!(declared(a, "AP_PROMPT_003").0, "REFUSED");
        assert_eq!(declared(a, "AP_PROMPT_009").0, "DISCHARGED");
        assert_eq!(declared(a, "AP_PROMPT_001").0, "MISSING");
        assert_eq!(declared("## Answer\nAP_PROMPT_003 OPEN", "AP_PROMPT_003").0, "MISSING");
    }
}
