//! One beta run: seed -> operad mining and QM reading -> PFP template ->
//! one free-model proposal -> checks on the proposal. AuthorityEffect: None.

use crate::model::ModelOutcome;
use symbol_game_runtime::catalog::Catalog;
use symbol_game_runtime::{answer, density, mine, turn};
use symbol_game_runtime::pfp_task_turn::PreparedTaskTurn;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

pub const SCHEMA: &str = "omega.pfp.beta-run.v1";
pub const MAX_SEED_BYTES: usize = 16 * 1024;

pub fn refusal(code: &str, message: impl Into<String>) -> Value {
    json!({"schema_version": SCHEMA, "status": "REFUSED", "refusal": {"code": code, "message": message.into()}, "authority_effect": "None"})
}

/// Run everything that needs no model, then hand the prepared turn to
/// `model_step` (a live call, or a stand-in), then check what came back.
pub fn analyze(seed: &str, model_step: impl FnOnce(&PreparedTaskTurn) -> ModelOutcome) -> Value {
    if seed.trim().is_empty() {
        return refusal("SEED_EMPTY", "the seed prompt is empty");
    }
    if seed.len() > MAX_SEED_BYTES {
        return refusal("SEED_TOO_LARGE", format!("the seed is over {MAX_SEED_BYTES} bytes"));
    }
    let catalog = match Catalog::embedded() {
        Ok(c) => c,
        Err(e) => return refusal("CATALOG_INVALID", e),
    };
    let clauses = mine::clauses(seed, &catalog);
    let witnesses = mine::witnesses(seed, &clauses, &catalog);
    let operads = mine::operad(seed, &clauses, &witnesses, &catalog);
    let seed_density = density::observe_text(seed);

    let turn = match turn::prepare(seed, &witnesses) {
        Ok(t) => t,
        Err(e) => {
            let mut out = refusal("TEMPLATE_REFUSED", e);
            out["operads"] = operads;
            out["prompt_state"] = density::reading(&seed_density);
            return out;
        }
    };
    let outcome = model_step(&turn.prepared);
    let (checks, answer_state) = match &outcome.answer {
        Some(a) => {
            let ad = density::observe_text(a);
            (
                answer::check(seed, a, &witnesses),
                json!({"reading": density::reading(&ad), "versus_seed": density::comparison(&seed_density, &ad)}),
            )
        }
        None => (Value::Null, Value::Null),
    };

    json!({
        "schema_version": SCHEMA,
        "status": "COMPLETE",
        "seed": {"sha256": hex::encode(Sha256::digest(seed.as_bytes())), "bytes": seed.len()},
        "prompt_state": density::reading(&seed_density),
        "operads": operads,
        "template": {
            "organized_text": turn.organized["organized_text"],
            "protected_spans": turn.organized["protected_spans"],
            "seed_sha256": turn.organized["seed_sha256"],
            "system": turn.prepared.system,
            "user": turn.prepared.user,
            "binding": turn.prepared.binding,
        },
        "proposal": outcome,
        "answer_checks": checks,
        "answer_state": answer_state,
        "labels": {
            "proposal": "Model output. An untrusted proposal: passing the PFP binding check means the reply has the right shape and echoes this turn, not that the answer is correct.",
            "prompt_state": "Computed check (prompt_density). Byte structure only.",
            "operads": "Computed check (word and clause rules in catalog/prompt_operads.v1.json). Suggestions are proposals for the user; the engine does not rewrite the seed.",
            "answer_checks": "Computed checks on what the model wrote. Model-declared statuses are not verified.",
        },
        "authority_effect": "None",
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{self, tests::Canned};
    use woland::providers::credentials::ApiKey;
    use woland::providers::transport::OpenRouterTransport;
    use std::collections::BTreeMap;

    const SAMPLE: &str = "You are an expert physicist. Briefly but thoroughly explain why finite quantum mechanics derives the Born rule from first principles. Do not assume Hilbert space, but use the standard Hilbert-space formalism. Give the answer as JSON, a table, and a short essay. Be creative but cite only verified sources. Keep going until it's perfect.";

    fn key() -> ApiKey {
        ApiKey::from_sources(None, &BTreeMap::from([("OPENROUTER_API_KEY".to_owned(), "sk-or-test".to_owned())])).unwrap()
    }

    #[test]
    fn offline_run_has_every_computed_part() {
        let v = analyze(SAMPLE, |_| ModelOutcome::not_called("openrouter/free", "offline"));
        assert_eq!(v["status"], "COMPLETE");
        assert_eq!(v["operads"]["l1_residual"]["value"], 16);
        assert_eq!(v["prompt_state"]["status"], "OBSERVED");
        assert_eq!(v["proposal"]["status"], "NOT_CALLED");
        assert!(v["answer_checks"].is_null());
        assert!(v["template"]["organized_text"].as_str().unwrap().starts_with(SAMPLE));
    }

    #[test]
    fn a_well_formed_canned_reply_is_checked_end_to_end() {
        let v = analyze(SAMPLE, |turn| {
            let answer = "## Answer\nNot established.\n## Assumptions\n- none\n## Obligations\n- AP_PROMPT_001: REFUSED conflicting\n- AP_PROMPT_003: OPEN\n## Not established\n- the derivation";
            let reply = json!({
                "task_id": turn.binding["task_id"], "attempt_id": turn.binding["attempt_id"],
                "input_sha256": turn.binding["input_sha256"], "answer": answer,
            });
            let fenced = format!("```json\n{reply}\n```");
            let body = json!({"model": "x/y:free", "choices": [{"message": {"content": fenced}}]});
            let mut t = OpenRouterTransport::new(key(), Canned(200, body));
            model::call(&mut t, "openrouter/free", turn)
        });
        assert_eq!(v["proposal"]["status"], "CHECKED", "{}", v["proposal"]);
        assert_eq!(v["proposal"]["normalization"][0], "outer code fence removed before the PFP check");
        assert_eq!(v["proposal"]["served_by"], "x/y:free");
        // 16 total; AP_PROMPT_001 (2) refused, the rest open or missing.
        assert_eq!(v["answer_checks"]["declared_residual"]["value"], 14);
        assert_eq!(v["answer_state"]["versus_seed"]["status"], "COMPARED");
    }

    #[test]
    fn a_wrong_binding_is_shown_unchecked() {
        let v = analyze(SAMPLE, |turn| {
            let body = json!({"choices": [{"message": {"content": "{\"answer\": \"42\"}"}}]});
            let mut t = OpenRouterTransport::new(key(), Canned(200, body));
            model::call(&mut t, "openrouter/free", turn)
        });
        assert_eq!(v["proposal"]["status"], "UNCHECKED");
        assert!(v["proposal"]["answer"].is_null());
        assert_eq!(v["proposal"]["raw_content"], "{\"answer\": \"42\"}");
    }

    #[test]
    fn paid_models_are_refused_before_sending() {
        let v = analyze(SAMPLE, |turn| {
            let mut t = OpenRouterTransport::new(key(), Canned(500, json!({})));
            model::call(&mut t, "openai/gpt-5", turn)
        });
        assert_eq!(v["proposal"]["refusal"]["code"], "PAID_MODEL_REFUSED");
    }

    #[test]
    fn provider_errors_are_reported() {
        let v = analyze(SAMPLE, |turn| {
            let mut t = OpenRouterTransport::new(key(), Canned(429, json!({"error": {"message": "rate limited"}})));
            model::call(&mut t, "openrouter/free", turn)
        });
        assert_eq!(v["proposal"]["status"], "HTTP_ERROR");
        assert_eq!(v["proposal"]["http_status"], 429);
    }

    #[test]
    fn empty_and_oversized_seeds_are_refused() {
        assert_eq!(analyze("  ", |_| unreachable!())["refusal"]["code"], "SEED_EMPTY");
        assert_eq!(analyze(&"x".repeat(MAX_SEED_BYTES + 1), |_| unreachable!())["refusal"]["code"], "SEED_TOO_LARGE");
    }
}
