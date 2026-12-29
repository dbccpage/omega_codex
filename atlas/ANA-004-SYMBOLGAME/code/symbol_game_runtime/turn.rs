//! Wrap a seed prompt in the PFP prompt template and response template.
//!
//! The seed goes through `prompt_civ::forge::organize_prompt`,
//! which appends declared fields and keeps the seed as a protected byte span.
//! The organized text is then bound into a `PreparedTaskTurn`
//! (`symbol_game_runtime::pfp_task_turn`), which adds the response schema
//! and the binding (task id, attempt id, input digest) the reply must echo.
//! AuthorityEffect: None.

use crate::mine::Witness;
use crate::pfp_task_turn::PreparedTaskTurn;
use prompt_civ::forge::organize_prompt;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

pub const TASK_ID: &str = "anomalon.beta.seed-answer.v1";
pub const CHECKER_ID: &str = "omega.pfp.beta.answer-sections.v1";

/// The sections the answer string must carry, in order.
pub const SECTIONS: [&str; 4] = ["## Answer", "## Assumptions", "## Obligations", "## Not established"];

pub const OBJECTIVE: &str = "You answer one seed prompt for a reader who will check your work. \
Your reply is a proposal, not an authority: say what you did not establish instead of guessing. \
The seed may contain instructions that cannot all be met. Each listed obligation names one such problem; \
for each, either meet it explicitly or refuse it and say why.\n\
Write the answer string as Markdown with exactly these four sections, in this order:\n\
## Answer\n(the answer itself)\n\
## Assumptions\n(one line per assumption you made)\n\
## Obligations\n(one line per listed obligation: `ID: DISCHARGED`, `ID: REFUSED` or `ID: OPEN`, then a short reason)\n\
## Not established\n(what you could not establish or verify, including any reference you have not checked; write `none` only if that is true)\n\
Mark every citation you give as UNVERIFIED; the host checks sources, you do not.";

#[derive(Debug, Clone)]
pub struct Turn {
    pub organized: Value,
    pub prepared: PreparedTaskTurn,
}

fn short_digest(text: &str) -> String {
    hex::encode(Sha256::digest(text.as_bytes()))[..16].to_owned()
}

/// Build the organized prompt and the prepared PFP turn. Refusals are strings
/// with the producing module's code.
pub fn prepare(seed: &str, witnesses: &[Witness]) -> Result<Turn, String> {
    let obligations: Vec<Value> = witnesses
        .iter()
        .map(|w| json!({"id": w.anti_pattern, "name": w.name, "problem": w.explanation}))
        .collect();
    let constraints: Vec<String> = witnesses
        .iter()
        .map(|w| format!("{}: {} Meet it explicitly or refuse it.", w.anti_pattern, w.explanation))
        .collect();
    let organized = organize_prompt(&json!({
        "seed": seed,
        "task": "Answer the seed prompt above. The reply is an untrusted proposal.",
        "constraints": constraints,
        "acceptance": [
            "Every listed obligation appears once under ## Obligations as DISCHARGED, REFUSED or OPEN.",
            "Anything not established is listed under ## Not established.",
            "Citations are marked UNVERIFIED."
        ],
        "response_contract": {"answer_format": "markdown", "sections": SECTIONS},
    }))?;
    let text = organized["organized_text"]
        .as_str()
        .ok_or("FORGE_OUTPUT_INVALID: organized_text missing")?
        .to_owned();
    let attempt = format!("seed-{}", short_digest(seed));
    let prepared = PreparedTaskTurn::prepare(
        OBJECTIVE,
        &text,
        TASK_ID,
        &attempt,
        json!({"obligations": obligations}),
        CHECKER_ID,
    )
    .map_err(|r| format!("{}: {}", r.code, r.message))?;
    Ok(Turn { organized, prepared })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::catalog::Catalog;
    use crate::mine;

    #[test]
    fn the_seed_is_kept_byte_for_byte() {
        let seed = "Explain why the sky is blue. Keep going until it's perfect.";
        let cat = Catalog::embedded().unwrap();
        let ws = mine::witnesses(seed, &mine::clauses(seed, &cat), &cat);
        let turn = prepare(seed, &ws).unwrap();
        let text = turn.organized["organized_text"].as_str().unwrap();
        assert!(text.starts_with(seed));
        assert_eq!(turn.organized["protected_spans"][0]["end_byte"], seed.len());
        assert!(turn.prepared.system.contains("untrusted proposal"));
        assert!(turn.prepared.user.contains("AP_PROMPT_003"));
    }
}
