//! Closed eight-letter tape attached to a mined letter fixture.
//!
//! Alphabet glyph set: E, R, C, I, Λ, D, M, T.
//! `machine.py` stores the word Lambda and accepts Λ as an alias.
//! This crate stores the glyph Λ and does not edit that file.
//! The string CP is refused before a tape id is made.
//! Stage lists, seats, literary energies, and gate ids are not letters.

use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};

pub const AUTHORITY_EFFECT: &str = "None";

const PERIMETER: &[&str] = &[
    "Intake",
    "Local declarations",
    "Proposed change",
    "Independent check",
    "Guard review",
    "Continuation",
    "Close",
];

const V001_STAGES: &[&str] = &[
    "INTAKE",
    "PROPOSE",
    "CHECK",
    "CRITIQUE",
    "INTEGRATE",
    "MINE",
    "SEAL",
];

const SEVEN_ACT: &[&str] = &[
    "Act I",
    "Act II",
    "Act III",
    "Act IV",
    "Act V",
    "Act VI",
    "Act VII",
    "II",
    "III",
    "IV",
    "V",
    "VI",
    "VII",
    "Patriarchs' Ponds",
    "Griboedov Cache",
    "Stravinsky Clinic",
    "Variety Theatre",
    "Apt 50 Nine-Dot Break",
    "Satan's Great Ball",
    "Satan's Gate",
];

const PORT_ACTS: &[&str] = &[
    "intake",
    "retinue_debate",
    "carrier_measurement",
    "gauge_break",
    "gluing_audit",
    "compost",
    "terminal_gate",
];

const SEATS: &[&str] = &[
    "Construct",
    "Discriminate",
    "Check",
    "Critique",
    "Integrate",
];

const ENERGIES: &[&str] = &[
    "E_terminal",
    "E_nocebo",
    "E_surprise",
    "E_muscle",
    "E_syntax",
    "E_falsifier",
];

const CAST: &[&str] = &[
    "Woland",
    "Koroviev",
    "Fagotto",
    "Koroviev/Fagotto",
    "Behemoth",
    "Begemot",
    "Behemoth/Begemot",
    "Azazello",
    "Hella",
    "Abadonna",
];

const COLOURS: &[&str] = &[
    "Audit",
    "Code",
    "Contract",
    "Diagram",
    "Ledger",
    "Paper",
    "Post",
    "Proof",
    "Receipt",
    "State",
    "Prompt",
    "Claim",
];

const SCHEDULER_LABELS: &[&str] = &[
    "OEARS",
    "Teamwork",
    "WF_RESEARCH_PFP",
    "7-act",
    "8-stage",
    "11-stage",
    "oears_rip_papers",
    "oears_code",
    "wf_research_pfp_packets",
    "teamwork_panel",
];

const UNMATCHED_NAMES: &[&str] = &[
    "kernelCertified",
    "DispatchedInFlight",
    "CRYSTALLIZED",
    "Reserved",
    "DIVERGENT_PROPOSER",
    "STRUCTURAL_CRITIC",
];

const RECORDED_OPERADS: &[(&str, &[&str])] = &[
    (
        "op_a755e66d44ad9dbb8302fab5161865f7262b671f6055e2d37eaead3ea241a18e",
        &["PROPOSE"],
    ),
    (
        "op_7b56f58e6743300c26d146e07aa6146a2fcd86c0c0670e7730bd64c7b68733b9",
        &["PROPOSE"],
    ),
    (
        "op_97f2f4a6ee01dd786c7ea39c686b3043efd36dfb513b732e8cd3356c50cad546",
        &["PROPOSE", "CHECK"],
    ),
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Letter {
    pub input: String,
    pub glyph: String,
    pub python_token: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MinedTape {
    pub tape_id: String,
    pub glyphs: Vec<String>,
    pub letters: Vec<Letter>,
}

pub fn mine(tokens: &[&str]) -> Result<MinedTape, String> {
    if tokens.iter().any(|token| *token == "CP") {
        return Err("MOTIF_CP_BEFORE_MINING operad_id_emitted=false".to_string());
    }
    if tokens.is_empty() {
        return Err("EMPTY_TAPE operad_id_emitted=false".to_string());
    }
    let mut letters = Vec::with_capacity(tokens.len());
    for token in tokens {
        letters.push(accept(token)?);
    }
    let glyphs: Vec<String> = letters.iter().map(|letter| letter.glyph.clone()).collect();
    let tape_id = tape_digest(&glyphs);
    Ok(MinedTape {
        tape_id,
        glyphs,
        letters,
    })
}

pub fn tape(body: &Value) -> Result<Value, String> {
    let Some(map) = body.as_object() else {
        return Err("body must be an object".to_string());
    };
    let Some(op) = map.get("op").and_then(Value::as_str) else {
        return Err("op must be a string".to_string());
    };
    match op {
        "mine" => {
            exact(map, &["op", "letters"])?;
            let owned = string_letters(map.get("letters"))?;
            let refs: Vec<&str> = owned.iter().map(String::as_str).collect();
            Ok(mined_json(&mine(&refs)?))
        }
        "attach" => attach(map),
        "leave_recorded" => {
            if map.contains_key("letters") {
                return Err(
                    "RECORDED_OPERADS_TAKE_NO_TAPE operad_id_emitted=false".to_string(),
                );
            }
            exact(map, &["op"])?;
            Ok(recorded_json())
        }
        other => Err(format!("unknown op: {other}")),
    }
}

fn attach(map: &Map<String, Value>) -> Result<Value, String> {
    exact(map, &["op", "operad_id", "letters", "evidence"])?;
    let Some(operad_value) = map.get("operad_id") else {
        return Err("missing property: operad_id".to_string());
    };
    let Some(evidence_value) = map.get("evidence") else {
        return Err("missing property: evidence".to_string());
    };
    let operad_id = source_operad_id(operad_value)?;
    let evidence = evidence_text(evidence_value)?;
    let owned = string_letters(map.get("letters"))?;
    let refs: Vec<&str> = owned.iter().map(String::as_str).collect();
    let mined = mine(&refs)?;
    Ok(attachment_json(operad_id, evidence, &mined))
}

fn accept(token: &str) -> Result<Letter, String> {
    if let Some(letter) = glyph(token) {
        return Ok(letter);
    }
    if let Some(code) = foreign_code(token) {
        return Err(refusal(code, token));
    }
    Err(refusal("CLOSED_ALPHABET", token))
}

fn glyph(token: &str) -> Option<Letter> {
    match token {
        "E" | "R" | "C" | "I" | "D" | "M" | "T" => Some(Letter {
            input: token.to_string(),
            glyph: token.to_string(),
            python_token: token.to_string(),
        }),
        "Λ" | "Lambda" => Some(Letter {
            input: token.to_string(),
            glyph: "Λ".to_string(),
            python_token: "Lambda".to_string(),
        }),
        _ => None,
    }
}

fn foreign_code(token: &str) -> Option<&'static str> {
    if listed(PERIMETER, token) {
        return Some("NOT_TAPE_PERIMETER_STAGE");
    }
    if listed(V001_STAGES, token) {
        return Some("NOT_TAPE_V001_STAGE");
    }
    if listed(SEVEN_ACT, token) {
        return Some("NOT_TAPE_SEVEN_ACT");
    }
    if listed(PORT_ACTS, token) {
        return Some("NOT_TAPE_PORT_ACT");
    }
    if listed(SEATS, token) {
        return Some("NOT_TAPE_PROTOCOL_SEAT");
    }
    if listed(ENERGIES, token) {
        return Some("NOT_TAPE_LITERARY_ENERGY");
    }
    if listed(CAST, token) {
        return Some("NOT_TAPE_LITERARY_CAST");
    }
    if listed(COLOURS, token) {
        return Some("NOT_TAPE_COLOUR");
    }
    if listed(SCHEDULER_LABELS, token) {
        return Some("NOT_TAPE_UNMERGED_SCHEDULER");
    }
    if listed(UNMATCHED_NAMES, token) {
        return Some("NOT_TAPE_UNMATCHED_NAME");
    }
    if token.starts_with("PFP-") {
        return Some("NOT_TAPE_PFP_GATE");
    }
    None
}

fn listed(table: &[&str], token: &str) -> bool {
    table.iter().any(|item| *item == token)
}

fn refusal(code: &str, token: &str) -> String {
    format!("{code} token={token} operad_id_emitted=false")
}

fn exact(map: &Map<String, Value>, keys: &[&str]) -> Result<(), String> {
    for key in keys {
        if !map.contains_key(*key) {
            return Err(format!("missing property: {key}"));
        }
    }
    for key in map.keys() {
        if !keys.contains(&key.as_str()) {
            return Err(format!("extra property: {key}"));
        }
    }
    Ok(())
}

fn source_operad_id(value: &Value) -> Result<&str, String> {
    let Some(text) = value.as_str() else {
        return Err("property operad_id must be a string operad_id_emitted=false".to_string());
    };
    let Some(rest) = text.strip_prefix("op_") else {
        return Err("OPERAD_ID_SHAPE operad_id_emitted=false".to_string());
    };
    let shaped = rest.len() == 64
        && rest
            .bytes()
            .all(|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase());
    if !shaped {
        return Err("OPERAD_ID_SHAPE operad_id_emitted=false".to_string());
    }
    Ok(text)
}

fn evidence_text(value: &Value) -> Result<&str, String> {
    match value.as_str() {
        Some(text) if !text.is_empty() => Ok(text),
        Some(_) => Err("EVIDENCE_REQUIRED operad_id_emitted=false".to_string()),
        None => Err("property evidence must be a string operad_id_emitted=false".to_string()),
    }
}

fn tape_digest(glyphs: &[String]) -> String {
    let mut material = Vec::from(&b"woland-v003-tape\n"[..]);
    for glyph in glyphs {
        material.extend(glyph.as_bytes());
        material.push(b'\n');
    }
    let digest = Sha256::digest(&material);
    format!("op_{}", hex_encode(&digest))
}

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        out.push(HEX[(byte >> 4) as usize] as char);
        out.push(HEX[(byte & 0x0f) as usize] as char);
    }
    out
}

fn string_letters(value: Option<&Value>) -> Result<Vec<String>, String> {
    let Some(items) = value.and_then(Value::as_array) else {
        return Err("letters must be an array operad_id_emitted=false".to_string());
    };
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        match item.as_str() {
            Some(text) => out.push(text.to_string()),
            None => {
                return Err("TAPE_LETTER_MUST_BE_STRING operad_id_emitted=false".to_string());
            }
        }
    }
    Ok(out)
}

fn mined_json(mined: &MinedTape) -> Value {
    let letters = Value::Array(
        mined
            .letters
            .iter()
            .map(|letter| {
                json!({
                    "input": letter.input,
                    "glyph": letter.glyph,
                    "python_closed_tape_token": letter.python_token,
                })
            })
            .collect(),
    );
    json!({
        "ok": true,
        "authority_effect": AUTHORITY_EFFECT,
        "authorized_by": null,
        "obs_04": "OPEN",
        "obs_03": "OPEN",
        "obs_11": "OPEN",
        "rq_wol_04": "OPEN",
        "dx1": "OPEN",
        "chal_12": "OPEN",
        "live_motif_edited": false,
        "machine_py_edited": false,
        "documentation_set_edited": false,
        "socket_opened": false,
        "env_read": false,
        "inherited_counts_remeasured": false,
        "letter_i_is_tape_letter": true,
        "acts_i_through_vii_are_not_the_tape": true,
        "spelling": {
            "v003_glyph": "Λ",
            "machine_py_token": "Lambda",
            "machine_py_edited": false,
        },
        "unmerged_stage_lists": [
            "seven_act_retinue",
            "oears_count",
            "teamwork_count",
            "seven_stage_perimeter",
        ],
        "unmerged_identities": [
            "literary_cast",
            "pfp_gate",
            "protocol_seat",
        ],
        "tape_id": mined.tape_id,
        "tape": mined.glyphs,
        "letters": letters,
    })
}

fn recorded_json() -> Value {
    let rows = Value::Array(
        RECORDED_OPERADS
            .iter()
            .map(|(operad_id, stages)| {
                json!({
                    "operad_id": operad_id,
                    "stages": stages,
                    "tape": null,
                    "attached": false,
                    "reason": "stage_names_are_not_tape_letters",
                    "source": "anomalon/omega_engine/woland_v001/runs/NEXT-W-1/ANALYSIS.md",
                })
            })
            .collect(),
    );
    json!({
        "ok": true,
        "authority_effect": AUTHORITY_EFFECT,
        "authorized_by": null,
        "obs_04": "OPEN",
        "live_motif_edited": false,
        "machine_py_edited": false,
        "socket_opened": false,
        "env_read": false,
        "inherited_counts_remeasured": false,
        "next_w_1": "OPEN",
        "rows": rows,
    })
}

fn attachment_json(operad_id: &str, evidence: &str, mined: &MinedTape) -> Value {
    json!({
        "ok": true,
        "authority_effect": AUTHORITY_EFFECT,
        "authorized_by": null,
        "attached": true,
        "operad_id": operad_id,
        "tape_id": mined.tape_id,
        "tape": mined.glyphs,
        "evidence": evidence,
        "next_w_1": "OPEN",
        "historical_rows_updated": false,
        "obs_04": "OPEN",
        "live_motif_edited": false,
        "machine_py_edited": false,
        "socket_opened": false,
        "env_read": false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn legal_trace_mines_and_lambda_alias_matches_glyph() {
        let glyph = mine(&["E", "R", "C", "I", "Λ", "D", "M", "T"]).unwrap();
        let alias = mine(&["E", "R", "C", "I", "Lambda", "D", "M", "T"]).unwrap();
        assert_eq!(glyph.tape_id, alias.tape_id);
        assert_eq!(
            glyph.tape_id,
            "op_0cb858847960969e455bc647353c815573fb6daf9437c61772794f69916e9e9f"
        );
        assert_eq!(glyph.tape_id.len(), 67);
        assert_eq!(
            glyph.glyphs,
            vec!["E", "R", "C", "I", "Λ", "D", "M", "T"]
        );
        assert_eq!(glyph.letters[4].python_token, "Lambda");
        assert_eq!(glyph.letters[4].glyph, "Λ");
        assert_eq!(alias.letters[4].input, "Lambda");
        assert_ne!(mine(&["E"]).unwrap().tape_id, mine(&["R"]).unwrap().tape_id);
    }

    #[test]
    fn letter_i_mines_and_act_i_does_not() {
        let mined = mine(&["I"]).unwrap();
        assert_eq!(mined.glyphs, vec!["I"]);
        let err = mine(&["Act I"]).unwrap_err();
        assert!(err.contains("NOT_TAPE_SEVEN_ACT"));
        assert!(err.contains("operad_id_emitted=false"));
        assert!(!err.contains("op_"));
    }

    #[test]
    fn motif_cp_is_refused_before_an_id() {
        let err = mine(&["E", "CP", "T"]).unwrap_err();
        assert!(err.starts_with("MOTIF_CP_BEFORE_MINING"));
        assert!(err.contains("operad_id_emitted=false"));
        assert!(!err.contains("op_"));
        let mixed = mine(&["Z", "CP"]).unwrap_err();
        assert!(mixed.starts_with("MOTIF_CP_BEFORE_MINING"));
        let separate = mine(&["C", "P"]).unwrap_err();
        assert!(separate.contains("CLOSED_ALPHABET"));
        assert!(separate.contains("token=P"));
        assert!(!separate.contains("MOTIF_CP"));
    }

    #[test]
    fn ninth_letter_and_empty_tape_emit_no_id() {
        for token in ["Z", "P", "e", "λ"] {
            let err = mine(&[token]).unwrap_err();
            assert!(err.contains("CLOSED_ALPHABET"), "{token}: {err}");
            assert!(!err.contains("op_"));
        }
        let empty = mine(&[]).unwrap_err();
        assert!(empty.starts_with("EMPTY_TAPE"));
        assert!(!empty.contains("op_"));
    }

    #[test]
    fn other_lists_are_not_letters() {
        let cases = [
            ("Intake", "NOT_TAPE_PERIMETER_STAGE"),
            ("intake", "NOT_TAPE_PORT_ACT"),
            ("INTAKE", "NOT_TAPE_V001_STAGE"),
            ("CHECK", "NOT_TAPE_V001_STAGE"),
            ("Check", "NOT_TAPE_PROTOCOL_SEAT"),
            ("Construct", "NOT_TAPE_PROTOCOL_SEAT"),
            ("E_terminal", "NOT_TAPE_LITERARY_ENERGY"),
            ("Hella", "NOT_TAPE_LITERARY_CAST"),
            ("PFP-01-HELLA", "NOT_TAPE_PFP_GATE"),
            ("PFP-22-RATSLAYER", "NOT_TAPE_PFP_GATE"),
            ("PFP-07-THE-MASTER", "NOT_TAPE_PFP_GATE"),
            ("PFP-07-MASTER", "NOT_TAPE_PFP_GATE"),
            ("Audit", "NOT_TAPE_COLOUR"),
            ("OEARS", "NOT_TAPE_UNMERGED_SCHEDULER"),
            ("Teamwork", "NOT_TAPE_UNMERGED_SCHEDULER"),
            ("kernelCertified", "NOT_TAPE_UNMATCHED_NAME"),
            ("DispatchedInFlight", "NOT_TAPE_UNMATCHED_NAME"),
            ("CRYSTALLIZED", "NOT_TAPE_UNMATCHED_NAME"),
            ("VII", "NOT_TAPE_SEVEN_ACT"),
        ];
        for (token, code) in cases {
            let err = mine(&[token]).unwrap_err();
            assert!(err.contains(code), "{token}: {err}");
            assert!(!err.contains("op_"), "{token}");
        }
        assert!(mine(&["C"]).is_ok());
        assert!(mine(&["E"]).is_ok());
    }

    #[test]
    fn json_mine_keeps_open_rows_and_refuses_non_strings() {
        let value = tape(&json!({
            "op": "mine",
            "letters": ["E", "Lambda", "T"],
        }))
        .unwrap();
        assert_eq!(value["authority_effect"], "None");
        assert!(value["authorized_by"].is_null());
        assert_eq!(value["obs_04"], "OPEN");
        assert_eq!(value["live_motif_edited"], false);
        assert_eq!(value["machine_py_edited"], false);
        assert_eq!(value["inherited_counts_remeasured"], false);
        assert_eq!(value["socket_opened"], false);
        assert_eq!(value["env_read"], false);
        assert_eq!(value["tape"][1], "Λ");
        assert_eq!(value["letters"][1]["python_closed_tape_token"], "Lambda");
        assert_eq!(value["spelling"]["machine_py_token"], "Lambda");
        assert_eq!(value["letter_i_is_tape_letter"], true);
        assert_eq!(
            value["tape_id"],
            mine(&["E", "Lambda", "T"]).unwrap().tape_id
        );
        assert!(value.get("operad_id").is_none());
        let cp = tape(&json!({"op": "mine", "letters": ["CP"]})).unwrap_err();
        assert!(cp.contains("MOTIF_CP_BEFORE_MINING"));
        assert!(!cp.contains("op_"));
        let number = tape(&json!({"op": "mine", "letters": [0]})).unwrap_err();
        assert!(number.contains("TAPE_LETTER_MUST_BE_STRING"));
        let float_number = tape(&json!({"op": "mine", "letters": [0.0]})).unwrap_err();
        assert!(float_number.contains("TAPE_LETTER_MUST_BE_STRING"));
    }

    #[test]
    fn recorded_operads_keep_stage_names_and_take_no_tape() {
        let value = tape(&json!({"op": "leave_recorded"})).unwrap();
        let rows = value["rows"].as_array().unwrap();
        assert_eq!(rows.len(), 3);
        assert!(value.get("operad_id").is_none());
        assert_eq!(value["next_w_1"], "OPEN");
        assert_eq!(value["inherited_counts_remeasured"], false);
        for row in rows {
            assert!(row["tape"].is_null());
            assert_eq!(row["attached"], false);
            assert_eq!(row["reason"], "stage_names_are_not_tape_letters");
            assert!(row["operad_id"].as_str().unwrap().starts_with("op_"));
        }
        assert_eq!(rows[2]["stages"][1], "CHECK");
        let refused = tape(&json!({"op": "leave_recorded", "letters": ["E"]})).unwrap_err();
        assert!(refused.contains("RECORDED_OPERADS_TAKE_NO_TAPE"));
        assert!(!refused.contains("op_a755"));
        let extra = tape(&json!({"op": "leave_recorded", "prompt_template_id": "operad_compressed"}))
            .unwrap_err();
        assert_eq!(extra, "extra property: prompt_template_id");
        assert!(value.get("tape_id").is_none());
    }

    #[test]
    fn mine_rejects_fields_it_does_not_read() {
        for key in ["operad_id", "prompt_template_id"] {
            let mut body = Map::new();
            body.insert("op".to_string(), json!("mine"));
            body.insert(
                "letters".to_string(),
                json!(["E", "R", "C", "I", "Λ", "D", "M", "T"]),
            );
            body.insert(
                key.to_string(),
                json!("op_a755e66d44ad9dbb8302fab5161865f7262b671f6055e2d37eaead3ea241a18e"),
            );
            let err = tape(&Value::Object(body)).unwrap_err();
            assert_eq!(err, format!("extra property: {key}"));
            assert!(!err.contains("op_0cb858"));
        }
    }

    #[test]
    fn attach_keeps_the_source_operad_and_the_tape_id() {
        let source = "op_a755e66d44ad9dbb8302fab5161865f7262b671f6055e2d37eaead3ea241a18e";
        let evidence = "caller_supplied_fixture";
        let value = tape(&json!({
            "op": "attach",
            "operad_id": source,
            "letters": ["E", "R", "C", "I", "Lambda", "D", "M", "T"],
            "evidence": evidence,
        }))
        .unwrap();
        assert_eq!(value["operad_id"], source);
        assert_eq!(
            value["tape_id"],
            "op_0cb858847960969e455bc647353c815573fb6daf9437c61772794f69916e9e9f"
        );
        assert_eq!(value["evidence"], evidence);
        assert_eq!(value["attached"], true);
        assert_eq!(value["historical_rows_updated"], false);
        assert_eq!(value["next_w_1"], "OPEN");
        assert_eq!(value["authority_effect"], "None");
        assert!(value["authorized_by"].is_null());
        let recorded = tape(&json!({"op": "leave_recorded"})).unwrap();
        assert!(recorded["rows"][0]["tape"].is_null());
        assert_eq!(recorded["rows"][0]["attached"], false);
    }

    #[test]
    fn attach_refuses_a_foreign_letter_and_an_unshaped_operad_id() {
        let source = "op_a755e66d44ad9dbb8302fab5161865f7262b671f6055e2d37eaead3ea241a18e";
        let foreign = tape(&json!({
            "op": "attach",
            "operad_id": source,
            "letters": ["PROPOSE"],
            "evidence": "caller_supplied_fixture",
        }))
        .unwrap_err();
        assert!(foreign.contains("NOT_TAPE_V001_STAGE"));
        assert!(!foreign.contains("op_0cb858"));
        let shape = tape(&json!({
            "op": "attach",
            "operad_id": "not-an-operad",
            "letters": ["E"],
            "evidence": "caller_supplied_fixture",
        }))
        .unwrap_err();
        assert_eq!(shape, "OPERAD_ID_SHAPE operad_id_emitted=false");
        assert!(!shape.contains("op_0cb858"));
        let extra = tape(&json!({
            "op": "attach",
            "operad_id": source,
            "letters": ["E"],
            "evidence": "caller_supplied_fixture",
            "prompt_template_id": "operad_compressed",
        }))
        .unwrap_err();
        assert_eq!(extra, "extra property: prompt_template_id");
        let empty = tape(&json!({
            "op": "attach",
            "operad_id": source,
            "letters": ["E"],
            "evidence": "",
        }))
        .unwrap_err();
        assert_eq!(empty, "EVIDENCE_REQUIRED operad_id_emitted=false");
    }
}
