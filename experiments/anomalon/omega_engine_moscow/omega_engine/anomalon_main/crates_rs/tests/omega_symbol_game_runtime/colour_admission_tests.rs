//! Slice 7: prompt colours are admitted only through the operad colour catalog.
//!
//! - The built-in `PromptColour` variants are the catalog's `prompt` family.
//! - The seed-clause colours (`catalog/prompt_operads.v1.json`) plus
//!   `SEED_COLOUR` are the catalog's `clause` family.
//! - An unlisted colour is refused by name, from JSON and from code.
//! - Every colour in the tracked operad prompt envelopes is admitted.
//!
//! AuthorityEffect: None.

use std::path::Path;

use omega_operad_theory::colour_catalog;
use omega_symbol_game_runtime::mine::SEED_COLOUR;
use omega_symbol_game_runtime::{
    Catalog, ColouredOperadPrompt, OperadRefusal, PromptColour, BUILT_IN_PROMPT_COLOURS,
};

fn family(name: &str) -> Vec<String> {
    colour_catalog()
        .expect("catalog")
        .family(name)
        .expect("family")
        .to_vec()
}

#[test]
fn built_in_variants_are_the_prompt_family() {
    let built_in: Vec<String> = BUILT_IN_PROMPT_COLOURS
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
    assert_eq!(family("prompt"), built_in);
    for name in BUILT_IN_PROMPT_COLOURS {
        let colour = PromptColour::admit(name).expect("built-in");
        assert!(
            !matches!(colour, PromptColour::Custom(_)),
            "{name} must be a variant"
        );
        assert_eq!(colour.as_str(), name);
    }
}

#[test]
fn clause_colours_are_the_clause_family() {
    let catalog = Catalog::embedded().expect("prompt operads catalog");
    let mut clause: Vec<String> = catalog.colours.iter().map(|c| c.id.clone()).collect();
    clause.push(SEED_COLOUR.to_owned());
    assert_eq!(family("clause"), clause);
}

#[test]
fn undeclared_colour_is_refused_from_code_and_from_json() {
    assert_eq!(
        PromptColour::admit("Equaton"),
        Err(OperadRefusal::UndeclaredColour {
            colour: "Equaton".into()
        })
    );
    let err = serde_json::from_value::<PromptColour>(serde_json::json!("Equaton"))
        .expect_err("typo must not deserialize");
    assert!(
        err.to_string().contains("UNDECLARED_COLOUR: 'Equaton'"),
        "{err}"
    );
}

#[test]
fn declared_extension_is_admitted_and_round_trips() {
    let colour = PromptColour::admit("TorusBox5D").expect("declared extension");
    assert!(matches!(colour, PromptColour::Custom(_)));
    let json = serde_json::to_value(&colour).expect("serialize");
    assert_eq!(json, serde_json::json!("TorusBox5D"));
    assert_eq!(
        serde_json::from_value::<PromptColour>(json).expect("deserialize"),
        colour
    );
    assert_eq!(
        PromptColour::admit("Code").expect("family colour").as_str(),
        "Code"
    );
}

#[test]
fn envelope_with_an_undeclared_colour_is_refused_by_name() {
    let payload = serde_json::json!({
        "schema_id": "omega.coda.categorical-operad-prompt.v2",
        "operad_meta": {"family_name": "f", "prompt_id": "p"},
        "colours": [{"id": "RawTextSpan", "carrier": "text"}, {"id": "RawTextSpn", "carrier": "text"}],
        "operands": [],
        "operators": [],
    });
    let err = serde_json::from_value::<ColouredOperadPrompt>(payload).expect_err("refused");
    assert!(
        err.to_string().contains("UNDECLARED_COLOUR: 'RawTextSpn'"),
        "{err}"
    );
}

/// The tracked operad prompt envelopes found by the slice 7 census (2026-11-09).
const TRACKED_ENVELOPES: [&str; 5] = [
    "omega_engine_pfp/infrastructure/yaml/prompts/templates/template_operad_categorical.yaml",
    "omega_engine_pfp/tests/demo_004/finite_qm_derivation_pfp/prompts/operad_prompt_templates.yaml",
    "omega_engine_woland/tests/mub6/prompt_01_mub6_generic_cover.yaml",
    "omega_engine_woland/tests/mub6/prompt_02_mub6_radius_cover.yaml",
    "omega_engine_woland/tests/mub6/prompt_03_mub6_conj2_triples.yaml",
];

fn collect_colours(value: &serde_yaml::Value, out: &mut Vec<String>) {
    match value {
        serde_yaml::Value::Mapping(map) => {
            for (key, v) in map {
                let key = key.as_str().unwrap_or("");
                match (key, v) {
                    ("colour" | "target_colour", serde_yaml::Value::String(s)) => {
                        out.push(s.clone())
                    }
                    ("source_colours", serde_yaml::Value::Sequence(items)) => {
                        out.extend(items.iter().filter_map(|i| i.as_str().map(str::to_owned)));
                    }
                    ("colours", serde_yaml::Value::Sequence(items)) => {
                        for item in items {
                            if let Some(id) = item.get("id").and_then(|i| i.as_str()) {
                                out.push(id.to_owned());
                            }
                        }
                    }
                    _ => {}
                }
                collect_colours(v, out);
            }
        }
        serde_yaml::Value::Sequence(items) => items.iter().for_each(|i| collect_colours(i, out)),
        _ => {}
    }
}

#[test]
fn every_tracked_envelope_colour_is_admitted() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let mut checked = 0usize;
    for rel in TRACKED_ENVELOPES {
        let text = std::fs::read_to_string(root.join(rel)).unwrap_or_else(|e| panic!("{rel}: {e}"));
        assert!(
            text.contains("categorical-operad-prompt"),
            "{rel}: not an operad prompt envelope"
        );
        let doc: serde_yaml::Value =
            serde_yaml::from_str(&text).unwrap_or_else(|e| panic!("{rel}: {e}"));
        let mut colours = Vec::new();
        collect_colours(&doc, &mut colours);
        assert!(!colours.is_empty(), "{rel}: no colours found");
        for name in colours {
            PromptColour::admit(&name).unwrap_or_else(|e| panic!("{rel}: {e}"));
            checked += 1;
        }
    }
    assert!(checked >= 50, "only {checked} colour uses checked");
}
