//! Shared helpers for the integration tests. No float tokens anywhere.
#![allow(dead_code)]

use omega_prompt_workbench::check::{check, CheckReport, CheckRequest, Origin};
use omega_prompt_workbench::ops::HealthyRef;
use omega_prompt_workbench::prepare::{
    prepare, Analyzer, Mode, ParentRef, PrepareEnv, PrepareRequest, Run,
};
use omega_prompt_workbench::FamilyChoice;
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub const SUPPLIER_SEED: &str = "Recommend the best supplier for 100 laptops. A costs $900 each and can deliver in 20 days. B costs $970 each and can deliver in 10 days. The budget is $100,000 and we need them in 14 days. Keep the answer short and don't make up missing details.";
pub const SAMPLE_SEED: &str = include_str!("../fixtures/sample_seed.txt");
const SUPPLIER_OPERADS: &str = include_str!("../fixtures/supplier_operads.json");
const SAMPLE_OPERADS: &str = include_str!("../fixtures/sample_operads.json");

/// Stands in for the engine's miner: real engine output recorded for two seeds,
/// and a clean (no witness) reading for any edited copy.
pub struct FixtureAnalyzer;

impl Analyzer for FixtureAnalyzer {
    fn mine(&self, text: &str) -> Value {
        if text == SUPPLIER_SEED {
            return serde_json::from_str(SUPPLIER_OPERADS).unwrap();
        }
        if text == SAMPLE_SEED.trim_end() || text == SAMPLE_SEED {
            return serde_json::from_str(SAMPLE_OPERADS).unwrap();
        }
        let mut base: Value = serde_json::from_str(SUPPLIER_OPERADS).unwrap();
        base["witnesses"] = json!([]);
        base["operations"] = json!([]);
        base["l1_residual"]["value"] = json!(0);
        base["l1_residual"]["terms"] = json!([]);
        base
    }
}

pub fn healthy() -> Vec<HealthyRef> {
    vec![
        HealthyRef {
            id: "HP_PROMPT_009".into(),
            name: "add_refusal_path".into(),
            proposal: "Add: 'If part of this cannot be done or established, say which part and why, instead of guessing.'".into(),
        },
        HealthyRef {
            id: "HP_PROMPT_001".into(),
            name: "rank_or_split_opposed_constraints".into(),
            proposal: "Keep one of the two instructions, or say which wins.".into(),
        },
    ]
}

pub fn env_with(nonce: &str) -> PrepareEnv {
    PrepareEnv {
        run_id: "0123456789abcdef0123456789abcdef".into(),
        nonce: nonce.into(),
        now: "2026-11-05T12:00:00Z".into(),
        mode_granted: Mode::Offline,
        mode_reason: "test".into(),
        healthy_catalog: healthy(),
        parent: None,
        engine_version: "test-engine".into(),
        catalog_versions: BTreeMap::from([("prompt_operads".to_owned(), "v1".to_owned())]),
    }
}

pub fn env() -> PrepareEnv {
    env_with("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
}

pub fn req(seed: &str) -> PrepareRequest {
    PrepareRequest {
        seed: seed.into(),
        family: FamilyChoice::Auto,
        apply_ops: vec![],
        parent_run: None,
        mode: Mode::Offline,
    }
}

pub fn prep(seed: &str) -> Run {
    prepare(&req(seed), &env(), &FixtureAnalyzer).unwrap()
}

pub fn supplier() -> Run {
    prep(SUPPLIER_SEED)
}

pub fn generic() -> Run {
    let mut r = req("Write a two-paragraph welcome note for new volunteers at a library.");
    r.family = FamilyChoice::Auto;
    prepare(&r, &env(), &FixtureAnalyzer).unwrap()
}

pub fn parent_ref(run: &Run) -> ParentRef {
    ParentRef {
        run_id: run.run_id.clone(),
        node_id: run.lineage_node_ids.last().unwrap().clone(),
        seed_sha256: run.seed_sha256.clone(),
    }
}

pub fn raw(text: &str) -> CheckRequest {
    CheckRequest {
        raw_reply: Some(text.to_owned()),
        fixture: None,
        origin: Origin::UserPasted,
        served_by: None,
        requested_model: None,
    }
}

pub fn fixture(name: &str) -> CheckRequest {
    CheckRequest {
        raw_reply: None,
        fixture: Some(name.to_owned()),
        origin: Origin::UserPasted,
        served_by: None,
        requested_model: None,
    }
}

pub fn run_check(run: &Run, text: &str) -> CheckReport {
    check(run, &raw(text)).unwrap()
}

pub fn correct_reply(run: &Run) -> Value {
    let text = omega_prompt_workbench::check::fixture_reply(run, "recorded_correct").unwrap();
    serde_json::from_str(&text).unwrap()
}

pub fn verdict_of(report: &CheckReport, id: &str) -> String {
    report
        .checks
        .iter()
        .find(|c| c.check_id == id)
        .map(|c| format!("{:?}", c.verdict))
        .unwrap_or_else(|| "absent".to_owned())
}

/// A decimal lexeme built at run time, so no float literal sits in the source.
pub fn decimal(whole: i64, frac: i64) -> String {
    format!("{whole}{}{frac}", '.')
}
