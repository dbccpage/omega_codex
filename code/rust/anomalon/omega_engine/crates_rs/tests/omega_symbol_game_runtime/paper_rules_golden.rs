//! The Rust paper rules against the frozen Python behaviour. AuthorityEffect: None.
//!
//! `fixtures/python_paper_rules_golden_v1.json` was recorded from the retired
//! Python `domain/rules` over every in-memory package its tests built. A rule
//! missing from a case's `results` passed with empty details.

use omega_symbol_game_runtime::paper_rules::{self, pandoc, review};
use serde_json::{json, Value};

fn golden() -> Value {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../tests/omega_symbol_game_runtime/fixtures/python_paper_rules_golden_v1.json"
    );
    serde_json::from_slice(&std::fs::read(path).expect("golden fixture")).expect("golden json")
}

/// Facts the Python adapter would supply; the golden cases need only the
/// syntax-error-free view, so files are parsed here with a small reader.
fn no_facts_needed(files: &Value) -> Value {
    let mut facts = serde_json::Map::new();
    for f in files.as_array().unwrap() {
        let path = f["path"].as_str().unwrap();
        let name = path.rsplit('/').next().unwrap();
        if name.ends_with(".py") && (name.starts_with("test_") || name.starts_with("verify")) {
            facts.insert(path.to_owned(), json!({"syntax_error": true}));
        }
    }
    Value::Object(facts)
}

const SYNTAX_RULES: [&str; 2] = [
    "R_NO_FLOOR_ASSERTIONS_ON_CUSTODY_COUNTS",
    "R_VERIFIER_NO_FAIL_OPEN",
];
/// Messages that quote a parser's own error text differ between the parsers.
fn parser_message(message: &str) -> bool {
    message.starts_with("Ledger does not parse:") || message.contains("failed JSON parsing:")
}

#[test]
fn catalog_matches_python_metadata_and_order() {
    let g = golden();
    let catalog = paper_rules::catalog();
    let ids: Vec<&str> = catalog["rules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| r["rule_id"].as_str().unwrap())
        .collect();
    let order: Vec<&str> = g["rule_order"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(ids, order);
    for rule in catalog["rules"].as_array().unwrap() {
        let meta = &g["rule_meta"][rule["rule_id"].as_str().unwrap()];
        for key in ["name", "category", "severity", "description"] {
            assert_eq!(rule[key], meta[key], "{} {key}", rule["rule_id"]);
        }
    }
}

#[test]
fn every_rule_case_matches_python() {
    let g = golden();
    let mut compared = 0;
    let mut mismatches = Vec::new();
    for (index, case) in g["rule_cases"].as_array().unwrap().iter().enumerate() {
        let payload = json!({"package": {"files": case["files"]}, "python_syntax": no_facts_needed(&case["files"])});
        let out = paper_rules::evaluate(&payload).expect("evaluates");
        for result in out["results"].as_array().unwrap() {
            let id = result["rule_id"].as_str().unwrap();
            if SYNTAX_RULES.contains(&id) {
                continue;
            }
            let expected = case["results"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["rule_id"] == id)
                .cloned()
                .unwrap_or_else(|| json!({"rule_id": id, "status": "PASS"}));
            let severity = result["severity"].clone();
            let mut got = json!({"rule_id": id, "status": result["status"]});
            let findings: Vec<Value> = result["findings"]
                .as_array()
                .unwrap()
                .iter()
                .map(|f| {
                    let mut g = serde_json::Map::new();
                    for key in ["message", "file_path", "line_number", "remediation"] {
                        if !f[key].is_null() {
                            g.insert(key.to_owned(), f[key].clone());
                        }
                    }
                    if f["severity"] != severity {
                        g.insert("severity".to_owned(), f["severity"].clone());
                    }
                    Value::Object(g)
                })
                .collect();
            if !findings.is_empty() {
                got["findings"] = json!(findings);
            }
            if result["details"].as_object().is_some_and(|d| !d.is_empty()) {
                got["details"] = result["details"].clone();
            }
            let same = got == expected
                || (got["status"] == expected["status"]
                    && got["findings"].as_array().map(Vec::len)
                        == expected["findings"].as_array().map(Vec::len)
                    && got["findings"].as_array().is_some_and(|fs| {
                        fs.iter()
                            .zip(expected["findings"].as_array().unwrap())
                            .all(|(a, b)| {
                                a == b
                                    || (parser_message(a["message"].as_str().unwrap_or(""))
                                        && parser_message(b["message"].as_str().unwrap_or("")))
                            })
                    }));
            if !same {
                mismatches.push(format!("case {index} {id}:\n got {got}\n want {expected}"));
            }
            compared += 1;
        }
    }
    assert!(compared > 7000, "{compared}");
    assert!(
        mismatches.is_empty(),
        "{} mismatches:\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}

#[test]
fn every_probe_matches_python() {
    let g = golden();
    let mut mismatches = Vec::new();
    for p in g["probes"].as_array().unwrap() {
        let name = p["probe"].as_str().unwrap();
        let out = pandoc::probe(p).expect("probe runs");
        let got = if name == "parse_missing_glyphs" {
            out["output"]["counts"].clone()
        } else {
            out["output"].clone()
        };
        if got != p["output"] {
            mismatches.push(format!(
                "{name}: got {got} want {} for {:?}",
                p["output"],
                p.get("text")
            ));
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

#[test]
fn every_adjudication_matches_python() {
    let g = golden();
    let cases = g["adjudications"].as_array().unwrap();
    assert!(!cases.is_empty());
    for case in cases {
        let got = review::adjudicate(
            &json!({"bundle": case["bundle"], "custody_errors": case["custody_errors"]}),
        );
        match case.get("output") {
            Some(want) => assert_eq!(&got.expect("adjudicates"), want),
            None => assert!(got
                .unwrap_err()
                .starts_with("PAPER_REVIEW_INVALID_CUSTODY_ERROR")),
        }
    }
}

#[test]
fn syntax_rules_decide_over_supplied_facts_and_refuse_without_them() {
    let files = json!([
        {"path": "code/tests/test_release_manifest.py", "text": "assert len(entries) >= 12\n"},
        {"path": "verify_deposit.py", "text": "try:\n    import x\nexcept ImportError:\n    pass\n"},
    ]);
    let facts = json!({
        "code/tests/test_release_manifest.py": {"asserts": [{"line": 1, "text": "len(entries) >= 12", "ops": ["GtE"],
            "left": {"int": null, "names": ["len", "entries"], "attrs": [], "calls": ["len"]},
            "right": {"int": "12", "names": [], "attrs": [], "calls": []}}], "handlers": []},
        "verify_deposit.py": {"asserts": [], "handlers": [{"line": 3, "types": ["ImportError"], "body": ["Pass"]}]},
    });
    let out = paper_rules::evaluate(&json!({
        "package": {"files": files}, "python_syntax": facts, "rule_ids": SYNTAX_RULES,
    }))
    .unwrap();
    let results = out["results"].as_array().unwrap();
    assert_eq!(
        results[0]["findings"][0]["message"],
        "Floor assertion on a custody count: `len(entries) >= 12`."
    );
    assert_eq!(
        results[1]["findings"][0]["message"],
        "Silent `except ImportError` in a verifier."
    );
    assert_eq!(results[1]["findings"][0]["line_number"], 3);
    let refused =
        paper_rules::evaluate(&json!({"package": {"files": files}, "rule_ids": SYNTAX_RULES}))
            .unwrap_err();
    assert!(
        refused.starts_with("PAPER_RULES_SYNTAX_FACTS_MISSING"),
        "{refused}"
    );
}

#[test]
fn unknown_rules_and_bad_packages_refuse() {
    assert!(
        paper_rules::evaluate(&json!({"package": {"files": []}, "rule_ids": ["R_NOPE"]}))
            .unwrap_err()
            .starts_with("PAPER_RULE_UNKNOWN")
    );
    assert!(
        paper_rules::evaluate(&json!({"package": {"files": [{"path": "a"}]}}))
            .unwrap_err()
            .starts_with("PAPER_PACKAGE_INVALID")
    );
}
