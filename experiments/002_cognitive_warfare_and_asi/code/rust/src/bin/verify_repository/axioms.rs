use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Expectation {
    #[serde(default)]
    absent: Vec<String>,
    #[serde(default)]
    counts: BTreeMap<String, usize>,
    exact_lines: Option<BTreeSet<String>>,
}

pub fn check(outputs: &BTreeMap<String, String>) -> Result<(), Box<dyn std::error::Error>> {
    let expected: BTreeMap<String, Expectation> = serde_json::from_str(include_str!(
        "../../../../../dag/derivations/lean_axiom_policy.json"
    ))?;
    for (name, policy) in expected {
        let output = outputs
            .get(&name)
            .ok_or_else(|| format!("Missing Lean output: {name}"))?;
        if policy.absent.iter().any(|text| output.contains(text)) {
            return Err(format!("Forbidden axiom in {name}").into());
        }
        for (text, count) in policy.counts {
            if output.matches(&text).count() != count {
                return Err(format!("Unexpected occurrence count for {text:?} in {name}").into());
            }
        }
        if let Some(expected) = policy.exact_lines {
            let actual: BTreeSet<_> = output.lines().collect();
            let required: BTreeSet<_> = expected.iter().map(String::as_str).collect();
            if let Some(line) = required.difference(&actual).next() {
                return Err(format!("Missing Lean report in {name}: {line}").into());
            }
            if let Some(line) = actual.difference(&required).next() {
                return Err(format!("Unexpected Lean report in {name}: {line}").into());
            }
        }
    }
    Ok(())
}
