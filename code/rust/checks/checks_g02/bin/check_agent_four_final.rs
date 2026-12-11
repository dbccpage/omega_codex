//! Check the Agent 4 proof packets against the local and pinned upstream sources.
use checks_g02::lean_checker::{check, module_config, verify_receipt, ModuleConfig};
use codex_check_common::repo_root;
use std::{collections::BTreeSet, env, fs, path::Path, process::Command};

const DIR: &str = "dag/derivations/integration/agent4_final_grade_one";
const MODULES: &[(&str, &[&str])] = &[
    ("FactorsAndCosts", &["Std"]),
    ("ReportCalculus", &["Std"]),
    ("MatrixWitnesses", &["Std"]),
    ("FiniteReaders", &["Lean"]),
    ("EmptyContexts", &["Derivation.Basic", "Regulate"]),
];

fn local(root: &Path, write: bool) -> Result<(), String> {
    for &(name, imports) in MODULES {
        let module = format!("Reasoning.AgentFour.{name}");
        let standalone = name != "EmptyContexts";
        let config = ModuleConfig {
            namespace: format!("{module}."),
            module,
            allowed_axioms: BTreeSet::from([
                "Classical.choice".into(),
                "Quot.sound".into(),
                "propext".into(),
            ]),
            imports: imports.iter().map(|s| (*s).to_owned()).collect(),
            receipt: format!("{DIR}/{name}.json"),
            scoped_lakefile: (!standalone).then(|| format!("{DIR}/lakefile.toml")),
            aliases: Vec::new(),
            scoped_import_sources: Default::default(),
            standalone,
        };
        let result = check(root, &config)?;
        let receipt = root.join(&config.receipt);
        if write {
            fs::write(receipt, result.text()).map_err(|e| e.to_string())?;
        } else {
            let bytes = fs::read(receipt).map_err(|e| e.to_string())?;
            let reviewed = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
            verify_receipt(&result.value(), &reviewed, &config)?;
        }
        println!(
            "{name}: {} checked theorems",
            result.value()["theorems_checked"]
        );
    }
    for name in [
        "Aliases",
        "Constructive",
        "ConstructiveMatrices",
        "RecordFacts",
        "UpstreamProofs",
    ] {
        let config = module_config(&format!("Reasoning.AgentFour.{name}"))?;
        let bytes = fs::read(root.join(&config.receipt)).map_err(|e| e.to_string())?;
        let reviewed = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
        let result = check(root, &config)?;
        verify_receipt(&result.value(), &reviewed, &config)?;
        println!(
            "{name}: {} constructive declarations",
            result.value()["theorems_checked"]
        );
    }
    Ok(())
}

fn replay(root: &Path, script: &str, repo: &str, receipt: &str) -> Result<(), String> {
    let packet = root.join(DIR);
    let output = Command::new("python3")
        .arg(packet.join(script))
        .arg(repo)
        .output()
        .map_err(|e| e.to_string())?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    let expected = fs::read(packet.join(receipt)).map_err(|e| e.to_string())?;
    if receipt == "records.json" {
        let facts = serde_json::from_slice(&output.stdout).map_err(|e| e.to_string())?;
        archive_facts(&facts)?;
    }
    if output.stdout != expected {
        return Err(format!("Replay from {script} differs from {receipt}"));
    }
    println!("{script}: reproduced {receipt}");
    Ok(())
}

fn main() -> Result<(), String> {
    let root = repo_root();
    let args: Vec<_> = env::args().skip(1).collect();
    match args.as_slice() {
        [flag] if flag == "--local" => local(&root, false),
        [flag] if flag == "--write-local" => local(&root, true),
        [l57, pfp] => {
            local(&root, false)?;
            replay(&root, "replay_upstream.py", l57, "upstream.tsv")?;
            replay(&root, "replay_records.py", pfp, "records.json")
        }
        _ => Err("usage: check_agent_four_final <19L57G1 checkout> <PFP checkout> | --local | --write-local".into()),
    }
}

fn archive_facts(doc: &serde_json::Value) -> Result<(), String> {
    use serde_json::json;
    let genesis = &doc["OWE-6037"];
    if genesis["recovered"] != "REC_GENESIS_SUITE_1790618314"
        || genesis["cited"] != "REC_GENESIS_SUITE_1790611114"
    {
        return Err("Incorrect recovered/cited attribution for OWE-6037".into());
    }
    let meron = &doc["OWE-6060"];
    if meron["live"] != false
        || meron["counts"] != json!([24, 24, 24, 24])
        || meron["latency_ms_and_turns"] != json!([[120, 8], [350, 8], [850, 8]])
    {
        return Err("Missing offline benchmark evidence for OWE-6060".into());
    }
    let drift = &doc["OWE-6080"];
    if drift["emitted_reports"] != json!([0, 0])
        || drift["delivered_reports"] != drift["emitted_reports"]
        || drift["prescribed_phi1"] != "1/6"
    {
        return Err("Missing equal-report witness for OWE-6080".into());
    }
    let tracker = &doc["OWE-6091"];
    if tracker["accepted_steps"] != json!(["R", "E", "M", "Lambda"])
        || tracker["accepted_energy"] != json!([0, 1, 1, 2])
        || tracker["positive_phi_refused"] != json!(["E", "M"])
    {
        return Err("Missing tracker counterexample for OWE-6091".into());
    }
    let cases = &doc["OWE-6377"];
    if cases["hidden_cases"] != 64
        || cases["spec_max_k"] != 10
        || cases["explicit_family"]
            != json!({"c056_b14_second_from_end":2,"c056_b15_third_from_end":3})
    {
        return Err("Incorrect suffix family for OWE-6377".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{json, Value};

    #[test]
    fn worksheet_binds_each_native_discharge() {
        use std::collections::BTreeMap;
        let root = repo_root();
        let dag: Value =
            serde_json::from_slice(&fs::read(root.join("dag/derivation_dag.json")).unwrap())
                .unwrap();
        let nodes: BTreeMap<_, _> = dag["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .map(|node| (node["id"].as_str().unwrap(), node))
            .collect();
        let expected: BTreeSet<_> = nodes
            .iter()
            .filter_map(|(id, node)| {
                node["code"]
                    .as_str()?
                    .starts_with("A4-FINAL-")
                    .then_some(*id)
            })
            .collect();
        let table = fs::read_to_string(root.join(DIR).join("results.tsv")).unwrap();
        let mut owners = BTreeSet::new();
        let mut targets = BTreeSet::new();
        for line in table.lines().skip(1) {
            let fields: Vec<_> = line.split('\t').collect();
            let [target, owner, outcome, module, theorems, native_receipt, _, program, _, reference_receipt, _, result] =
                fields.as_slice()
            else {
                panic!("Malformed row: {line}")
            };
            assert!(owners.insert(*owner) && targets.insert(*target));
            let node = nodes[owner];
            let evidence = &node["artifacts"];
            assert_eq!(
                nodes[target]["status_detail"],
                "DISCHARGED_PROOF_OBLIGATION"
            );
            assert_eq!(node["statement"], *result, "{owner}");
            assert_eq!(node["status_detail"], "LEAN4_VERIFIED");
            assert_eq!(evidence["lean_module"], *module);
            assert_eq!(evidence["receipt_json"], *native_receipt);
            let names: Vec<_> = theorems.split(',').collect();
            assert_eq!(evidence["lean_theorems"], json!(names));
            let receipt: Value =
                serde_json::from_slice(&fs::read(root.join(native_receipt)).unwrap()).unwrap();
            for name in names {
                assert!(receipt["dependencies"][name].is_array(), "{target}: {name}");
            }
            for path in [*program, *reference_receipt] {
                assert!(
                    root.join(path).is_file()
                        && evidence["doc_refs"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .any(|v| v == path)
                );
            }
            assert_eq!(
                *outcome == "corrected",
                matches!(*target, "OWE-6037" | "OWE-6091")
            );
            assert!(dag["edges"]
                .as_array()
                .unwrap()
                .iter()
                .any(|edge| edge["from"] == *owner
                    && edge["to"] == *target
                    && edge["kind"] == "extends_to"));
        }
        assert_eq!(owners, expected);
        assert_eq!(targets.len(), 66);
    }

    #[test]
    fn incorrect_archival_conclusions_fail() {
        let packet = repo_root().join(DIR).join("records.json");
        let reviewed: Value = serde_json::from_slice(&fs::read(packet).unwrap()).unwrap();
        archive_facts(&reviewed).unwrap();
        for (target, key, wrong) in [
            (
                "OWE-6037",
                "recovered",
                json!("REC_GENESIS_SUITE_1790611114"),
            ),
            ("OWE-6060", "live", json!(true)),
            ("OWE-6080", "delivered_reports", json!([0, 1])),
            ("OWE-6091", "accepted_energy", json!([0, 0, 0, 0])),
            ("OWE-6377", "spec_max_k", json!(3)),
        ] {
            let mut mutated = reviewed.clone();
            mutated[target][key] = wrong;
            assert!(archive_facts(&mutated).unwrap_err().contains(target));
        }
    }
}
