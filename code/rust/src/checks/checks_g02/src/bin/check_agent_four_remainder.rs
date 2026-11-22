//! Finite Mertens window and source replays for Agent 4's remaining obligations.
use codex_check_common::repo_root;
use std::{env, process::Command};

const PACKET: &str = "dag/derivations/integration/agent4_grade_one_remainder";

fn mobius_values(limit: usize) -> Vec<i64> {
    let mut prime = vec![true; limit + 1];
    let mut mu = vec![1; limit + 1];
    for p in 2..=limit {
        if !prime[p] {
            continue;
        }
        for multiple in (p..=limit).step_by(p) {
            prime[multiple] = false;
            mu[multiple] *= -1;
        }
        if p <= limit / p {
            for square_multiple in (p * p..=limit).step_by(p * p) {
                mu[square_multiple] = 0;
            }
        }
    }
    mu
}

/// Positions achieving the claimed upper bound. Cross multiplication stays exact.
fn check_window(mu: &[i64], start: usize, num: i64, den: i64) -> Result<Vec<usize>, usize> {
    let mut sum = 0;
    let mut peaks = Vec::new();
    for (n, value) in mu.iter().enumerate().skip(1) {
        sum += value;
        if n >= start {
            match (den * sum * sum).cmp(&(num * n as i64)) {
                std::cmp::Ordering::Greater => return Err(n),
                std::cmp::Ordering::Equal => peaks.push(n),
                _ => (),
            }
        }
    }
    Ok(peaks)
}

fn main() -> Result<(), String> {
    let root = repo_root();
    let packet = root.join(PACKET);
    let mu = mobius_values(1_000_000);
    if check_window(&mu, 2, 4, 5) != Ok(vec![5]) || check_window(&mu, 1, 1, 1) != Ok(vec![1]) {
        return Err("OWE-4892 Mertens window disagrees with the registered endpoints".into());
    }
    let lean_scan = Command::new("lean")
        .arg("--run")
        .arg(packet.join("MertensWindow.lean"))
        .status()
        .map_err(|e| e.to_string())?;
    if !lean_scan.success() {
        return Err("Independent Lean divisor-sum scan failed".into());
    }
    let mut python = Command::new("python3");
    python
        .env("PYTHONDONTWRITEBYTECODE", "1")
        .arg(packet.join("replay.py"))
        .arg("--root")
        .arg(&root);
    if let Some(pfp) = env::args_os().nth(1) {
        python.arg("--pfp").arg(pfp);
    }
    if !python.status().map_err(|e| e.to_string())?.success() {
        return Err("Archive replay failed".into());
    }
    let output = Command::new("lean")
        .arg(packet.join("AxiomComparison.lean"))
        .output()
        .map_err(|e| e.to_string())?;
    let stdout = String::from_utf8(output.stdout).map_err(|e| e.to_string())?;
    let expected = [
        "'AgentFourComparison.generic' depends on axioms: [propext, Classical.choice, Quot.sound]",
        "'AgentFourComparison.direct' does not depend on any axioms",
    ];
    if !output.status.success()
        || !expected
            .iter()
            .all(|line| stdout.lines().any(|s| s == *line))
    {
        return Err(format!("OWE-4902 dependency comparison failed: {stdout}"));
    }
    println!("Both million-index windows, archival observations and both axiom reports verified.");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn wrong_domain_and_smaller_bound_fail() {
        let mu = mobius_values(1000);
        assert_eq!(&mu[1..=10], &[1, -1, -1, 0, -1, 1, -1, 0, 0, 1]);
        assert_eq!(check_window(&mu, 1, 4, 5), Err(1));
        assert_eq!(check_window(&mu, 2, 3, 4), Err(5));
    }

    #[test]
    fn worksheet_links_the_eighteen_targets_to_verified_declarations() {
        use std::{collections::BTreeSet, fs};
        let root = repo_root();
        let dag = codex_check_common::read_json("dag/derivation_dag.json").unwrap();
        let worksheet = fs::read_to_string(root.join(PACKET).join("manifest.tsv")).unwrap();
        let mut targets = BTreeSet::new();
        let nodes = dag["nodes"].as_array().unwrap();
        for line in worksheet.lines().skip(1) {
            let fields: Vec<_> = line.split('\t').collect();
            let [target, owner, declarations, _, _] = fields.as_slice() else {
                panic!("wrong worksheet columns in {line}");
            };
            assert!(targets.insert(*target), "duplicate {target}");
            let node = |id: &str| nodes.iter().find(|n| n["id"] == id).unwrap();
            assert_eq!(node(target)["status_detail"], "DISCHARGED_PROOF_OBLIGATION");
            let art = &node(owner)["artifacts"];
            let receipt =
                codex_check_common::read_json(art["receipt_json"].as_str().unwrap()).unwrap();
            for name in declarations.split(',') {
                assert!(
                    art["lean_theorems"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .any(|n| n == name),
                    "{owner}: {name}"
                );
                assert!(receipt["dependencies"][name].is_array(), "{owner}: {name}");
            }
            assert!(dag["edges"]
                .as_array()
                .unwrap()
                .iter()
                .any(|e| e["from"] == *owner && e["to"] == *target && e["kind"] == "extends_to"));
        }
        let expected = [
            "4048", "4892", "4899", "4902", "4905", "6300", "6301", "6374", "6376", "6385", "6387",
            "6399", "7107", "7108", "7110", "7322", "7603", "7605",
        ]
        .map(|n| format!("OWE-{n}"));
        assert_eq!(targets, expected.iter().map(String::as_str).collect());
    }
}
