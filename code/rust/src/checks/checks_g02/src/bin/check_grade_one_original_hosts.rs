//! Replay the recovered Lean programs with their original classical terms.
use checks_g02::lean_checker::{check, verify_receipt, ModuleConfig};
use codex_check_common::repo_root;
use std::collections::BTreeSet;
use std::fs;

const DIR: &str = "dag/derivations/integration/agent3_grade_one_fixtures";
const MODULES: &[(&str, &[&str])] = &[
    ("OriginalRationalGates", &["tfqm.Imported.OperatorLifts.Lifts", "Regulate"]),
    ("OriginalTopology", &["Topology50"]),
];

fn run(write: bool) -> Result<(), String> {
    let root = repo_root();
    for &(name, imports) in MODULES {
        let module = format!("Reasoning.GradeOne.{name}");
        let config = ModuleConfig {
            namespace: format!("{module}."),
            module,
            allowed_axioms: BTreeSet::from(["Classical.choice".into(), "Quot.sound".into(), "propext".into()]),
            imports: imports.iter().map(|s| (*s).to_owned()).collect(),
            receipt: format!("{DIR}/{name}.json"),
            scoped_lakefile: Some(format!("{DIR}/lakefile.toml")),
            standalone: false,
        };
        let result = check(&root, &config)?;
        let path = root.join(&config.receipt);
        if write {
            fs::write(path, result.text()).map_err(|e| e.to_string())?;
        } else {
            let bytes = fs::read(path).map_err(|e| e.to_string())?;
            let reviewed = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
            verify_receipt(&result.value(), &reviewed, &config)?;
        }
        println!("{name}: {} checked declarations", result.value()["theorems_checked"]);
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [] => run(false),
        [arg] if arg == "--write" => run(true),
        _ => Err("usage: check_grade_one_original_hosts [--write]".into()),
    }
}
