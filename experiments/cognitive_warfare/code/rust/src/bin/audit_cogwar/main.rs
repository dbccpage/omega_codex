mod catalogue;
mod planning;
mod strict_json;

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{env, error::Error, fs, path::Path, process::ExitCode};

const BUNDLE: &str = "atlas/archive/005_cognitive_warfare_and_optimization";
const USAGE: &str = "Usage: audit_cogwar [--check]";

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn sha256(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn read_json(path: &Path) -> Result<Value> {
    strict_json::parse(&fs::read_to_string(path)?)
        .map_err(|error| format!("{}: {error}", path.display()).into())
}

fn validate_bundle(root: &Path) -> Result<usize> {
    let bundle = root.join(BUNDLE);
    let dag = read_json(&bundle.join("dag.json"))?;
    let order = planning::validate(&dag, root)?;
    let manifest = read_json(&bundle.join("source_manifest.json"))?;
    let source = fs::read(bundle.join("gemini_source.txt"))?;
    if manifest["filename"].as_str() != Some("gemini_source.txt")
        || manifest["bytes"].as_u64() != u64::try_from(source.len()).ok()
        || manifest["sha256"].as_str() != Some(sha256(&source).as_str())
    {
        return Err("supplied source custody mismatch".into());
    }
    Ok(order.len())
}

fn check_snapshot(root: &Path, report: &Value) -> Result<()> {
    if *report != read_json(&root.join(BUNDLE).join("catalogue_audit.json"))? {
        return Err("audit drift; review and explicitly regenerate snapshot".into());
    }
    Ok(())
}

fn run() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let check = match args.as_slice() {
        [] => false,
        [arg] if arg == "--check" => true,
        [arg] if arg == "--help" || arg == "-h" => {
            println!("Scoped catalogue inventory and research-DAG validation.\n\n{USAGE}");
            return Ok(());
        }
        _ => return Err(USAGE.into()),
    };
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    let nodes = validate_bundle(&root)?;
    let report = catalogue::audit(&root)?;
    if check {
        check_snapshot(&root, &report)?;
        println!("Catalogue snapshot and {nodes} DAG nodes checked; AuthorityEffect none.");
    } else {
        println!("{}", serde_json::to_string_pretty(&report)?);
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn snapshot_and_source_custody() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        assert_eq!(validate_bundle(&root).unwrap(), 15);
        let report = catalogue::audit(&root).unwrap();
        check_snapshot(&root, &report).unwrap();
        assert_eq!(
            report["coverage"]["Phi Reduction"]["interpretation"],
            "text_mention_only"
        );
    }
}
