use inquiry_boundary::proof_obligations::evaluate_request;
use std::{env, fs, path::Path, process::ExitCode, time::Duration};

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args_os().skip(1);
    let input = args
        .next()
        .ok_or("usage: proof_knowledge_obligations REQUEST.json [EXPECTED_RECEIPT.json]")?;
    let expected = args.next();
    if args.next().is_some() {
        return Err("too many arguments".into());
    }
    let bytes = fs::read(input)?;
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()?;
    let output = evaluate_request(&bytes, &root, Duration::from_secs(25))?;
    if let Some(path) = expected {
        let prior: serde_json::Value = serde_json::from_slice(&fs::read(path)?)?;
        if !output.matches_replay(&prior)? {
            return Err("receipt integrity or replay mismatch".into());
        }
    }
    println!("{}", serde_json::to_string_pretty(&output)?);
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            println!(
                "{}",
                serde_json::json!({"evaluation": {"verdict": "not_evaluated"}, "error": error.to_string()})
            );
            ExitCode::FAILURE
        }
    }
}
