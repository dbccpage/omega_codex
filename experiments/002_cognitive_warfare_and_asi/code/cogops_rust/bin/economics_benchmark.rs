//! Run and independently replay the controlled synthetic reserve experiment.

use inquiry_boundary::economics_benchmark::{replay, run, write_run};
use num_bigint::BigInt;
use serde_json::{Number, Value};
use std::{env, error::Error, path::Path, process::ExitCode};

const USAGE: &str =
    "Usage: economics_benchmark [--repetitions 1..60] [--seed INTEGER] [--output NEW_DIR]\n       economics_benchmark --replay DIRECTORY";

fn execute(args: &[String]) -> Result<Option<Value>, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()?;
    let mut repetitions = 1;
    let mut seed = Number::from(731);
    let mut output = None;
    let mut from = None;
    let mut flags = args.iter().skip(1);
    while let Some(flag) = flags.next() {
        if flag == "--help" || flag == "-h" {
            println!("{USAGE}");
            return Ok(None);
        }
        let (name, value) = flag
            .split_once('=')
            .map_or((flag.as_str(), None), |(name, value)| (name, Some(value)));
        if !matches!(name, "--repetitions" | "--seed" | "--output" | "--replay") {
            return Err(format!("Unknown option: {name}\n{USAGE}").into());
        }
        let value = value
            .or_else(|| flags.next().map(String::as_str))
            .ok_or_else(|| format!("Missing value for {name}"))?;
        match name {
            "--repetitions" => {
                repetitions = value
                    .parse::<usize>()
                    .map_err(|_| "repetitions must be 1..60")?
            }
            "--seed" => {
                let integer: BigInt = value.parse().map_err(|_| "seed must be an integer")?;
                seed = integer.to_string().parse()?;
            }
            "--output" => output = Some(Path::new(value)),
            "--replay" => from = Some(Path::new(value)),
            _ => unreachable!("validated option"),
        }
    }
    if let Some(from) = from {
        return Ok(Some(serde_json::to_value(replay(&root, from)?)?));
    }
    let states: Vec<_> = (0..=120).collect();
    let result = match output {
        Some(directory) => write_run(&root, directory, repetitions, &seed, &states, args)?,
        None => run(&root, repetitions, &seed, &states, |_| Ok(()))?,
    };
    Ok(Some(result))
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args().collect();
    match execute(&args).and_then(|value| {
        Ok(value
            .as_ref()
            .map(serde_json::to_string_pretty)
            .transpose()?)
    }) {
        Ok(value) => {
            if let Some(value) = value {
                println!("{value}");
            }
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
