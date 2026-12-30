//! Export and replay the controlled ranking experiment.

use inquiry_boundary::{
    ranking_campaign::{campaign, replay},
    ranking_worker::serve,
};
use serde_json::json;
use std::{env, error::Error, io, path::Path, process::ExitCode};

const USAGE: &str = "Usage: ranking_experiment --output NEW_DIR | --replay DIRECTORY";

fn run(args: &[String]) -> Result<(), Box<dyn Error>> {
    let (mode, path) = match &args[1..] {
        [mode] if mode == "--worker" => return serve(io::stdin().lock(), io::stdout().lock()),
        [mode] if mode == "--help" || mode == "-h" => {
            println!("{USAGE}");
            return Ok(());
        }
        [mode, path] if mode == "--output" || mode == "--replay" => {
            (mode.as_str(), Path::new(path))
        }
        [option] => match option.split_once('=') {
            Some((mode @ ("--output" | "--replay"), path)) => (mode, Path::new(path)),
            _ => return Err(USAGE.into()),
        },
        _ => return Err(USAGE.into()),
    };
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()?;
    let report = if mode == "--output" {
        let report = campaign(&root, &env::current_exe()?, path, args)?;
        json!({
            "model_sha256": report["model_sha256"],
            "cells": report["summary"].as_object().ok_or("campaign report is missing summary")?.len(),
        })
    } else {
        replay(&root, path)?
    };
    println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}

fn main() -> ExitCode {
    match run(&env::args().collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
