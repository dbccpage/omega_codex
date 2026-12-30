use inquiry_boundary::longitudinal::{
    campaign, replay_campaign, replay_frozen_publication, replay_frozen_v1, Result,
};
use std::{env, path::Path, process::ExitCode};

fn run() -> Result<()> {
    let repository = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()?;
    let args: Vec<_> = env::args_os().skip(1).collect();
    match args.as_slice() {
        [flag, path] if flag == "--output" => {
            let command = env::args_os().map(|arg| arg.to_string_lossy().into_owned()).collect();
            let report = campaign(Path::new(path), &repository, command)?;
            println!("{}", serde_json::to_string_pretty(&report)?);
        }
        [flag, path] if flag == "--replay" => {
            let report = replay_campaign(Path::new(path), &repository)?;
            println!("{}", serde_json::to_string_pretty(&report)?);
        }
        [flag, path, source] if flag == "--replay-frozen" => {
            let report = replay_frozen_publication(Path::new(path), Path::new(source))?;
            println!("{}", serde_json::to_string_pretty(&report)?);
        }
        [flag, path, source] if flag == "--replay-frozen-v1" => {
            let report = replay_frozen_v1(Path::new(path), Path::new(source))?;
            println!("{}", serde_json::to_string_pretty(&report)?);
        }
        _ => return Err("usage: longitudinal --output PATH | --replay PATH | --replay-frozen PATH SOURCE_SNAPSHOT | --replay-frozen-v1 PATH SOURCE_SNAPSHOT".into()),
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
