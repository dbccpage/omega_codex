mod axioms;
mod receipts;

use serde::Deserialize;
use std::{
    collections::BTreeMap,
    env,
    error::Error,
    io::Read,
    path::Path,
    process::{Command, ExitCode, Stdio},
    thread,
    time::{Duration, Instant},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Check {
    output: String,
    argv: Vec<String>,
    cwd: Option<String>,
    timeout_seconds: Option<u64>,
}

fn read_output(mut stream: impl Read) -> std::io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    stream.read_to_end(&mut bytes)?;
    Ok(bytes)
}

fn run_check(
    command: &mut Command,
    include_stderr: bool,
    timeout: Duration,
) -> Result<String, Box<dyn Error>> {
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let stdout = child.stdout.take().ok_or("Missing stdout pipe")?;
    let stderr = child.stderr.take().ok_or("Missing stderr pipe")?;
    let stdout = thread::spawn(move || read_output(stdout));
    let stderr = thread::spawn(move || read_output(stderr));
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if start.elapsed() >= timeout {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("command timed out after {} seconds", timeout.as_secs()).into());
        }
        thread::sleep(Duration::from_millis(20));
    };
    let mut report = String::from_utf8(stdout.join().map_err(|_| "stdout reader failed")??)?;
    let stderr = String::from_utf8(stderr.join().map_err(|_| "stderr reader failed")??)?;
    if !status.success() {
        return Err(format!("{status}\n{report}{stderr}").into());
    }
    if include_stderr {
        report.push_str(&stderr);
    } else if !stderr.is_empty() {
        eprint!("{stderr}");
    }
    Ok(report.replace("\r\n", "\n"))
}

fn run() -> Result<(), Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    // Windows locks the running executable. Nested Cargo tests can rebuild
    // binaries, so keep them out of the target directory hosting this runner.
    #[cfg(windows)]
    {
        let executable = env::current_exe()?.canonicalize()?;
        let target = root.join("code/rust/target");
        let checks = target.join("repository-checks");
        let bootstrap = target.join("runner-bootstrap");
        let default_target_hosts_runner = executable.starts_with(&target)
            && !executable.starts_with(&bootstrap)
            && !executable.starts_with(&checks);
        env::set_var(
            "CARGO_TARGET_DIR",
            if default_target_hosts_runner {
                checks
            } else {
                target
            },
        );
    }
    let args: Vec<_> = env::args().skip(1).collect();
    let (axioms_only, receipt, publication, record) = match args.as_slice() {
        [] => (false, None, None, None),
        [flag] if flag == "--axioms-only" => (true, None, None, None),
        [flag, path] if flag == "--receipt" => (false, Some(Path::new(path)), None, None),
        [flag, path] if flag == "--record" => (false, None, None, Some(Path::new(path))),
        [first, a, second, b] if first == "--record" && second == "--receipt" => {
            (false, Some(Path::new(b)), None, Some(Path::new(a)))
        }
        [first, a, second, b] if first == "--receipt" && second == "--record" => {
            (false, Some(Path::new(a)), None, Some(Path::new(b)))
        }
        [flag, name] if flag == "--replay-publication" => {
            let output = match name.as_str() {
                "economics_v3" => "economics-v3-replay.json",
                "ranking_publication" => "ranking-replay.json",
                "longitudinal_publication" => "longitudinal-replay.json",
                "longitudinal_v1" => "longitudinal-v1-replay.json",
                _ => return Err(format!("Unknown publication replay: {name}").into()),
            };
            (false, None, Some(output), None)
        }
        _ => return Err(
            "usage: verify_repository [--axioms-only | --receipt PATH | --record PATH | --replay-publication NAME]"
                .into(),
        ),
    };
    let python = env::var_os("VERIFY_PYTHON").unwrap_or_else(|| "python".into());
    let commands: Vec<Check> = serde_json::from_str(include_str!("commands.json"))?;
    if record.is_some_and(Path::exists) {
        return Err("Record directory must be new".into());
    }
    let mut outputs = BTreeMap::new();
    let mut results = Vec::new();
    for check in commands {
        let (program, arguments) = check
            .argv
            .split_first()
            .ok_or("Empty verification command")?;
        if (axioms_only && program != "lean")
            || publication.is_some_and(|name| name != check.output)
        {
            continue;
        }
        eprintln!("Checking {}", check.output);
        let program = if program == "python" {
            python.as_os_str()
        } else {
            program.as_ref()
        };
        let directory = check
            .cwd
            .as_deref()
            .map_or_else(|| root.clone(), |cwd| root.join(cwd));
        let report = run_check(
            Command::new(program).args(arguments).current_dir(directory),
            !check.output.ends_with(".json"),
            Duration::from_secs(check.timeout_seconds.unwrap_or(120)),
        )
        .map_err(|error| format!("{}: {error}", check.output))?;
        if publication.is_some() {
            print!("{report}");
            return Ok(());
        }
        results.push(receipts::CommandResult {
            command: check.argv,
            exit_code: 0,
            output: check.output.clone(),
        });
        if outputs.insert(check.output, report).is_some() {
            return Err("Duplicate verification output name".into());
        }
    }
    if publication.is_some() {
        return Err("Missing publication replay command".into());
    }
    axioms::check(&outputs)?;
    if !axioms_only {
        let report: serde_json::Value =
            serde_json::from_str(&outputs["papers-007-008-replay.json"])?;
        for (module, expected) in [("ObserverBridge", 17), ("WTFATA", 5), ("CarrierBridge", 9)] {
            if report["modules"][module]["theorems_reported"].as_u64() != Some(expected) {
                return Err(format!("Papers 007/008 theorem census changed: {module}").into());
            }
        }
    }
    if let Some(path) = receipt {
        receipts::compare(path, &receipts::source_hashes(&root)?)?;
    }
    if axioms_only {
        println!(
            "Passed {} commands and the Lean axiom policy.",
            outputs.len()
        );
        return Ok(());
    }
    #[derive(Deserialize)]
    struct AtlasReport {
        markdown_files: usize,
        nodes: usize,
        edges: usize,
    }
    eprintln!("Checking Atlas links, DAG, and archive");
    let atlas = run_check(
        Command::new("cargo")
            .args([
                "run",
                "--locked",
                "--quiet",
                "--manifest-path",
                "code/rust/Cargo.toml",
                "--bin",
                "verify_atlas",
            ])
            .current_dir(&root),
        false,
        Duration::from_secs(120),
    )?;
    let atlas: AtlasReport = serde_json::from_str(&atlas)?;
    if let Some(path) = record {
        receipts::record(
            path,
            &results,
            atlas.markdown_files,
            &receipts::source_hashes(&root)?,
            &outputs,
        )?;
    }
    println!(
        "Passed {} commands and links/anchors in {} active Markdown files. Atlas DAG: {} nodes, {} acyclic edges.",
        outputs.len(), atlas.markdown_files, atlas.nodes, atlas.edges
    );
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
