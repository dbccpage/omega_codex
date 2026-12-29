//! `symbol_game woland run-bout` calls the in-process host.
//! AuthorityEffect: None.
use std::env;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use sha2::{Digest, Sha256};

use symbol_game::woland_host;

const ROUTING_RELATIVE: &str = "omega_engine_woland/config/seat_routing_v1.yaml";
const RETINUE_RELATIVE: &str = "omega_engine_woland/the_master_and_margarita/wolands_retinue.yaml";
const SWARM_TYPES: &[&str] = &[
    "open-topic",
    "research-paper",
    "software-dev",
    "product-mgmt",
    "governing-councils",
    "thanatos",
];

struct BoutFlags {
    task_key: String,
    objective: String,
    repo_root: Option<PathBuf>,
    max_rounds: i64,
    compute_budget: u64,
    retinue: String,
    swarm_type: String,
    max_output_tokens: u64,
    live: bool,
}

pub fn execute(
    args: impl IntoIterator<Item = String>,
    stdout: &mut impl Write,
) -> Result<i32, Box<dyn std::error::Error>> {
    let flags = parse(args)?;
    let repo_root = match flags.repo_root {
        Some(path) => canonical_directory(path)?,
        None => canonical_directory(
            env::current_dir().map_err(|error| format!("current directory: {error}"))?,
        )?,
    };
    let resources = resources_root()?;
    let output = repo_root.join("_ic").join("woland");
    let payload = serde_json::json!({
        "task_key": flags.task_key,
        "objective": flags.objective,
        "repo_root": utf8_path(&repo_root)?,
        "woland_output_dir": utf8_path(&output)?,
        "resources_root": utf8_path(&resources)?,
        "ledger_path": utf8_path(&output.join("seat_calls.jsonl"))?,
        "bout_id": bout_id(&flags.task_key),
        "config_path": utf8_path(&resources.join(ROUTING_RELATIVE))?,
        "live": flags.live,
        "max_rounds": flags.max_rounds,
        "compute_budget": flags.compute_budget,
        "max_output_tokens": flags.max_output_tokens,
        "swarm_type": flags.swarm_type,
        "retinue_mode": flags.retinue,
    });
    let value = woland_host::dispatch(&payload)
        .map_err(|refusal| format!("{}: {}", refusal.code, refusal.message))?;
    serde_json::to_writer(&mut *stdout, &value)?;
    stdout.write_all(b"\n")?;
    stdout.flush()?;
    process_code(&value)
}

fn parse(args: impl IntoIterator<Item = String>) -> Result<BoutFlags, Box<dyn std::error::Error>> {
    let mut args = args.into_iter();
    let command = args
        .next()
        .ok_or("usage: symbol_game woland run-bout --task-key KEY --objective TEXT")?;
    if command != "run-bout" {
        return Err(format!("unsupported woland command {command:?}; expected run-bout").into());
    }
    let mut task_key = None;
    let mut objective = None;
    let mut repo_root = None;
    let mut max_rounds = 4_i64;
    let mut compute_budget = 100_u64;
    let mut retinue = String::from("core");
    let mut swarm_type = String::from("open-topic");
    let mut max_output_tokens = 4096_u64;
    let mut live = false;
    let mut fixture = false;
    let mut rounds_set = false;
    let mut budget_set = false;
    let mut retinue_set = false;
    let mut swarm_set = false;
    let mut tokens_set = false;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--task-key" => assign_once(
                &mut task_key,
                "--task-key",
                require_value("--task-key", &mut args)?,
            )?,
            "--objective" => assign_once(
                &mut objective,
                "--objective",
                require_value("--objective", &mut args)?,
            )?,
            "--repo-root" => assign_once(
                &mut repo_root,
                "--repo-root",
                PathBuf::from(require_value("--repo-root", &mut args)?),
            )?,
            "--max-rounds" => {
                if rounds_set {
                    return Err("--max-rounds was given twice".into());
                }
                max_rounds = parse_rounds(&require_value("--max-rounds", &mut args)?)?;
                rounds_set = true;
            }
            "--compute-budget" => {
                if budget_set {
                    return Err("--compute-budget was given twice".into());
                }
                compute_budget = parse_budget(&require_value("--compute-budget", &mut args)?)?;
                budget_set = true;
            }
            "--retinue" => {
                if retinue_set {
                    return Err("--retinue was given twice".into());
                }
                retinue = parse_retinue(&require_value("--retinue", &mut args)?)?;
                retinue_set = true;
            }
            "--swarm-type" => {
                if swarm_set {
                    return Err("--swarm-type was given twice".into());
                }
                swarm_type = parse_swarm(&require_value("--swarm-type", &mut args)?)?;
                swarm_set = true;
            }
            "--max-output-tokens" => {
                if tokens_set {
                    return Err("--max-output-tokens was given twice".into());
                }
                max_output_tokens =
                    parse_tokens(&require_value("--max-output-tokens", &mut args)?)?;
                tokens_set = true;
            }
            "--live" => {
                if live {
                    return Err("--live was given twice".into());
                }
                live = true;
            }
            "--fixture" => {
                if fixture {
                    return Err("--fixture was given twice".into());
                }
                fixture = true;
            }
            other => return Err(format!("unknown flag {other}").into()),
        }
    }
    if live && fixture {
        return Err("--live and --fixture cannot be used together".into());
    }
    let task_key = task_key.ok_or("--task-key is required")?;
    let objective = objective.ok_or("--objective is required")?;
    if task_key.trim().is_empty() || objective.trim().is_empty() {
        return Err("--task-key and --objective must be non-empty".into());
    }
    Ok(BoutFlags {
        task_key,
        objective,
        repo_root,
        max_rounds,
        compute_budget,
        retinue,
        swarm_type,
        max_output_tokens,
        live,
    })
}

fn assign_once<T>(
    slot: &mut Option<T>,
    flag: &str,
    value: T,
) -> Result<(), Box<dyn std::error::Error>> {
    if slot.is_some() {
        return Err(format!("{flag} was given twice").into());
    }
    *slot = Some(value);
    Ok(())
}

fn require_value(
    flag: &str,
    args: &mut impl Iterator<Item = String>,
) -> Result<String, Box<dyn std::error::Error>> {
    match args.next() {
        Some(value) if !value.is_empty() && !value.starts_with("--") => Ok(value),
        _ => Err(format!("{flag} requires a value").into()),
    }
}

fn parse_rounds(value: &str) -> Result<i64, Box<dyn std::error::Error>> {
    let parsed = value
        .parse::<i64>()
        .map_err(|_| format!("--max-rounds must be an integer from 1 through 10"))?;
    if !(1..=10).contains(&parsed) {
        return Err("--max-rounds must be an integer from 1 through 10".into());
    }
    Ok(parsed)
}

fn parse_budget(value: &str) -> Result<u64, Box<dyn std::error::Error>> {
    let parsed = value
        .parse::<u64>()
        .map_err(|_| format!("--compute-budget must be a positive integer"))?;
    if parsed == 0 {
        return Err("--compute-budget must be a positive integer".into());
    }
    Ok(parsed)
}

fn parse_tokens(value: &str) -> Result<u64, Box<dyn std::error::Error>> {
    let parsed = value
        .parse::<u64>()
        .map_err(|_| format!("--max-output-tokens must be an integer from 1 through 65536"))?;
    if !(1..=65536).contains(&parsed) {
        return Err("--max-output-tokens must be an integer from 1 through 65536".into());
    }
    Ok(parsed)
}

fn parse_retinue(value: &str) -> Result<String, Box<dyn std::error::Error>> {
    if value == "core" || value == "full" {
        Ok(value.to_string())
    } else {
        Err("--retinue must be core or full".into())
    }
}

fn parse_swarm(value: &str) -> Result<String, Box<dyn std::error::Error>> {
    if SWARM_TYPES.contains(&value) {
        Ok(value.to_string())
    } else {
        Err(format!("--swarm-type must be one of {}", SWARM_TYPES.join(", ")).into())
    }
}

fn canonical_directory(path: PathBuf) -> Result<PathBuf, Box<dyn std::error::Error>> {
    let canonical = fs::canonicalize(&path).map_err(|error| {
        format!(
            "repository root {} is not a directory: {error}",
            path.display()
        )
    })?;
    if !canonical.is_dir() {
        return Err(format!("repository root {} is not a directory", path.display()).into());
    }
    Ok(without_verbatim(&canonical))
}

fn without_verbatim(path: &Path) -> PathBuf {
    let text = path.to_string_lossy();
    let Some(rest) = text.strip_prefix(r"\\?\") else {
        return path.to_path_buf();
    };
    if let Some(unc) = rest.strip_prefix(r"UNC\") {
        PathBuf::from(format!(r"\\{unc}"))
    } else {
        PathBuf::from(rest.to_string())
    }
}

fn resources_root() -> Result<PathBuf, Box<dyn std::error::Error>> {
    // Resources come from the source tree, never from --repo-root (custody only).
    let mut starts = Vec::new();
    if let Ok(cwd) = env::current_dir() {
        starts.push(cwd);
    }
    if let Ok(exe) = env::current_exe() {
        if let Some(parent) = exe.parent() {
            starts.push(parent.to_path_buf());
        }
    }
    starts.push(PathBuf::from(env!("CARGO_MANIFEST_DIR")));
    for start in starts {
        for ancestor in start.ancestors() {
            if ancestor.join(ROUTING_RELATIVE).is_file()
                && ancestor.join(RETINUE_RELATIVE).is_file()
            {
                return Ok(ancestor.to_path_buf());
            }
        }
    }
    Err(format!("resources root not found: need {ROUTING_RELATIVE} and {RETINUE_RELATIVE}").into())
}

fn utf8_path(path: &Path) -> Result<String, Box<dyn std::error::Error>> {
    path.to_str()
        .map(str::to_string)
        .ok_or_else(|| format!("path is not utf-8: {}", path.display()).into())
}

fn bout_id(task_key: &str) -> String {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|elapsed| elapsed.as_nanos())
        .unwrap_or(0);
    let mut hasher = Sha256::new();
    hasher.update(task_key.as_bytes());
    hasher.update(b"\n");
    hasher.update(nanos.to_string().as_bytes());
    let digest = hex::encode(hasher.finalize());
    digest[..32].to_string()
}

fn process_code(value: &serde_json::Value) -> Result<i32, Box<dyn std::error::Error>> {
    let refusal = value
        .get("refusal")
        .ok_or("woland dispatch returned no refusal field")?;
    if refusal.is_null() {
        return Ok(0);
    }
    match refusal.get("code").and_then(|item| item.as_str()) {
        Some(code) if !code.is_empty() => Ok(2),
        _ => Err("woland refusal has no code".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn capture(args: &[&str]) -> Result<(i32, String), Box<dyn std::error::Error>> {
        let mut output = Vec::new();
        let code = execute(args.iter().copied().map(str::to_string), &mut output)?;
        Ok((code, String::from_utf8(output)?))
    }

    #[test]
    fn missing_objective_is_a_usage_error() {
        let error = execute(
            ["run-bout", "--task-key", "k"]
                .into_iter()
                .map(str::to_string),
            &mut Vec::new(),
        )
        .expect_err("a bout without an objective is usage");
        assert!(error.to_string().contains("--objective"), "{error}");
    }

    #[test]
    fn live_and_fixture_together_is_a_usage_error() {
        let error = execute(
            [
                "run-bout",
                "--task-key",
                "k",
                "--objective",
                "o",
                "--live",
                "--fixture",
            ]
            .into_iter()
            .map(str::to_string),
            &mut Vec::new(),
        )
        .expect_err("live and fixture together is usage");
        assert!(
            error.to_string().contains("--live and --fixture"),
            "{error}"
        );
    }

    #[test]
    fn unknown_flag_is_a_usage_error() {
        let error = execute(
            [
                "run-bout",
                "--task-key",
                "k",
                "--objective",
                "o",
                "--output-dir",
                "x",
            ]
            .into_iter()
            .map(str::to_string),
            &mut Vec::new(),
        )
        .expect_err("a free output directory is not a flag");
        assert!(error.to_string().contains("unknown flag"), "{error}");
    }

    #[test]
    fn live_without_a_plan_refuses_before_credentials() {
        let root = tempfile::tempdir().expect("temp repository");
        let (code, text) = capture(&[
            "run-bout",
            "--task-key",
            "live-unbound",
            "--objective",
            "Do not call a provider",
            "--repo-root",
            root.path().to_str().expect("utf-8 temp path"),
            "--live",
        ])
        .expect("dispatch returns the refusal in json");
        assert_eq!(code, 2, "{text}");
        let value: serde_json::Value = serde_json::from_str(text.trim()).expect("json");
        assert!(value["outcome"].is_null(), "{value}");
        assert_eq!(value["refusal"]["code"], "NATIVE_INSTRUCTION_PLAN_UNBOUND");
    }

    #[test]
    fn resources_ignore_a_repo_root_with_its_own_routing() {
        let decoy = tempfile::tempdir().expect("decoy repository");
        for relative in [ROUTING_RELATIVE, RETINUE_RELATIVE] {
            let path = decoy.path().join(relative);
            fs::create_dir_all(path.parent().expect("parent")).expect("decoy dirs");
            fs::write(&path, b"decoy\n").expect("decoy file");
        }
        // Unparseable decoy files: the bout only succeeds if they are not read.
        let (code, text) = capture(&[
            "run-bout",
            "--task-key",
            "decoy-root",
            "--objective",
            "Resources come from the source tree",
            "--repo-root",
            decoy.path().to_str().expect("utf-8 temp path"),
            "--max-rounds",
            "1",
        ])
        .expect("fixture dispatch");
        assert_eq!(code, 0, "{text}");
        let resources = resources_root().expect("source-tree resources");
        let canonical = canonical_directory(decoy.path().to_path_buf()).expect("canonical decoy");
        assert!(
            !resources.starts_with(&canonical),
            "{}",
            resources.display()
        );
    }

    #[test]
    fn fixture_bout_on_a_temp_root_has_no_refusal() {
        let root = tempfile::tempdir().expect("temp repository");
        let (code, text) = capture(&[
            "run-bout",
            "--task-key",
            "fixture-command",
            "--objective",
            "Record a fixture bout from the executable",
            "--repo-root",
            root.path().to_str().expect("utf-8 temp path"),
            "--max-rounds",
            "1",
        ])
        .expect("fixture dispatch");
        assert_eq!(code, 0, "{text}");
        let value: serde_json::Value = serde_json::from_str(text.trim()).expect("json");
        assert!(value["refusal"].is_null(), "{value}");
        let summary_path = PathBuf::from(
            value["outcome"]["summary_path"]
                .as_str()
                .expect("summary path"),
        );
        let canonical =
            canonical_directory(root.path().to_path_buf()).expect("canonical temp root");
        assert!(
            summary_path.starts_with(&canonical),
            "{}",
            summary_path.display()
        );
        let summary: serde_json::Value =
            serde_json::from_slice(&fs::read(&summary_path).expect("summary bytes"))
                .expect("summary json");
        assert_eq!(summary["fixture_seats"], true);
    }
}
