use super::Result;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    fs::{self, File},
    path::{Path, PathBuf},
    process::{self, Command, Stdio},
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

const CLASSICAL_OK: [&str; 2] = [
    "ObserverBridge.translates_of_kerLE_classical",
    "CarrierBridge.interpTransport_iff_kerLE",
];
const WTFATA_THEOREMS: [&str; 5] = [
    "WTFATA.no_carrier_independent_interpretation",
    "WTFATA.carrier_selection_suffices",
    "WTFATA.selected_carrier_suffices",
    "WTFATA.no_transport_accept_reject",
    "WTFATA.no_comm_accept_reject",
];
const PROCESS_TIMEOUT: Duration = Duration::from_secs(600);

struct Scratch {
    parent: PathBuf,
    path: PathBuf,
}

impl Scratch {
    fn create() -> Result<Self> {
        let parent = env::temp_dir().canonicalize()?;
        let timestamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let path = parent.join(format!("papers_lean_{}_{timestamp}", process::id()));
        fs::create_dir(&path)?;
        Ok(Self { parent, path })
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if let Ok(resolved) = self.path.canonicalize() {
            if resolved == self.path && resolved.parent() == Some(self.parent.as_path()) {
                let _ = fs::remove_dir_all(resolved);
            }
        }
    }
}

fn execute(command: &mut Command, scratch: &Path) -> Result<String> {
    let stdout = scratch.join("stdout");
    let stderr = scratch.join("stderr");
    // Files allow both output streams to drain while enforcing the deadline.
    let mut child = command
        .stdin(Stdio::null())
        .stdout(File::create(&stdout)?)
        .stderr(File::create(&stderr)?)
        .spawn()?;
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if started.elapsed() >= PROCESS_TIMEOUT {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!(
                "{command:?} timed out after {} seconds",
                PROCESS_TIMEOUT.as_secs()
            )
            .into());
        }
        thread::sleep(Duration::from_millis(10));
    };
    let output = fs::read_to_string(stdout)? + &fs::read_to_string(stderr)?;
    if !status.success() {
        return Err(format!("{command:?} exited with {status}\n{output}").into());
    }
    Ok(output)
}

fn axioms(output: &str) -> Result<BTreeMap<&str, Vec<&str>>> {
    let mut census = BTreeMap::new();
    for line in output.lines() {
        let Some((name, suffix)) = line
            .trim()
            .strip_prefix('\'')
            .and_then(|line| line.split_once("' "))
        else {
            continue;
        };
        let dependencies = if suffix == "does not depend on any axioms" {
            Vec::new()
        } else if let Some(list) = suffix
            .strip_prefix("depends on axioms: [")
            .and_then(|list| list.strip_suffix(']'))
        {
            list.split(',')
                .map(str::trim)
                .filter(|dependency| !dependency.is_empty())
                .collect()
        } else {
            continue;
        };
        if census.insert(name, dependencies).is_some() {
            return Err(format!("duplicate Lean axiom report: {name}").into());
        }
    }
    Ok(census)
}

fn command(lean: &[&str]) -> Command {
    let mut cmd = Command::new(lean[0]);
    cmd.args(&lean[1..]);
    cmd
}

fn checked_module(lean: &[&str], build: &Path, folder: &Path, module: &str) -> Result<Value> {
    let filename = format!("{module}.lean");
    let source = fs::read_to_string(folder.join(&filename))?;
    let mut cmd = command(lean);
    cmd.current_dir(folder)
        .arg("-o")
        .arg(build.join(format!("{module}.olean")))
        .arg(&filename);
    if module == "CarrierBridge" {
        cmd.env("LEAN_PATH", build);
    }
    let text = execute(&mut cmd, build)?;
    if source.contains("sorry") || text.contains("sorryAx") {
        return Err(format!("{module}: sorry present").into());
    }
    let report = axioms(&text)?;
    let declared: BTreeSet<_> = source
        .lines()
        .filter_map(|line| line.trim().strip_prefix("#print axioms "))
        .collect();
    if (module != "WTFATA" && declared.is_empty())
        || report.keys().copied().collect::<BTreeSet<_>>() != declared
    {
        return Err(format!("{module}: missing or extra declaration in axiom report").into());
    }
    for (&name, dependencies) in &report {
        if dependencies.contains(&"Classical.choice") && !CLASSICAL_OK.contains(&name) {
            return Err(format!("{module}: unexpected Classical.choice in {name}").into());
        }
    }
    Ok(json!({"theorems_reported": report.len(), "axioms": report}))
}

fn checked_deposit(lean: &[&str], build: &Path, paper: &Path) -> Result<Value> {
    if fs::read(paper.join("lean/WTFATA.lean"))? != fs::read(paper.join("sources/WTFATA.lean"))? {
        return Err("WTFATA.lean differs from the preserved deposit copy".into());
    }
    let mut source = String::from("import WTFATA\n");
    for name in WTFATA_THEOREMS {
        source.push_str(&format!("#print axioms {name}\n"));
    }
    fs::write(build.join("WTFATACheck.lean"), source)?;
    let text = execute(
        command(lean)
            .current_dir(build)
            .env("LEAN_PATH", build)
            .arg("WTFATACheck.lean"),
        build,
    )?;
    let report = axioms(&text)?;
    if report.keys().copied().collect::<BTreeSet<_>>() != BTreeSet::from(WTFATA_THEOREMS)
        || report.values().any(|dependencies| !dependencies.is_empty())
    {
        return Err(format!("WTFATA axiom audit failed: {report:?}").into());
    }
    Ok(json!({"theorems_reported": report.len(), "axioms": report}))
}

pub(super) fn compile(lean: &[&str], paper_seven: &Path, paper_eight: &Path) -> Result<Value> {
    let build = Scratch::create()?;
    let seven = paper_seven.join("lean");
    let eight = paper_eight.join("lean");
    let observer = checked_module(lean, &build.path, &seven, "ObserverBridge")?;
    checked_module(lean, &build.path, &eight, "WTFATA")?;
    let carrier = checked_module(lean, &build.path, &eight, "CarrierBridge")?;
    let deposit = checked_deposit(lean, &build.path, paper_eight)?;
    Ok(json!({"ObserverBridge": observer, "WTFATA": deposit, "CarrierBridge": carrier}))
}
