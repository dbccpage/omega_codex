use super::{
    check_coverage, check_episode, design, encode, record_episode, require, EpisodeHeader, Result,
    Round, Stage, TargetOutcome, TruthLabel, World, ROUNDS,
};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::{BufRead, BufReader, BufWriter, Read, Write},
    path::Path,
};

const ARTIFACTS: [&str; 4] = [
    "episodes.json",
    "rounds.jsonl",
    "truth.jsonl",
    "summary.json",
];
const SCHEMA_V1: &str = "institutional-learning/1";
const SCHEMA_V2: &str = "institutional-learning/2";
const UNITS: &str = "declared observation reads; clocks in nanoseconds; storage in UTF-8 bytes";
const NATIVE_SOURCES: &[&str] = &[
    "code/rust/src/cognitive_warfare/Cargo.toml",
    "code/rust/Cargo.toml",
    "code/rust/Cargo.lock",
    "code/rust/src/cognitive_warfare/src/bin/longitudinal.rs",
    "code/rust/src/cognitive_warfare/src/lib.rs",
    "code/rust/src/cognitive_warfare/src/longitudinal.rs",
    "code/rust/src/cognitive_warfare/src/longitudinal/archive.rs",
    "code/rust/src/cognitive_warfare/src/longitudinal/checker.rs",
    "code/rust/src/cognitive_warfare/src/longitudinal/design.rs",
    "code/rust/src/cognitive_warfare/src/longitudinal/producer.rs",
    "code/rust/src/cognitive_warfare/src/finite_decisions.rs",
    "code/rust/src/cognitive_warfare/src/finite_decisions/canonical_json.rs",
    "code/rust/src/cognitive_warfare/src/finite_decisions/oracle.rs",
    "code/rust/src/cognitive_warfare/src/finite_decisions/replay.rs",
    "code/rust/src/cognitive_warfare/src/process_clock.rs",
    "code/rust/src/cognitive_warfare/src/recorded_random.rs",
    "code/rust/src/cognitive_warfare/tests/longitudinal.rs",
    "dag/derivations/cw_migration/source/documentation/experiments/protocols/longitudinal_protocol.md",
    "dag/derivations/cw_migration/source/documentation/programme/README.md",
];
const ARCHIVED_SOURCES: &[&str] = &[
    "docs/longitudinal_protocol.md",
    "docs/research_programme.md",
    "tests/test_longitudinal.py",
    "witnessed_decisions/checker.py",
    "witnessed_decisions/core.py",
    "witnessed_decisions/institution.py",
    "witnessed_decisions/institution_checker.py",
    "witnessed_decisions/longitudinal.py",
    "witnessed_decisions/longitudinal_checker.py",
    "witnessed_decisions/proofs.py",
];

#[derive(Clone, Copy)]
enum ArchiveVersion {
    Native,
    Original,
    Reviewed,
}

impl ArchiveVersion {
    fn schema(self) -> &'static str {
        match self {
            Self::Original => SCHEMA_V1,
            Self::Native | Self::Reviewed => SCHEMA_V2,
        }
    }

    fn runtime_key(self) -> &'static str {
        match self {
            Self::Native => "rust",
            Self::Original | Self::Reviewed => "python",
        }
    }

    fn source_inventory(self) -> Vec<&'static str> {
        let mut paths = match self {
            Self::Native => NATIVE_SOURCES,
            Self::Original | Self::Reviewed => ARCHIVED_SOURCES,
        }
        .to_vec();
        if matches!(self, Self::Reviewed) {
            paths.push("witnessed_decisions/__init__.py");
        }
        paths
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    command: Vec<String>,
    source_sha256: BTreeMap<String, String>,
    output_sha256: BTreeMap<String, String>,
}

#[derive(Serialize)]
pub struct CampaignCounts {
    pub episodes: usize,
    pub rounds: usize,
}

#[derive(Serialize)]
pub struct ReplayReport {
    pub episodes: usize,
    pub rounds: usize,
    pub transitions_queries_costs_and_custody: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub independent_history_interventions_and_truth: Option<&'static str>,
    pub clocks: &'static str,
}

#[derive(Default, Serialize)]
struct Summary {
    rounds: usize,
    correct_targets: usize,
    wrong_targets: usize,
    unresolved_targets: usize,
    retained_correct_query_rounds: usize,
    retained_wrong_query_rounds: usize,
    compaction_lost_correct: usize,
    new_correct: usize,
    lost_correct: usize,
    rejected_reports: usize,
    observation_units: usize,
    repair_reads: usize,
    offered_reads: usize,
    policy_wall_ns: u128,
    policy_cpu_ns: u128,
    independent_check_wall_ns: u128,
    retained_state_bytes: usize,
    journal_delta_bytes: usize,
    retained_correct_by_round: [usize; ROUNDS as usize],
}

fn summarize(rows: &[Round], labels: &[TruthLabel]) -> Result<BTreeMap<String, Summary>> {
    let mut result = BTreeMap::<String, Summary>::new();
    for (row, label) in rows.iter().zip(labels) {
        let condition = row.condition.ok_or("summary row missing condition")?;
        let key = format!("{}/{}/{}", condition.name(), row.budget, row.method.name());
        let summary = result.entry(key).or_default();
        summary.rounds += 1;
        match label.target_outcome {
            TargetOutcome::Correct => summary.correct_targets += 1,
            TargetOutcome::Wrong => summary.wrong_targets += 1,
            TargetOutcome::Unresolved => summary.unresolved_targets += 1,
        }
        let retention = label
            .stages
            .get(&Stage::AfterRetention)
            .ok_or("truth label missing retention")?;
        summary.retained_correct_query_rounds += retention.correct.len();
        summary.retained_wrong_query_rounds += retention.wrong.len();
        summary.compaction_lost_correct += label.compaction_lost_correct.len();
        summary.new_correct += label.new_correct.len();
        summary.lost_correct += label.lost_correct.len();
        summary.rejected_reports += row.rejected_reports.len();
        summary.observation_units += usize::from(row.observation_units);
        summary.repair_reads += usize::from(row.repair_reads);
        summary.offered_reads += usize::from(row.offered_reads);
        summary.policy_wall_ns += u128::from(row.policy_wall_ns);
        summary.policy_cpu_ns += u128::from(row.policy_cpu_ns);
        summary.independent_check_wall_ns += u128::from(
            row.independent_check_wall_ns
                .ok_or("summary row missing independent clock")?,
        );
        summary.retained_state_bytes += row.retained_state_bytes;
        summary.journal_delta_bytes += row.journal_delta_bytes;
        summary.retained_correct_by_round[usize::from(row.round)] += retention.correct.len();
    }
    Ok(result)
}

fn report(
    rows: &[Round],
    labels: &[TruthLabel],
    episodes: usize,
    version: ArchiveVersion,
    runtime: &str,
) -> Result<Value> {
    Ok(json!({
        "schema": version.schema(), (version.runtime_key()): runtime, "episodes": episodes, "rounds": rows.len(),
        "summary": summarize(rows, labels)?, "units": UNITS,
    }))
}

fn write_line(mut output: impl Write, value: &(impl Serialize + ?Sized)) -> Result<()> {
    writeln!(output, "{}", encode(value)?)?;
    Ok(())
}

fn read_json<T: DeserializeOwned>(path: &Path) -> Result<T> {
    Ok(serde_json::from_reader(BufReader::new(File::open(path)?))?)
}

fn read_jsonl<T: DeserializeOwned>(path: &Path) -> Result<Vec<T>> {
    BufReader::new(File::open(path)?)
        .lines()
        .map(|line| Ok(serde_json::from_str(&line?)?))
        .collect()
}

fn checksum(path: &Path) -> Result<String> {
    let mut file = File::open(path)?;
    let mut digest = Sha256::new();
    let mut chunk = [0; 16 * 1024];
    loop {
        let size = file.read(&mut chunk)?;
        if size == 0 {
            break;
        }
        digest.update(&chunk[..size]);
    }
    Ok(format!("{:x}", digest.finalize()))
}

fn inventory(root: &Path, inventory: &[&str]) -> Result<BTreeMap<String, String>> {
    inventory
        .iter()
        .map(|&name| Ok((name.to_owned(), checksum(&root.join(name))?)))
        .collect()
}

fn verify_inventory(
    recorded: &BTreeMap<String, String>,
    base: &Path,
    expected: &[&str],
) -> Result<()> {
    let keys: BTreeSet<_> = recorded.keys().map(String::as_str).collect();
    require(
        keys == expected.iter().copied().collect(),
        "source or output inventory differs",
    )?;
    for (name, value) in recorded {
        if checksum(&base.join(name))? != *value {
            return Err(format!("source or output drift: {name}").into());
        }
    }
    Ok(())
}

/// Record a new native campaign. Existing directories are refused.
pub fn campaign(path: &Path, repository: &Path, command: Vec<String>) -> Result<CampaignCounts> {
    let source_sha256 = inventory(repository, NATIVE_SOURCES)?;
    if let Some(parent) = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
    {
        fs::create_dir_all(parent)?;
    }
    fs::create_dir(path)?;
    let mut rows_file = BufWriter::new(File::create_new(path.join("rounds.jsonl"))?);
    let mut truth_file = BufWriter::new(File::create_new(path.join("truth.jsonl"))?);
    let mut headers = Vec::new();
    let mut rows = Vec::new();
    let mut labels = Vec::new();
    for case in design() {
        let (header, mut episode_rows, mut episode_labels) = record_episode(&case)?;
        check_episode(&episode_rows, &episode_labels, &header, case.world)?;
        for (row, label) in episode_rows.iter().zip(&episode_labels) {
            write_line(&mut rows_file, row)?;
            write_line(&mut truth_file, label)?;
        }
        headers.push(header);
        rows.append(&mut episode_rows);
        labels.append(&mut episode_labels);
    }
    rows_file.flush()?;
    truth_file.flush()?;
    write_line(File::create_new(path.join("episodes.json"))?, &headers)?;
    let runtime = concat!("inquiry-boundary ", env!("CARGO_PKG_VERSION"));
    write_line(
        File::create_new(path.join("summary.json"))?,
        &report(
            &rows,
            &labels,
            headers.len(),
            ArchiveVersion::Native,
            runtime,
        )?,
    )?;
    require(
        inventory(repository, NATIVE_SOURCES)? == source_sha256,
        "source drift during campaign",
    )?;
    let manifest = Manifest {
        command,
        source_sha256,
        output_sha256: inventory(path, &ARTIFACTS)?,
    };
    write_line(File::create_new(path.join("manifest.json"))?, &manifest)?;
    Ok(CampaignCounts {
        episodes: headers.len(),
        rounds: rows.len(),
    })
}

fn require_round(actual: &Round, mut expected: Round) -> Result<()> {
    require(
        actual.independent_check_wall_ns.is_some(),
        "missing independent clock",
    )?;
    expected.independent_check_wall_ns = actual.independent_check_wall_ns;
    expected.policy_cpu_ns = actual.policy_cpu_ns;
    expected.policy_wall_ns = actual.policy_wall_ns;
    if *actual != expected {
        let got = serde_json::to_value(actual)?;
        let expected = serde_json::to_value(expected)?;
        let field = got
            .as_object()
            .ok_or("round is not an object")?
            .iter()
            .find(|(key, value)| expected[*key] != **value)
            .map(|(key, _)| key.as_str())
            .unwrap_or("round fields");
        return Err(format!(
            "episode {:?} round {} transition or account differs: {field}",
            actual.episode, actual.round
        )
        .into());
    }
    Ok(())
}

fn replay_with_inventory(
    path: &Path,
    source: &Path,
    version: ArchiveVersion,
) -> Result<ReplayReport> {
    let manifest: Manifest = read_json(&path.join("manifest.json"))?;
    verify_inventory(&manifest.source_sha256, source, &version.source_inventory())?;
    verify_inventory(&manifest.output_sha256, path, &ARTIFACTS)?;
    let stored: Value = read_json(&path.join("summary.json"))?;
    require(
        stored["schema"] == version.schema(),
        "campaign summary schema differs",
    )?;
    let runtime = stored[version.runtime_key()]
        .as_str()
        .ok_or("summary runtime absent")?;
    let headers: Vec<EpisodeHeader> = read_json(&path.join("episodes.json"))?;
    let rows: Vec<Round> = read_jsonl(&path.join("rounds.jsonl"))?;
    let labels: Vec<TruthLabel> = read_jsonl(&path.join("truth.jsonl"))?;
    let cases = design();
    let rounds_per_case = usize::from(ROUNDS);
    require(
        headers.len() == cases.len()
            && rows.len() == cases.len() * rounds_per_case
            && labels.len() == rows.len(),
        "campaign coverage differs",
    )?;
    let worlds: Vec<World> = labels
        .chunks_exact(rounds_per_case)
        .map(|labels| labels[0].world.ok_or("episode truth world absent"))
        .collect::<std::result::Result<_, _>>()?;
    check_coverage(&headers, &worlds)?;
    for (case, header) in cases.iter().zip(&headers) {
        let offset = case.episode * rounds_per_case;
        let actual_rows = &rows[offset..offset + rounds_per_case];
        let actual_labels = &labels[offset..offset + rounds_per_case];
        let (expected_header, expected_rows, expected_labels) = record_episode(case)?;
        require(*header == expected_header, "episode design differs")?;
        check_episode(actual_rows, actual_labels, header, case.world).map_err(|error| {
            format!("episode {} independent check failed: {error}", case.episode)
        })?;
        require(
            actual_labels == expected_labels,
            "campaign truth labels differ",
        )?;
        for (actual, expected) in actual_rows.iter().zip(expected_rows) {
            require_round(actual, expected)?;
        }
    }
    require(
        stored == report(&rows, &labels, headers.len(), version, runtime)?,
        "campaign summary differs",
    )?;
    Ok(ReplayReport {
        episodes: headers.len(),
        rounds: rows.len(),
        transitions_queries_costs_and_custody: "checked",
        // Maintain the historical v1 report envelope for that recorded route.
        independent_history_interventions_and_truth: (!matches!(version, ArchiveVersion::Original))
            .then_some("checked"),
        clocks: "retained, not reproduced",
    })
}

pub fn replay_campaign(path: &Path, repository: &Path) -> Result<ReplayReport> {
    replay_with_inventory(path, repository, ArchiveVersion::Native)
}

/// Check the reviewed historical campaign against its sealed source and semantic records.
pub fn replay_frozen_publication(path: &Path, source_snapshot: &Path) -> Result<ReplayReport> {
    replay_with_inventory(path, source_snapshot, ArchiveVersion::Reviewed)
}

/// Check the original campaign with its v1 summary and sealed source inventory.
pub fn replay_frozen_v1(path: &Path, source_snapshot: &Path) -> Result<ReplayReport> {
    replay_with_inventory(path, source_snapshot, ArchiveVersion::Original)
}
