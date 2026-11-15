use serde_json::json;
use std::fs::{self, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Command, Stdio};

extern crate self as omega_types;
mod execution_record;
#[path = "../omega_engine/crates_rs/omega_replay/src/append_log.rs"]
mod append_log;
#[path = "../omega_engine/crates_rs/omega_replay/src/record_log.rs"]
mod record_log;

use execution_record::{EffectIntent, Tier, UnixSeconds};
use record_log::{Completeness, EffectJournal, EffectRecovery, LogConfig, RecordLog, Served};

const RUN: &str = "ack-crash";
const KEY: &str = "one-local-effect";

fn create(dir: &Path) -> RecordLog {
    RecordLog::create(&dir.join("bundle"), &dir.join("pins"), RUN, LogConfig::default()).unwrap()
}

fn reopen(dir: &Path) -> RecordLog {
    let (log, status) =
        RecordLog::recover(&dir.join("bundle"), &dir.join("pins"), RUN, LogConfig::default()).unwrap();
    assert_eq!(status, Completeness::Complete);
    log
}

fn perform(dir: &Path) {
    let mut file = OpenOptions::new().create(true).append(true).open(dir.join("effects.log")).unwrap();
    file.write_all(b"performed\n").unwrap();
    file.sync_all().unwrap();
}

fn effect_count(dir: &Path) -> usize {
    fs::read_to_string(dir.join("effects.log")).map_or(0, |s| s.lines().count())
}

fn stop_here() -> ! {
    println!("CUT");
    std::io::stdout().flush().unwrap();
    loop {
        std::thread::park();
    }
}

fn child_cut(mode: &str, dir: &Path) -> ! {
    let mut log = create(dir);
    if mode == "keyed" {
        log.append(json!({"kind": "baseline"})).unwrap();
        let _ = log.serve_once::<()>(KEY, || {
            perform(dir);
            stop_here()
        });
        unreachable!("the child stops inside the effect closure");
    }
    let intent = EffectIntent {
        effect_id: format!("{RUN}/0"), run_id: RUN.into(), step_seq: 0,
        effect_type: "append_local_fixture".into(), tier: Tier::Compensable,
        idempotency_key: KEY.into(), input_digest: format!("sha256:{}", "1".repeat(64)),
        wall_start: UnixSeconds(1), arg_labels: vec![json!({"fixture": true})],
        capability_id: "files/test_fixture".into(),
        capability_digest: format!("omegaCanonJcsUtf16v1_sha256:{}", "2".repeat(64)),
        principal: "local-fixture".into(), decision_id: None,
    };
    let mut journal = EffectJournal::new(&mut log);
    journal.intend(&intent).unwrap();
    if mode != "intent-only" { perform(dir); }
    if mode == "stored" {
        journal.store_output(KEY, b"performed\n").unwrap();
    }
    stop_here()
}

fn kill_at_cut(mode: &str, dir: &Path) {
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args(["child", mode]).arg(dir).stdout(Stdio::piped()).spawn().unwrap();
    let mut line = String::new();
    BufReader::new(child.stdout.take().unwrap()).read_line(&mut line).unwrap();
    assert_eq!(line.trim_end(), "CUT");
    child.kill().unwrap();
    assert!(!child.wait().unwrap().success());
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args[1] == "child" { child_cut(&args[2], Path::new(&args[3])); }
    let root = Path::new(&args[1]);
    let none = root.join("no-effect");
    let unrecorded = root.join("effect-before-store");
    let stored = root.join("store-before-outcome");
    let keyed = root.join("keyed-effect-before-ack");
    for (mode, dir) in [("intent-only", &none), ("unrecorded", &unrecorded), ("stored", &stored), ("keyed", &keyed)] {
        kill_at_cut(mode, dir);
    }
    for rel in ["bundle/segments/ack-crash.000000.jsonl", "pins/ack-crash.head.json"] {
        assert_eq!(fs::read(none.join(rel)).unwrap(), fs::read(unrecorded.join(rel)).unwrap());
    }
    assert_eq!((effect_count(&none), effect_count(&unrecorded)), (0, 1));
    for dir in [&none, &unrecorded] {
        let mut log = reopen(dir);
        let result = EffectJournal::new(&mut log).recover(UnixSeconds(2)).unwrap();
        assert_eq!(result, vec![EffectRecovery::Orphan { effect_id: format!("{RUN}/0") }]);
        println!("{} effect_count={} journal={result:?} same_pin_and_segment=true", dir.file_name().unwrap().to_string_lossy(), effect_count(dir));
    }
    let mut log = reopen(&stored);
    let mut journal = EffectJournal::new(&mut log);
    let result = journal.recover(UnixSeconds(2)).unwrap();
    assert!(matches!(result.as_slice(), [EffectRecovery::RecoveredFromStore { .. }]));
    let second = journal.recover(UnixSeconds(3)).unwrap();
    assert!(matches!(second.as_slice(), [EffectRecovery::Completed { .. }]));
    assert_eq!(effect_count(&stored), 1);
    println!("stored effect_count=1 recovery={result:?} second={second:?}");
    let mut log = reopen(&keyed);
    assert_eq!(effect_count(&keyed), 1);
    assert_eq!(log.records().count(), 1);
    let retried = log.serve_once::<()>(KEY, || {
        perform(&keyed);
        Ok(json!({"performed": true}))
    }).unwrap();
    assert!(matches!(retried, Served::Executed(_)));
    let repeated = log.serve_once::<()>(KEY, || panic!("durably acknowledged request executed again")).unwrap();
    assert!(matches!(repeated, Served::Stored(_)));
    assert_eq!(effect_count(&keyed), 2);
    println!("keyed effect_count_before_retry=1 after_retry=2 first_retry=Executed second_retry=Stored");
}
