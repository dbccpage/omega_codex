//! EXE-02 acceptance: the record log with an independently retained head.
//! Crashes are injected by stopping between the documented steps.
//! AuthorityEffect: None.

use omega_replay::append_log::{run_genesis_sha256, AppendLogV1};
use omega_replay::record_log::{
    timestamp_request, Completeness, EffectJournal, EffectRecovery, LogConfig, RecordLog, RequestReadback, ServeError, Served, LOG_DOMAIN,
};
use omega_types::execution_record::{idempotency_key, EffectIntent, Tier, UnixSeconds};
use serde_json::{json, Value};
use std::fs;
use std::path::{Path, PathBuf};

struct Dirs {
    _tmp: tempfile::TempDir,
    bundle: PathBuf,
    pins: PathBuf,
}

fn dirs() -> Dirs {
    let tmp = tempfile::tempdir().unwrap();
    let bundle = tmp.path().join("bundle");
    let pins = tmp.path().join("pins");
    Dirs { bundle, pins, _tmp: tmp }
}

fn config() -> LogConfig {
    LogConfig { blob_threshold: 256, segment_max_records: 4, witness_every: 2 }
}

fn three(d: &Dirs, run: &str) -> RecordLog {
    let mut log = RecordLog::create(&d.bundle, &d.pins, run, config()).unwrap();
    for step in 0..3 {
        log.append(json!({"step": step})).unwrap();
    }
    log
}

fn segment(d: &Dirs, run: &str, n: u64) -> PathBuf {
    d.bundle.join("segments").join(format!("{run}.{n:06}.jsonl"))
}

fn recover(d: &Dirs, run: &str) -> Result<Completeness, String> {
    RecordLog::recover(&d.bundle, &d.pins, run, config()).map(|(_, c)| c).map_err(|r| r.code.to_owned())
}

fn rewrite(path: &Path, f: impl FnOnce(&mut Vec<String>)) {
    let mut lines: Vec<String> = fs::read_to_string(path).unwrap().lines().map(str::to_owned).collect();
    f(&mut lines);
    fs::write(path, lines.join("\n") + "\n").unwrap();
}

#[test]
fn a_complete_log_matches_its_pin_and_returns_len_and_head() {
    let d = dirs();
    let mut log = three(&d, "run-a");
    let ack = log.append(json!({"step": 3})).unwrap();
    // segment_max_records = 4: the fourth record went on segment 0.
    assert_eq!((ack.segment, ack.len), (0, 4));
    assert_eq!(ack.head, ack.record.record_sha256);
    drop(log);
    assert_eq!(recover(&d, "run-a").unwrap(), Completeness::Complete);
}

#[test]
fn middle_substitution_and_middle_deletion_fail_the_chain() {
    let d = dirs();
    drop(three(&d, "run-a"));
    let path = segment(&d, "run-a", 0);
    let original = fs::read_to_string(&path).unwrap();
    rewrite(&path, |lines| lines[1] = lines[1].replace("\"step\":1", "\"step\":9"));
    assert_eq!(recover(&d, "run-a").unwrap_err(), "LOG_CHAIN_VIOLATION");
    fs::write(&path, &original).unwrap();
    rewrite(&path, |lines| {
        lines.remove(1);
    });
    assert_eq!(recover(&d, "run-a").unwrap_err(), "LOG_CHAIN_VIOLATION");
}

#[test]
fn suffix_deletion_fails_the_head_pin() {
    let d = dirs();
    drop(three(&d, "run-a"));
    rewrite(&segment(&d, "run-a", 0), |lines| {
        lines.pop();
        lines.pop();
    });
    assert_eq!(recover(&d, "run-a").unwrap_err(), "LOG_HEAD_MISMATCH");
}

#[test]
fn whole_log_substitution_fails_the_genesis_root_and_the_pin() {
    let d = dirs();
    drop(three(&d, "run-a"));
    let other = dirs();
    drop(three(&other, "run-b"));
    // Another run's log under this run's name: refused at line 1.
    fs::copy(segment(&other, "run-b", 0), segment(&d, "run-a", 0)).unwrap();
    assert_eq!(recover(&d, "run-a").unwrap_err(), "LOG_CHAIN_VIOLATION");
    // A rebuilt log of this run, same length, other content: the root
    // verifies, the retained pin does not.
    fs::remove_file(segment(&d, "run-a", 0)).unwrap();
    let path = segment(&d, "run-a", 0);
    let root = run_genesis_sha256(LOG_DOMAIN, b"run-a", b"segment:0").unwrap();
    let (mut forged, _) = AppendLogV1::open_with_genesis(path, root).unwrap();
    for step in 0..3 {
        forged.append(json!({"step": step + 100})).unwrap();
    }
    assert_eq!(recover(&d, "run-a").unwrap_err(), "LOG_HEAD_MISMATCH");
}

#[test]
fn crash_between_append_and_checkpoint_is_recoverable_partial() {
    let d = dirs();
    let mut log = three(&d, "run-a");
    let torn = log.append_unacknowledged(json!({"step": 3})).unwrap();
    drop(log); // crash: fsynced, never checkpointed, never acknowledged
    match recover(&d, "run-a").unwrap() {
        Completeness::RecoverablePartial { unacknowledged } => assert_eq!(unacknowledged, vec![torn]),
        other => panic!("{other:?}"),
    }
}

#[test]
fn no_pin_is_unverifiable_never_complete() {
    let d = dirs();
    drop(three(&d, "run-a"));
    fs::remove_file(d.pins.join("run-a.head.json")).unwrap();
    let c = recover(&d, "run-a").unwrap();
    assert_eq!(c, Completeness::Unverifiable);
    assert_eq!(c.as_str(), "UNVERIFIABLE");
}

#[test]
fn crash_after_checkpoint_before_response_returns_the_stored_outcome() {
    let d = dirs();
    let mut log = RecordLog::create(&d.bundle, &d.pins, "run-a", config()).unwrap();
    let mut runs = 0;
    let (first, executed) = log.execute_once("req-1", || {
        runs += 1;
        json!({"answer": 7})
    }).unwrap();
    assert!(executed);
    drop(log); // crash before the response left
    let (mut log, c) = RecordLog::recover(&d.bundle, &d.pins, "run-a", config()).unwrap();
    assert_eq!(c, Completeness::Complete);
    let (retry, executed) = log.execute_once("req-1", || {
        runs += 1;
        json!({"answer": 8})
    }).unwrap();
    assert!(!executed);
    assert_eq!((retry, runs), (first, 1));
}

fn intent(run: &str, step: u64) -> EffectIntent {
    EffectIntent {
        effect_id: format!("{run}/{step}"),
        run_id: run.into(),
        step_seq: step,
        effect_type: "write_file".into(),
        tier: Tier::Compensable,
        idempotency_key: idempotency_key(run, step, "write_file").unwrap(),
        input_digest: format!("sha256:{}", "1".repeat(64)),
        wall_start: UnixSeconds(1),
        arg_labels: vec![json!({"capacity":"BOOL","integrity":"TRUSTED","sources":[{"kind":"USER_PROMPT"}]})],
        capability_id: "files/write_file".into(),
        capability_digest: format!("omegaCanonJcsUtf16v1_sha256:{}", "ab".repeat(32)),
        principal: "alice".into(),
        decision_id: None,
    }
}

#[test]
fn crash_after_effect_before_outcome_is_an_orphan_never_a_success() {
    let d = dirs();
    let mut log = RecordLog::create(&d.bundle, &d.pins, "run-a", config()).unwrap();
    let mut j = EffectJournal::new(&mut log);
    j.intend(&intent("run-a", 0)).unwrap();
    // the effect runs; the host crashes before storing or observing it
    drop(log);
    let (mut log, _) = RecordLog::recover(&d.bundle, &d.pins, "run-a", config()).unwrap();
    let report = EffectJournal::new(&mut log).recover(UnixSeconds(2)).unwrap();
    assert_eq!(report, vec![EffectRecovery::Orphan { effect_id: "run-a/0".into() }]);
}

#[test]
fn crash_after_the_store_recovers_without_a_duplicate_effect() {
    let d = dirs();
    let mut log = RecordLog::create(&d.bundle, &d.pins, "run-a", config()).unwrap();
    let mut effects = 0;
    let i = intent("run-a", 0);
    {
        let mut j = EffectJournal::new(&mut log);
        j.intend(&i).unwrap();
        effects += 1;
        j.store_output(&i.idempotency_key, b"wrote 3 bytes").unwrap();
    }
    drop(log); // crash before the outcome row
    let (mut log, _) = RecordLog::recover(&d.bundle, &d.pins, "run-a", config()).unwrap();
    let mut j = EffectJournal::new(&mut log);
    let report = j.recover(UnixSeconds(2)).unwrap();
    assert!(matches!(&report[..], [EffectRecovery::RecoveredFromStore { .. }]), "{report:?}");
    assert_eq!(effects, 1);
    // A second store under the same key is refused, and the next scan sees
    // the recovered outcome as completed.
    assert_eq!(j.store_output(&i.idempotency_key, b"again").unwrap_err().code, "LOG_EFFECT_STORED");
    assert_eq!(j.recover(UnixSeconds(3)).unwrap(), vec![EffectRecovery::Completed { effect_id: "run-a/0".into() }]);
}

#[test]
fn a_blob_whose_bytes_do_not_match_its_digest_is_refused() {
    let d = dirs();
    let mut log = RecordLog::create(&d.bundle, &d.pins, "run-a", config()).unwrap();
    let big = json!({"text": "x".repeat(1000)});
    let ack = log.append(big.clone()).unwrap();
    assert_eq!(ack.record.payload["kind"], "blob");
    let digest = ack.record.payload["digest"].as_str().unwrap().to_owned();
    let back: Value = serde_json::from_slice(&log.blob(&digest).unwrap()).unwrap();
    assert_eq!(back, big);
    fs::write(d.bundle.join("blobs").join(&digest[7..]), b"tampered").unwrap();
    assert_eq!(log.blob(&digest).unwrap_err().code, "LOG_BLOB_DIGEST_MISMATCH");
}

#[test]
fn a_rolled_over_segment_naming_the_wrong_previous_head_is_refused() {
    let d = dirs();
    let mut log = three(&d, "run-a");
    log.append(json!({"step": 3})).unwrap();
    let ack = log.append(json!({"step": 4})).unwrap();
    assert_eq!(ack.segment, 1, "the fifth record rolled over");
    drop(log);
    assert_eq!(recover(&d, "run-a").unwrap(), Completeness::Complete);
    // Rebuild segment 1 with a link that names a wrong head.
    let path = segment(&d, "run-a", 1);
    fs::remove_file(&path).unwrap();
    let root = run_genesis_sha256(LOG_DOMAIN, b"run-a", b"segment:1").unwrap();
    let (mut forged, _) = AppendLogV1::open_with_genesis(path, root).unwrap();
    forged
        .append(json!({"kind":"segment_start","previous_segment":0,"previous_len":4,"previous_head":"0".repeat(64)}))
        .unwrap();
    forged.append(json!({"step": 4})).unwrap();
    assert_eq!(recover(&d, "run-a").unwrap_err(), "LOG_SEGMENT_LINK");
}

#[test]
fn the_head_is_queued_as_an_rfc3161_request() {
    let head = "ab".repeat(32);
    let req = timestamp_request(&head, 2).unwrap();
    let mut want = vec![0x30, 0x3c, 0x02, 0x01, 0x01, 0x30, 0x31, 0x30, 0x0d, 0x06, 0x09];
    want.extend([0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04, 0x20]);
    want.extend([0xab; 32]);
    want.extend([0x02, 0x01, 0x02, 0x01, 0x01, 0xff]);
    assert_eq!(req, want);
    assert_eq!(timestamp_request(&head, 0x80).unwrap()[56..60], [0x02, 0x02, 0x00, 0x80]);
    let d = dirs();
    drop(three(&d, "run-a")); // witness_every = 2: the second record queued one
    let queued: Vec<_> = fs::read_dir(d.pins.join("witness")).unwrap().collect();
    assert_eq!(queued.len(), 1);
}

#[test]
fn the_pin_may_not_live_inside_the_bundle() {
    let d = dirs();
    let inside = d.bundle.join("pins");
    assert_eq!(RecordLog::create(&d.bundle, &inside, "run-a", config()).err().unwrap().code, "LOG_PIN_INSIDE_BUNDLE");
}

#[test]
fn failed_checkpoint_publication_never_acknowledges_the_append() {
    let d = dirs();
    let mut log = RecordLog::create(&d.bundle, &d.pins, "blocked", config()).unwrap();
    let path = d.pins.join("blocked.head.json");
    fs::create_dir(&path).unwrap();
    let error = log.append(json!({"step": 1})).unwrap_err();
    assert_eq!(error.code, "LOG_IO");
    fs::remove_dir(path).unwrap();
    drop(log);
    assert_eq!(recover(&d, "blocked").unwrap(), Completeness::Unverifiable);
}

#[test]
fn checkpoint_replacement_handles_unicode_and_extended_length_paths() {
    let d = dirs();
    let pins = d.pins.join(format!("observer-é𝄞-{}", "x".repeat(120))).join("y".repeat(120));
    let mut log = RecordLog::create(&d.bundle, &pins, "unicode", config()).unwrap();
    log.append(json!({"step": 1})).unwrap();
    let second = log.append(json!({"step": 2})).unwrap();
    drop(log);
    let (recovered, completeness) = RecordLog::recover(&d.bundle, &pins, "unicode", config()).unwrap();
    assert_eq!(completeness, Completeness::Complete);
    assert_eq!(recovered.records().last().unwrap().record_sha256, second.head);
}

#[test]
fn pending_effect_holds_across_restart_until_readback() {
    let d = dirs();
    let binding = json!({"path": "/effect", "input_sha256": "input-a"});
    let mut effects = 0;
    let first_head = {
        let mut log = RecordLog::create(&d.bundle, &d.pins, "run-a", config()).unwrap();
        let result = log.serve_bound_once("key", &binding, || {
            effects += 1;
            Err::<Value, _>("outcome lost")
        });
        assert!(matches!(result, Err(ServeError::Execute("outcome lost"))));
        log.pending_request("key", &binding).unwrap().unwrap()
    };
    let (mut log, completeness) = RecordLog::recover(&d.bundle, &d.pins, "run-a", config()).unwrap();
    assert_eq!(completeness, Completeness::Complete);
    let result = log.serve_bound_once::<()>("key", &binding, || panic!("pending request executed again"));
    assert!(matches!(result, Err(ServeError::Log(ref e)) if e.code == "LOG_REQUEST_PENDING"));
    assert_eq!(
        log.resolve_pending("key", &binding, "wrong-attempt", RequestReadback::DidNotExecute).unwrap_err().code,
        "LOG_REQUEST_ATTEMPT_MISMATCH"
    );
    let result = log.serve_bound_once::<()>("key", &json!({"path": "/other"}), || panic!("key reused"));
    assert!(matches!(result, Err(ServeError::Log(ref e)) if e.code == "LOG_REQUEST_KEY_REUSED"));
    log.resolve_pending("key", &binding, &first_head, RequestReadback::Completed(json!({"effect": 1}))).unwrap();
    drop(log);
    let (mut log, _) = RecordLog::recover(&d.bundle, &d.pins, "run-a", config()).unwrap();
    let stored = log.serve_bound_once::<()>("key", &binding, || panic!("confirmed effect executed again")).unwrap();
    assert!(matches!(stored, Served::Stored(ref row) if row.outcome == json!({"effect": 1})));
    assert_eq!(effects, 1);
}

#[test]
fn verified_absence_releases_only_the_named_attempt() {
    let d = dirs();
    let mut log = RecordLog::create(&d.bundle, &d.pins, "run-a", config()).unwrap();
    let _ = log.serve_once("key", || Err::<Value, _>("dispatch unavailable"));
    let marker = log.pending_request("key", &Value::Null).unwrap().unwrap();
    log.resolve_pending("key", &Value::Null, &marker, RequestReadback::DidNotExecute).unwrap();
    assert_eq!(log.pending_request("key", &Value::Null).unwrap(), None);
    let (_, executed) = log.execute_once("key", || json!({"effect": 1})).unwrap();
    assert!(executed);
    assert!(log.resolve_pending("key", &Value::Null, &marker, RequestReadback::DidNotExecute).is_err());
}

#[test]
fn uncheckpointed_request_outcome_requires_recovery_before_serving() {
    for rollover in [false, true] {
        let d = dirs();
        let mut log = if rollover {
            three(&d, "run-a")
        } else {
            RecordLog::create(&d.bundle, &d.pins, "run-a", config()).unwrap()
        };
        let _ = log.serve_once("key", || Err::<Value, _>("outcome interrupted"));
        let tail = log.append_unacknowledged(json!({
            "kind": "request", "request_key": "key", "outcome": {"effect": 1},
        })).unwrap();
        let result = log.serve_once::<()>("key", || panic!("uncheckpointed outcome dispatched"));
        assert!(matches!(result, Err(ServeError::Log(ref e)) if e.code == "LOG_CHECKPOINT_REQUIRED"));
        drop(log);
        let (mut log, status) = RecordLog::recover(&d.bundle, &d.pins, "run-a", config()).unwrap();
        assert_eq!(status, Completeness::RecoverablePartial { unacknowledged: vec![tail.clone()] });
        let ack = log.checkpoint(tail).unwrap();
        assert_eq!(ack.segment, u64::from(rollover));
        assert!(matches!(
            log.serve_once::<()>("key", || panic!("recovered outcome dispatched")).unwrap(),
            Served::Stored(_)
        ));
    }
}
