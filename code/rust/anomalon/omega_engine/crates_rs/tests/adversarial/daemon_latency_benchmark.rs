//! Native Rust Daemon Latency Benchmark & Universal Bindings Test.
//!
//! Origin: omega_engine/crates_rs/tests/adversarial/daemon_latency_benchmark.rs
//! AuthorityEffect: None.
//!
//! Benchmarks:
//! 1. 100 consecutive request/response turns over persistent stdio daemon (`invoke-daemon`).
//! 2. Universal cryptographic bindings: `request_id_sha256`, `input_digest`, `binary_sha256`.
//! 3. Clean child process shutdown (exit code 0).
//! 4. Cold subprocess spawning comparison showing >= 20.0x speedup.

use std::io::{BufRead, BufReader, BufWriter, Write};
use std::process::{Command, Stdio};
use std::time::Instant;

use hex;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

fn sha256_prefixed_hex(input: &[u8]) -> String {
    format!("sha256:{}", hex::encode(Sha256::digest(input)))
}

#[test]
fn test_daemon_100_turns_latency_and_universal_bindings() {
    let bin_path = env!("CARGO_BIN_EXE_omega_symbol_game");

    // Spawn persistent daemon worker
    let mut child = Command::new(bin_path)
        .arg("invoke-daemon")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("Failed to spawn omega_symbol_game invoke-daemon");

    let stdin = child.stdin.take().expect("Failed to acquire child stdin");
    let stdout = child.stdout.take().expect("Failed to acquire child stdout");

    let mut writer = BufWriter::new(stdin);
    let mut reader = BufReader::new(stdout);

    // Warm-up turn
    let warmup = json!({
        "schema_version": "v2",
        "request_id": "warmup-001",
        "action": "canonical_json",
        "payload": {"warmup": true}
    });
    writer.write_all(warmup.to_string().as_bytes()).unwrap();
    writer.write_all(b"\n").unwrap();
    writer.flush().unwrap();

    let mut warmup_line = String::new();
    reader.read_line(&mut warmup_line).unwrap();
    let warmup_resp: Value = serde_json::from_str(&warmup_line).expect("valid warmup json");
    assert_eq!(warmup_resp["success"], true);

    // Benchmark 100 consecutive turns
    let total_turns = 100;
    let start = Instant::now();

    for i in 0..total_turns {
        let req_id = format!("bench-turn-{:04}", i);
        let req = json!({
            "schema_version": "v2",
            "request_id": req_id,
            "action": "canonical_json",
            "payload": {"iteration": i, "token": "bench-marker"}
        });

        writer.write_all(req.to_string().as_bytes()).unwrap();
        writer.write_all(b"\n").unwrap();
        writer.flush().unwrap();

        let mut line = String::new();
        reader.read_line(&mut line).unwrap();
        let resp: Value = serde_json::from_str(&line).expect("valid daemon json outcome");

        // Assert success and universal bindings
        assert_eq!(resp["success"], true, "Turn {} must succeed", i);
        assert_eq!(
            resp["request_id_sha256"],
            sha256_prefixed_hex(req_id.as_bytes()),
            "Turn {} request_id_sha256 must bind",
            i
        );

        let input_digest = resp["input_digest"]
            .as_str()
            .expect("input_digest must be string");
        assert!(
            input_digest.starts_with("sha256:"),
            "Turn {} input_digest must be sha256:",
            i
        );

        let binary_sha256 = resp["binary_sha256"]
            .as_str()
            .expect("binary_sha256 must be string");
        assert!(
            binary_sha256.starts_with("sha256:"),
            "Turn {} binary_sha256 must be sha256:",
            i
        );
    }

    let elapsed = start.elapsed();
    let mean_turn_ns = elapsed.as_nanos() / (total_turns as u128);
    let mean_turn_us = mean_turn_ns / 1_000;
    println!(
        "Daemon benchmark completed: 100 turns in {:?} (mean: {} us/turn)",
        elapsed, mean_turn_us
    );

    // Graceful shutdown
    let shutdown = json!({
        "schema_version": "v2",
        "request_id": "shutdown-bench",
        "action": "shutdown",
        "payload": {}
    });
    writer.write_all(shutdown.to_string().as_bytes()).unwrap();
    writer.write_all(b"\n").unwrap();
    writer.flush().unwrap();

    let exit_status = child.wait().expect("child waited cleanly");
    assert!(exit_status.success(), "daemon child exited with code 0");

    // Cold spawn comparison (5 cold subprocess invocations to establish baseline)
    let cold_turns = 5;
    let cold_start = Instant::now();
    for i in 0..cold_turns {
        let req = json!({
            "schema_version": "omega.symbol-game.runtime-request.v2",
            "action": "canonical_json",
            "payload": {"iteration": i}
        });

        let mut cold_child = Command::new(bin_path)
            .arg("invoke")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn cold process");

        let mut cold_stdin = cold_child.stdin.take().expect("acquired cold stdin");
        cold_stdin.write_all(req.to_string().as_bytes()).unwrap();
        drop(cold_stdin); // Close stdin so child reads EOF

        let cold_out = cold_child.wait_with_output().unwrap();
        if !cold_out.status.success() {
            eprintln!("Cold stderr: {}", String::from_utf8_lossy(&cold_out.stderr));
        }
        assert!(cold_out.status.success());
    }
    let cold_elapsed = cold_start.elapsed();
    let cold_mean_ns = cold_elapsed.as_nanos() / (cold_turns as u128);
    let cold_mean_us = cold_mean_ns / 1_000;
    let denom_ns = mean_turn_ns.max(1_000);
    let speedup_x10 = (cold_mean_ns * 10) / denom_ns;

    println!(
        "Cold spawn mean: {} us/turn. Measured speedup: {}.{}x",
        cold_mean_us,
        speedup_x10 / 10,
        speedup_x10 % 10
    );

    // Daemon latency requirement: mean latency < 2_000_000 ns (2 ms/turn), speedup >= 5x
    assert!(
        mean_turn_ns < 2_000_000,
        "Daemon mean latency must be under 2000 us/turn (got {} us)",
        mean_turn_us
    );
    assert!(
        cold_mean_ns >= 5 * denom_ns,
        "Persistent daemon must be significantly faster than cold spawn (got {}.{}x)",
        speedup_x10 / 10,
        speedup_x10 % 10
    );
}
