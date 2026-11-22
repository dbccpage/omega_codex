//! Port of the Python tests for `wdp.standalone_calculi`:
//! unit/test_standalone_calculi_unit.py, unit/test_receipt_verifier_evidence_boundary.py,
//! integration/test_m5_standalone_calculi_pipeline.py, integration/test_m5_lean_receipt_parity.py,
//! e2e/test_e2e_m5_prime_triad_full_lifecycle.py, the standalone-calculi parts of
//! mutation/test_tier5_adversarial_genesis_calculi_po.py, test_adversarial_m5_genesis_and_router_mutations.py,
//! test_adversarial_challenger_iter2_stress.py and test_adversarial_challenger_iter2_poset_simplex_stress.py.
//!
//! Not ported: float/bool injection cases (the Rust types cannot carry a float
//! or bool in those roles), malformed-edge cases (a path is `&[(&str, &str)]`),
//! and integration/test_receipt_verifier_lean_binding.py (needs the Lean
//! toolchain and the Python checker script).

use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use omega_codex_kernels::wdp_standalone_calculi::axiom_auditor::*;
use omega_codex_kernels::wdp_standalone_calculi::calculi::*;
use omega_codex_kernels::wdp_standalone_calculi::dual_witness_lps::*;
use omega_codex_kernels::wdp_standalone_calculi::lean_text::*;
use omega_codex_kernels::wdp_standalone_calculi::prime_triad_router::*;
use omega_codex_kernels::wdp_standalone_calculi::pyjson::{dumps_sorted, parse, Json};
use omega_codex_kernels::wdp_standalone_calculi::receipt_verifiers::*;
use omega_codex_kernels::wdp_standalone_calculi::sha256::sha256_hex;
use omega_codex_kernels::wdp_standalone_calculi::witnessed_reasoning::*;
use omega_codex_kernels::wdp_standalone_calculi::RefusalCode;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

// ---------------------------------------------------------------- helpers

fn q(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}
fn qi(n: i64) -> BigRational {
    q(n, 1)
}
fn bi(n: i64) -> BigInt {
    BigInt::from(n)
}
fn v(xs: &[i64]) -> Vec<BigRational> {
    xs.iter().map(|&x| qi(x)).collect()
}
fn m(rows: &[&[i64]]) -> Vec<Vec<BigRational>> {
    rows.iter().map(|r| v(r)).collect()
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|p| p.join("lakefile.toml").is_file())
        .expect("repository root containing lakefile.toml")
        .to_path_buf()
}

fn tmp_dir(name: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join("port_sc").join(name);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn write(path: &Path, text: &str) {
    if let Some(p) = path.parent() {
        std::fs::create_dir_all(p).unwrap();
    }
    std::fs::write(path, text.as_bytes()).unwrap();
}

fn write_json(path: &Path, value: &Json) {
    write(path, &dumps_sorted(value).unwrap());
}

fn sha_file(path: &Path) -> String {
    sha256_hex(&std::fs::read(path).unwrap())
}

fn strs(xs: &[&str]) -> Json {
    Json::Array(xs.iter().map(|s| Json::str(*s)).collect())
}

fn deps(pairs: &[(&str, &[&str])]) -> Json {
    Json::object(pairs.iter().map(|(k, ax)| (k.to_string(), strs(ax))))
}

/// A source-bound receipt object.
fn bound(source: &str, sha: &str, allowed: Json, dependencies: Json) -> Vec<(String, Json)> {
    let n = dependencies.as_object().map_or(0, |o| o.len()) as i64;
    vec![
        ("verified".into(), Json::Bool(true)),
        ("source".into(), Json::str(source)),
        ("source_sha256".into(), Json::str(sha)),
        ("theorems_checked".into(), Json::int(n)),
        ("allowed_axioms".into(), allowed),
        ("dependencies".into(), dependencies),
    ]
}

fn obj(mut fields: Vec<(String, Json)>, extra: Vec<(&str, Json)>) -> Json {
    for (k, val) in extra {
        fields.retain(|(kk, _)| kk != k);
        fields.push((k.to_string(), val));
    }
    Json::Object(fields)
}

fn packet(curv: Option<BigRational>) -> Packet {
    Packet {
        authority_effect: Some("None".into()),
        step_curvature: curv,
        ..Packet::default()
    }
}

fn budgets(fuel: i64, curv: BigRational, loss: i64) -> Budgets {
    Budgets {
        max_fuel: Some(bi(fuel)),
        max_curvature: Some(curv),
        max_loss: Some(bi(loss)),
    }
}

// ---------------------------------------------------------------- sha256 / json

#[test]
fn sha256_fips_vectors() {
    assert_eq!(sha256_hex(b""), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    assert_eq!(sha256_hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    assert_eq!(
        sha256_hex(&vec![b'a'; 1_000_000]),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );
}

#[test]
fn pyjson_round_trip_and_python_layout() {
    let v = parse(r#"{"b": [1, {"x": []}], "a": {}, "s": "é\u007f\"\n😀", "b": 2}"#).unwrap();
    // Repeated key keeps first position, last value (as a Python dict).
    assert_eq!(v.get("b"), Some(&Json::int(2)));
    assert_eq!(
        dumps_sorted(&v).unwrap(),
        "{\"a\": {}, \"b\": 2, \"s\": \"\\u00e9\\u007f\\\"\\n\\ud83d\\ude00\"}"
    );
    assert!(parse("[1.5]").is_ok());
    assert!(dumps_sorted(&parse("[1.5]").unwrap()).is_err());
    assert!(parse("{}x").is_err());
    assert!(parse("\"\\ud800\"").is_err());
    assert!(parse("\"a\tb\"").is_err());
}

// ---------------------------------------------------------------- router

#[test]
fn prime_triad_completed_routing() {
    let p = Packet {
        step_loss_dim: Some(bi(1)),
        ..packet(Some(q(1, 10)))
    };
    let r = route_packet(&p, &[("root", "node1"), ("node1", "node2")], &budgets(10, qi(5), 10)).unwrap();
    assert_eq!(r.final_state, TerminalControlState::Completed);
    assert_eq!(r.fuel_used, bi(2));
    assert_eq!(r.total_curvature, q(2, 10));
    // Digest is SHA-256 of the Python json.dumps(sort_keys=True) payload.
    let expected = sha256_hex(
        br#"{"discarded_dim": 2, "fuel_used": 2, "path": [["root", "node1"], ["node1", "node2"]], "total_curvature": "1/5"}"#,
    );
    assert_eq!(r.receipt_digest, expected);
}

#[test]
fn prime_triad_anti_cheat_halting_laws() {
    let b = budgets(10, qi(2), 10);
    let e = route_packet(&packet(Some(qi(3))), &[("n1", "n2"), ("n2", "n3")], &b).unwrap_err();
    assert_eq!(e.code(), RefusalCode::BudgetExhausted);
    let e = route_packet(&packet(Some(q(1, 10))), &[("n1", "n2"), ("n2", "n1"), ("n1", "n3")], &b).unwrap_err();
    assert_eq!(e.code(), RefusalCode::NotRetained);
    let auth = Packet {
        authority_effect: Some("PROVED".into()),
        ..Packet::default()
    };
    let e = route_packet(&auth, &[("n1", "n2")], &b).unwrap_err();
    assert_eq!(e.code(), RefusalCode::ScopeViolation);
    assert_eq!(e.halted.unwrap().final_state, TerminalControlState::RefusedAuthority);
}

#[test]
fn prime_triad_loop_traps() {
    let b = budgets(100, qi(10), 50);
    let p = packet(Some(q(1, 100)));
    let cases: &[(&[(&str, &str)], &str)] = &[
        (&[("n1", "n1")], "n1"),
        (&[("n1", "n2"), ("n2", "n1")], "n1"),
        (&[("a", "b"), ("b", "c"), ("c", "d"), ("d", "a")], "a"),
        (&[("a", "b"), ("b", "c"), ("c", "b"), ("b", "d")], "b"),
        (&[("A", "B"), ("B", "B"), ("B", "C")], "B"),
        (&[("A", "B"), ("B", "C"), ("C", "C")], "C"),
        (&[("A", "B"), ("B", "C"), ("C", "A")], "A"),
        (&[("A", "B"), ("B", "C"), ("C", "D"), ("D", "E"), ("E", "A")], "A"),
        (&[("A", "B"), ("B", "C"), ("C", "D"), ("D", "B")], "B"),
        (&[("A", "B"), ("B", "C"), ("C", "A"), ("A", "D")], "A"),
    ];
    for (path, node) in cases {
        let e = route_packet(&p, path, &b).unwrap_err();
        assert_eq!(e.code(), RefusalCode::NotRetained, "{path:?}");
        assert!(e.message().contains(&format!("Loop trap detected at node '{node}'")), "{path:?}: {}", e.message());
        assert_eq!(e.halted.unwrap().final_state, TerminalControlState::HaltedLoop);
    }
}

#[test]
fn prime_triad_disconnected_transitions() {
    let b = budgets(100, qi(10), 50);
    let p = packet(Some(q(1, 10)));
    let e = route_packet(&p, &[("A", "B"), ("C", "D")], &b).unwrap_err();
    assert_eq!(e.code(), RefusalCode::InvalidInput);
    assert!(e.message().contains("Disconnected path transition from 'B' to 'C'"));
    let e = route_packet(&p, &[("A", "B"), ("B", "C"), ("X", "Y")], &b).unwrap_err();
    assert!(e.message().contains("Disconnected path transition from 'C' to 'X'"));
    assert!(e.halted.is_none());
}

#[test]
fn prime_triad_budget_laws_with_messages() {
    // Law 1
    let e = route_packet(&packet(Some(q(2, 5))), &[("a", "b"), ("b", "c"), ("c", "d")], &budgets(10, q(1, 2), 50))
        .unwrap_err();
    assert_eq!(e.code(), RefusalCode::BudgetExhausted);
    assert!(e.message().contains("Curvature budget depleted"));
    // Law 2
    let e = route_packet(&packet(Some(q(1, 100))), &[("a", "b"), ("b", "c"), ("c", "d")], &budgets(2, qi(10), 50))
        .unwrap_err();
    assert!(e.message().contains("fuel budget exhausted (3 > 2)"));
    assert_eq!(e.halted.unwrap().final_state, TerminalControlState::HaltedFuel);
    // Law 4
    let p = Packet {
        step_loss_dim: Some(bi(10)),
        ..packet(Some(q(1, 10)))
    };
    let e = route_packet(&p, &[("a", "b"), ("b", "c"), ("c", "d")], &budgets(10, qi(10), 25)).unwrap_err();
    assert!(e.message().contains("Loss ledger overflow (30 > 25)"));
    // Law 5
    for bad in ["PROVED", "CertifiedAxiom", "CosmicAuthority", "None "] {
        let p = Packet {
            authority_effect: Some(bad.into()),
            ..Packet::default()
        };
        let e = route_packet(&p, &[("a", "b")], &budgets(10, qi(10), 10)).unwrap_err();
        assert_eq!(e.code(), RefusalCode::ScopeViolation);
        assert!(e.message().contains("Authority laundering rejected"));
    }
    // Law 6
    let p = Packet {
        unpaid_interface: true,
        ..packet(None)
    };
    let e = route_packet(&p, &[("a", "b")], &budgets(10, qi(10), 10)).unwrap_err();
    assert_eq!(e.code(), RefusalCode::CertificateMismatch);
    assert!(e.message().contains("Unpaid interface: missing receipt / certificate"));
    // Router struct entry point.
    assert!(PrimeTriadRouter::new()
        .route_packet(&packet(None), &[("a", "b")], &Budgets::default())
        .is_ok());
}

#[test]
fn e2e_prime_triad_routing_and_certification() {
    let p = Packet {
        step_loss_dim: Some(bi(1)),
        ..packet(Some(q(1, 20)))
    };
    let r = route_packet(&p, &[("v0", "v1"), ("v1", "v2"), ("v2", "v3"), ("v3", "v4")], &budgets(20, qi(1), 10)).unwrap();
    assert_eq!(r.fuel_used, bi(4));
    assert_eq!(r.total_curvature, q(4, 20));
    assert_eq!(r.receipt_digest.len(), 64);
    let (c, a, b) = (v(&[1, 2, 3]), m(&[&[1, 1, 1]]), v(&[1]));
    let cert = solve_exact_primal_dual_lp(&c, &a, &b, 10_000).unwrap();
    assert!(verify_dual_witness_certificate(&cert, &c, &a, &b).is_ok());
}

#[test]
fn relative_status_routing() {
    let rep = verify_relative_status_routing().unwrap();
    assert!(rep.outside_profile_ne_refuted && rep.outside_ok && rep.refuted_requires_profile);
    assert_eq!(route_relative_status(false, true, true), RelativeStatus::OutsideProfile);
    assert_eq!(route_relative_status(true, true, false), RelativeStatus::Refuted);
    assert_eq!(route_relative_status(true, false, true), RelativeStatus::Supported);
    assert_eq!(route_relative_status(true, false, false), RelativeStatus::Undetermined);
}

// ---------------------------------------------------------------- LP

fn beale() -> (Vec<BigRational>, Vec<Vec<BigRational>>, Vec<BigRational>) {
    let c = vec![q(-3, 4), qi(20), q(-1, 2), qi(6), qi(0), qi(0), qi(0)];
    let a = vec![
        vec![q(1, 4), qi(-8), qi(-1), qi(9), qi(1), qi(0), qi(0)],
        vec![q(1, 2), qi(-12), q(-1, 2), qi(3), qi(0), qi(1), qi(0)],
        v(&[0, 0, 1, 0, 0, 0, 1]),
    ];
    (c, a, v(&[0, 0, 1]))
}

fn solve_ok(c: &[BigRational], a: &[Vec<BigRational>], b: &[BigRational]) -> DualWitnessCertificate {
    let cert = solve_exact_primal_dual_lp(c, a, b, 10_000).unwrap();
    assert!(cert.duality_gap_zero);
    assert!(cert.complementary_slackness);
    assert_eq!(verify_dual_witness_certificate(&cert, c, a, b), Ok(true));
    cert
}

#[test]
fn lp_basic_overconstrained_and_klee_minty() {
    let cert = solve_ok(&v(&[1, 2]), &m(&[&[1, 1]]), &v(&[1]));
    assert_eq!(cert.primal_cost, qi(1));
    assert_eq!(cert.dual_cost, qi(1));
    let cert = solve_ok(&v(&[1]), &m(&[&[1], &[2]]), &v(&[1, 2]));
    assert_eq!(cert.primal_x, vec![qi(1)]);
    solve_ok(
        &v(&[-100, -10, -1, 0, 0, 0]),
        &m(&[&[1, 0, 0, 1, 0, 0], &[20, 1, 0, 0, 1, 0], &[200, 20, 1, 0, 0, 1]]),
        &v(&[1, 100, 10000]),
    );
    solve_ok(&v(&[2, 3]), &m(&[&[1, 2]]), &v(&[4]));
    solve_ok(&v(&[1, 1]), &m(&[&[1, 1]]), &v(&[2]));
    let over: &[(&[i64], &[&[i64]], &[i64])] = &[
        (&[5], &[&[1], &[3], &[5]], &[2, 6, 10]),
        (&[3, 4], &[&[1, 1], &[2, 1], &[3, 2]], &[3, 4, 7]),
        (&[2, 5], &[&[1, 0], &[0, 1], &[1, 1], &[2, -1]], &[2, 3, 5, 1]),
        (&[1, 2, 3], &[&[1, 0, 0], &[0, 1, 0], &[0, 0, 1], &[1, 1, 0], &[1, 1, 1]], &[1, 1, 1, 2, 3]),
    ];
    for (c, a, b) in over {
        solve_ok(&v(c), &m(a), &v(b));
    }
}

#[test]
fn lp_beale_blands_rule_and_budget() {
    let (c, a, b) = beale();
    let cert = solve_exact_primal_dual_lp(&c, &a, &b, 50).unwrap();
    assert_eq!(cert.primal_cost, q(-5, 4));
    assert_eq!(cert.dual_cost, q(-5, 4));
    assert!(cert.duality_gap_zero && cert.complementary_slackness);
    assert!(verify_dual_witness_certificate(&cert, &c, &a, &b).is_ok());
    for budget in [1, 2] {
        let e = solve_exact_primal_dual_lp(&c, &a, &b, budget).unwrap_err();
        assert_eq!(e.code, RefusalCode::BudgetExhausted);
        assert!(e.message.contains("Simplex pivot budget exhausted"));
    }
}

#[test]
fn lp_budget_counts_only_needed_pivots() {
    // One pivot reaches the phase-1 optimum and phase 2 needs none: budget 1 suffices.
    let (c, a, b) = (v(&[1]), m(&[&[1]]), v(&[1]));
    assert!(solve_exact_primal_dual_lp(&c, &a, &b, 1).is_ok());
    assert_eq!(solve_exact_primal_dual_lp(&c, &a, &b, 0).unwrap_err().code, RefusalCode::BudgetExhausted);
}

#[test]
fn lp_infeasible_and_unbounded() {
    let infeasible: &[(&[i64], &[&[i64]], &[i64])] = &[
        (&[1, 1], &[&[1, 1]], &[-1]),
        (&[1, 1], &[&[1, 1], &[1, 1]], &[1, 2]),
        (&[1, 1], &[&[1, -1], &[1, -1]], &[2, -2]),
        (&[1, 1], &[&[2, 3], &[4, 6]], &[5, 12]),
        (&[1, 1, 1], &[&[1, 2, 3], &[1, 2, 3]], &[1, 0]),
        (&[1, 1], &[&[-1, -1]], &[5]),
    ];
    for (c, a, b) in infeasible {
        let e = solve_exact_primal_dual_lp(&v(c), &m(a), &v(b), 10_000).unwrap_err();
        assert_eq!(e.code, RefusalCode::ScopeViolation);
        assert!(e.message.to_lowercase().contains("infeasible"));
    }
    let unbounded: &[(&[i64], &[&[i64]], &[i64])] = &[
        (&[-1, 0], &[&[1, -1]], &[1]),
        (&[-1, -1, 0, 0], &[&[1, 0, -1, 0], &[0, 1, 0, -1]], &[2, 3]),
        (&[-2, 1, 0], &[&[1, -3, -1]], &[5]),
        (&[-5, -3, 0, 0], &[&[1, 0, -1, 0], &[0, 1, 0, -1]], &[1, 1]),
    ];
    for (c, a, b) in unbounded {
        let e = solve_exact_primal_dual_lp(&v(c), &m(a), &v(b), 10_000).unwrap_err();
        assert_eq!(e.code, RefusalCode::Unbounded);
        assert!(e.message.to_lowercase().contains("unbounded"));
    }
}

#[test]
fn lp_redundant_rows_and_special_structures() {
    solve_ok(&v(&[1, 2]), &m(&[&[1, 2], &[2, 4]]), &v(&[3, 6]));
    solve_ok(&v(&[2, 3]), &m(&[&[1, 1], &[2, 2], &[3, 3], &[-1, -1]]), &v(&[1, 2, 3, -1]));
    assert_eq!(solve_ok(&v(&[1, 1]), &m(&[&[1, -1]]), &v(&[0])).primal_cost, qi(0));
    assert_eq!(solve_ok(&v(&[0, 0]), &m(&[&[1, 1]]), &v(&[2])).primal_cost, qi(0));
    solve_ok(&v(&[2, 5]), &m(&[&[-1, -2]]), &v(&[-3]));
}

#[test]
fn lp_shape_refusals() {
    let cases: Vec<(Vec<BigRational>, Vec<Vec<BigRational>>, Vec<BigRational>)> = vec![
        (v(&[1, 2]), vec![], v(&[1])),
        (vec![], m(&[&[1, 2]]), v(&[1])),
        (v(&[1, 2]), m(&[&[1, 2, 3]]), v(&[1])),
        (v(&[1, 2]), m(&[&[1, 2]]), v(&[1, 2])),
        (vec![], vec![], vec![]),
        (v(&[1]), vec![], vec![]),
        (v(&[1, 1]), vec![v(&[1, 1]), v(&[1])], v(&[1, 1])),
    ];
    for (c, a, b) in cases {
        assert_eq!(solve_exact_primal_dual_lp(&c, &a, &b, 100).unwrap_err().code, RefusalCode::InvalidInput);
    }
}

#[test]
fn lp_certificate_tampering() {
    let (c, a, b) = (v(&[1, 2]), m(&[&[1, 1]]), v(&[1]));
    let cert = solve_exact_primal_dual_lp(&c, &a, &b, 100).unwrap();
    let tampered = [
        DualWitnessCertificate { primal_x: vec![qi(-1), qi(2)], ..cert.clone() },
        DualWitnessCertificate { dual_y: vec![qi(5)], dual_cost: qi(5), ..cert.clone() },
        DualWitnessCertificate { dual_y: vec![qi(0)], dual_cost: qi(0), ..cert.clone() },
        DualWitnessCertificate {
            primal_x: vec![qi(1), qi(0)],
            dual_y: vec![qi(5)],
            primal_cost: qi(1),
            dual_cost: qi(5),
            duality_gap_zero: false,
            complementary_slackness: false,
        },
    ];
    for t in &tampered {
        assert_eq!(verify_dual_witness_certificate(t, &c, &a, &b).unwrap_err().code, RefusalCode::CertificateMismatch);
    }
}

/// Same construction as the Python randomized test (feasible `x`, dual-feasible
/// `c = A^T y + s`), with a local LCG instead of Python's `random.Random(1337)`,
/// so the instances differ from the Python ones.
#[test]
fn lp_random_solvable_zero_gap() {
    let mut state: u64 = 1337;
    let mut rand = |lo: i64, hi: i64| -> i64 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        lo + ((state >> 33) % ((hi - lo + 1) as u64)) as i64
    };
    for trial in 0..50 {
        let mm = rand(1, 5) as usize;
        let n = rand(1, 6) as usize;
        let mut x: Vec<BigRational> = (0..n).map(|_| { let a = rand(0, 5); q(a, rand(1, 3)) }).collect();
        if x.iter().all(|v| *v == qi(0)) {
            x[0] = qi(1);
        }
        let a: Vec<Vec<BigRational>> = (0..mm)
            .map(|_| (0..n).map(|_| { let a = rand(-3, 5); q(a, rand(1, 2)) }).collect())
            .collect();
        let b: Vec<BigRational> = (0..mm)
            .map(|i| (0..n).fold(qi(0), |acc, j| acc + &a[i][j] * &x[j]))
            .collect();
        let y: Vec<BigRational> = (0..mm).map(|_| qi(rand(-2, 2))).collect();
        let s: Vec<BigRational> = (0..n).map(|_| qi(rand(0, 3))).collect();
        let c: Vec<BigRational> = (0..n)
            .map(|j| (0..mm).fold(qi(0), |acc, i| acc + &a[i][j] * &y[i]) + &s[j])
            .collect();
        let cert = solve_exact_primal_dual_lp(&c, &a, &b, 1000).unwrap_or_else(|e| panic!("trial {trial}: {e}"));
        assert!(cert.duality_gap_zero && cert.complementary_slackness, "trial {trial}");
        assert_eq!(verify_dual_witness_certificate(&cert, &c, &a, &b), Ok(true), "trial {trial}");
    }
}

// ---------------------------------------------------------------- payload digests and receipts

#[test]
fn payload_digest_matches_python() {
    let data = Json::object([("step", Json::int(1)), ("status", Json::str("OK"))]);
    let digest = "611beadae0fb269fccc9c2a304d248c6849c589dd8f6e57dc072fc0902f3d869";
    assert!(verify_payload_digest(&data, digest));
    assert!(verify_payload_digest(&data, &digest.to_uppercase()));
    assert!(!verify_payload_digest(&data, "wrong_digest"));
    assert!(!verify_payload_digest(&Json::object::<String>([]), &"a".repeat(64)));
    assert!(!verify_payload_digest(&Json::object([("a", Json::int(1))]), "abcd"));
}

#[test]
fn pipeline_payload_digest() {
    let route = route_packet(
        &Packet { step_loss_dim: Some(bi(2)), ..packet(Some(q(1, 4))) },
        &[("root", "a"), ("a", "b"), ("b", "c")],
        &budgets(10, qi(2), 20),
    )
    .unwrap();
    assert_eq!(route.total_curvature, q(3, 4));
    let cert = solve_ok(&v(&[2, 3]), &m(&[&[1, 2]]), &v(&[4]));
    let payload = Json::object([
        (
            "path",
            Json::Array(route.path.iter().map(|(u, w)| strs(&[u, w])).collect()),
        ),
        ("curvature", Json::str(route.total_curvature.to_string())),
        ("primal_cost", Json::str(cert.primal_cost.to_string())),
    ]);
    let digest = sha256_hex(dumps_sorted(&payload).unwrap().as_bytes());
    assert!(verify_payload_digest(&payload, &digest));
}

#[test]
fn receipt_rejects_empty_and_unsigned_payloads() {
    let d = tmp_dir("unsigned");
    write(&d.join("empty.json"), "{}");
    assert_eq!(verify_lean_receipt_json(&d.join("empty.json"), None, None).unwrap_err().code, RefusalCode::InvalidInput);
    write(&d.join("bad.json"), "{not json");
    assert_eq!(verify_lean_receipt_json(&d.join("bad.json"), None, None).unwrap_err().code, RefusalCode::InvalidInput);
    assert_eq!(verify_lean_receipt_json(&d.join("missing.json"), None, None).unwrap_err().code, RefusalCode::InvalidInput);

    let cases = [
        Json::object([
            ("authority_effect", Json::str("None")),
            ("payload", Json::object([("step", Json::int(1))])),
            ("lean_theorems", strs(&["Fake.noProof"])),
        ]),
        Json::object([
            ("authority_effect", Json::str("None")),
            ("payload", Json::object([("step", Json::int(1))])),
            ("sha256", Json::str("")),
        ]),
        Json::object([
            ("authority_effect", Json::str("None")),
            ("payload", Json::object([("step", Json::int(999)), ("tampered", Json::Bool(true))])),
        ]),
        Json::object([("payload", Json::object([("step", Json::int(1))]))]),
    ];
    for (k, case) in cases.iter().enumerate() {
        let p = d.join(format!("case{k}.json"));
        write_json(&p, case);
        assert_eq!(verify_lean_receipt_json(&p, None, None).unwrap_err().code, RefusalCode::CertificateMismatch);
    }

    let payload = Json::object([("step", Json::int(1)), ("status", Json::str("OK"))]);
    let sha = sha256_hex(dumps_sorted(&payload).unwrap().as_bytes());
    let p = d.join("signed.json");
    write_json(
        &p,
        &Json::object([
            ("authority_effect", Json::str("None")),
            ("payload", payload),
            ("sha256", Json::str(sha)),
            ("lean_theorems", strs(&["Fake.noProof"])),
        ]),
    );
    let rep = verify_lean_receipt_json(&p, None, None).unwrap();
    assert!(rep.valid && rep.digest_verified);
    assert!(rep.theorems_verified.is_empty());
    assert_eq!(rep.declared_theorems, vec!["Fake.noProof".to_string()]);
    assert_eq!(rep.evidence, Evidence::PayloadDigest);
}

#[test]
fn real_source_bound_receipt_is_integrity_only() {
    let root = repo_root();
    let rep = verify_lean_receipt_json(&root.join("dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_dual_witness_zero_gap_verification.json"), Some(&root), None)
        .unwrap();
    assert!(rep.valid && rep.digest_verified);
    assert_eq!(rep.evidence, Evidence::SourceIntegrity);
    assert!(rep.theorems_verified.is_empty());
    assert!(rep
        .declared_theorems
        .contains(&"ProjectionObstruction.DualWitness.triangle_certificate_optimal".to_string()));
}

#[test]
fn real_receipt_with_execute_authority_is_refused() {
    let root = repo_root();
    let text = std::fs::read_to_string(root.join("dag/derivations/01_pregenesis/lean_receipts/primitive_difference_verification.json")).unwrap();
    let Json::Object(fields) = parse(&text).unwrap() else { panic!() };
    let d = tmp_dir("exec_real");
    let p = d.join("exec_source_bound.json");
    write_json(&p, &obj(fields, vec![("authority_effect", Json::str("Execute"))]));
    assert_eq!(verify_lean_receipt_json(&p, Some(&root), None).unwrap_err().code, RefusalCode::ScopeViolation);
}

#[test]
fn receipt_rejects_fabricated_proofs() {
    let d = tmp_dir("fabricated");
    let lean = |name: &str, text: &str| {
        let p = d.join(name);
        write(&p, text);
        sha_file(&p)
    };
    let check = |name: &str, body: Json, checker: Option<LeanChecker<'_>>| {
        let p = d.join(name);
        write_json(&p, &body);
        verify_lean_receipt_json(&p, Some(&d), checker)
    };

    // 1. Custom axiom declaration.
    let sha = lean("FakeAxiom.lean", "namespace Fake axiom unsound : False theorem noProof : False := unsound end Fake\n");
    let e = check("r1.json", obj(bound("FakeAxiom.lean", &sha, strs(&["propext"]), deps(&[("Fake.noProof", &[])])), vec![]), None)
        .unwrap_err();
    assert!(matches!(e.code, RefusalCode::ScopeViolation | RefusalCode::CertificateMismatch));

    // 2. Uncompilable body: integrity only without a checker; refused with a failing checker.
    let body = "namespace Fake theorem bad : True := by nonExistentTactic end Fake\n";
    let sha = lean("BadBody.lean", body);
    let rep = check("r2.json", obj(bound("BadBody.lean", &sha, strs(&["propext"]), deps(&[("Fake.bad", &[])])), vec![]), None)
        .unwrap();
    assert_eq!(rep.evidence, Evidence::SourceIntegrity);
    assert!(rep.theorems_verified.is_empty());
    lean("lean4/BadBody.lean", body);
    let failing = |_: &str| -> Result<Json, String> { Err("unknown tactic 'nonExistentTactic'".into()) };
    let e = check(
        "r2b.json",
        obj(bound("lean4/BadBody.lean", &sha, strs(&["propext"]), deps(&[("Fake.bad", &[])])), vec![]),
        Some(&failing),
    )
    .unwrap_err();
    assert_eq!(e.code, RefusalCode::CertificateMismatch);

    // 3. Forged axiom footprint against a census reporting propext.
    let forged = "namespace Fake\ntheorem usesPropext (P Q : Prop) (h : P ↔ Q) : P = Q := propext h\nend Fake\n";
    let sha = lean("ForgedAxiom.lean", forged);
    lean("lean4/ForgedAxiom.lean", forged);
    let sha_c = sha.clone();
    let census = move |module: &str| -> Result<Json, String> {
        assert_eq!(module, "ForgedAxiom");
        Ok(Json::object([
            ("verified", Json::Bool(true)),
            ("source_sha256", Json::str(sha_c.clone())),
            ("theorems_checked", Json::int(1)),
            ("dependencies", deps(&[("Fake.usesPropext", &["propext"])])),
        ]))
    };
    let e = check(
        "r3.json",
        obj(bound("lean4/ForgedAxiom.lean", &sha, strs(&["propext"]), deps(&[("Fake.usesPropext", &[])])), vec![]),
        Some(&census),
    )
    .unwrap_err();
    assert_eq!(e.code, RefusalCode::CertificateMismatch);
    assert!(e.message.contains("does not match"));
    let rep = check(
        "r3b.json",
        obj(bound("lean4/ForgedAxiom.lean", &sha, strs(&["propext"]), deps(&[("Fake.usesPropext", &["propext"])])), vec![]),
        Some(&census),
    )
    .unwrap();
    assert_eq!(rep.evidence, Evidence::LeanChecked);
    assert!(rep.theorems_verified.contains(&"Fake.usesPropext".to_string()));
    // Without a checker the forged footprint is not laundered.
    let rep = check(
        "r3c.json",
        obj(bound("ForgedAxiom.lean", &sha, strs(&["propext"]), deps(&[("Fake.usesPropext", &[])])), vec![]),
        None,
    )
    .unwrap();
    assert!(rep.theorems_verified.is_empty() && rep.evidence == Evidence::SourceIntegrity);
    // Execute authority on a source-bound receipt.
    let e = check(
        "r3d.json",
        obj(
            bound("ForgedAxiom.lean", &sha, strs(&["propext"]), deps(&[("Fake.usesPropext", &["propext"])])),
            vec![("authority_effect", Json::str("Execute"))],
        ),
        None,
    )
    .unwrap_err();
    assert_eq!(e.code, RefusalCode::ScopeViolation);

    // 5. `theorem/- c -/hidden` declares `hidden`, which the receipt omits.
    let sha = lean(
        "CommentBound.lean",
        "namespace Fake\ntheorem ok : True := trivial\ntheorem/- inline -/hidden : True := trivial\nend Fake\n",
    );
    let e = check("r5.json", obj(bound("CommentBound.lean", &sha, strs(&["propext"]), deps(&[("Fake.ok", &[])])), vec![]), None)
        .unwrap_err();
    assert_eq!(e.code, RefusalCode::CertificateMismatch);

    // 6. A direct import declaring an axiom.
    let imp_sha = lean("lean4/FakePkg/BadImport.lean", "namespace FakePkg\naxiom secretAxiom : False\nend FakePkg\n");
    let top_sha = lean(
        "lean4/FakePkg/TopMod.lean",
        "import FakePkg.BadImport\nnamespace FakePkg\ntheorem topThm : True := trivial\nend FakePkg\n",
    );
    let e = check(
        "r6.json",
        obj(
            bound("lean4/FakePkg/TopMod.lean", &top_sha, strs(&["propext"]), deps(&[("FakePkg.topThm", &[])])),
            vec![("direct_imports", Json::object([("lean4/FakePkg/BadImport.lean", Json::str(imp_sha))]))],
        ),
        None,
    )
    .unwrap_err();
    assert_eq!(e.code, RefusalCode::ScopeViolation);

    // Disallowed axiom in allowed_axioms.
    let sha = lean("Dummy.lean", "theorem dummy : True := trivial\n");
    let e = check(
        "r7.json",
        obj(bound("Dummy.lean", &sha, strs(&["Classical.choice"]), deps(&[("Dummy.dummy", &["Classical.choice"])])), vec![]),
        None,
    )
    .unwrap_err();
    assert_eq!(e.code, RefusalCode::ScopeViolation);
    assert!(e.message.contains("disallowed axioms"));
}

// Port of unit/test_receipt_verifier_evidence_boundary.py.

const ILL_TYPED: &str = "namespace Fake\ntheorem noProof : False := True.intro\nend Fake\n";
const ANSWER: &str = "namespace Real\ntheorem answer : 2 + 2 = 4 := rfl\nend Real\n";

fn bound_receipt(d: &Path, source: &str, dependencies: Json, extra: Vec<(&str, Json)>) -> PathBuf {
    let src_rel = "lean4/Probe/Fake.lean";
    write(&d.join(src_rel), source);
    let sha = sha_file(&d.join(src_rel));
    let body = obj(bound(src_rel, &sha, strs(&["propext", "Quot.sound"]), dependencies), extra);
    let p = d.join("docs").join("fake_verification.json");
    write_json(&p, &body);
    p
}

#[test]
fn evidence_ill_typed_proof_is_integrity_only_and_refused_by_lean() {
    let d = tmp_dir("ev_ill_typed");
    let r = bound_receipt(&d, ILL_TYPED, deps(&[("Fake.noProof", &[])]), vec![]);
    let rep = verify_lean_receipt_json(&r, Some(&d), None).unwrap();
    assert_eq!(rep.evidence, Evidence::SourceIntegrity);
    assert!(rep.theorems_verified.is_empty());
    assert!(rep.declared_theorems.contains(&"Fake.noProof".to_string()));
    let failing = |module: &str| -> Result<Json, String> {
        assert_eq!(module, "Probe.Fake");
        Err("type mismatch: True.intro has type True but is expected to have type False".into())
    };
    let e = verify_lean_receipt_json(&r, Some(&d), Some(&failing)).unwrap_err();
    assert_eq!(e.code, RefusalCode::CertificateMismatch);
    assert!(e.message.contains("Lean check failed"));
}

#[test]
fn evidence_concealed_axioms() {
    let d = tmp_dir("ev_concealed");
    let r = bound_receipt(
        &d,
        "namespace Fake\naxiom cheat : False\ntheorem usesCheat : False := cheat\nend Fake\n",
        deps(&[("Fake.usesCheat", &[])]),
        vec![],
    );
    let e = verify_lean_receipt_json(&r, Some(&d), None).unwrap_err();
    assert_eq!(e.code, RefusalCode::CertificateMismatch);
    assert!(e.message.contains("axiom"));

    let d = tmp_dir("ev_census");
    let r = bound_receipt(&d, "namespace Fake\ntheorem t : True := trivial\nend Fake\n", deps(&[("t", &[])]), vec![]);
    let sha = sha_file(&d.join("lean4/Probe/Fake.lean"));
    let census = move |_: &str| -> Result<Json, String> {
        Ok(Json::object([
            ("verified", Json::Bool(true)),
            ("source_sha256", Json::str(sha.clone())),
            ("dependencies", deps(&[("t", &["Imported.cheat"])])),
        ]))
    };
    let e = verify_lean_receipt_json(&r, Some(&d), Some(&census)).unwrap_err();
    assert!(e.message.contains("census"));
}

#[test]
fn evidence_names_qualified_relative_and_wrong() {
    let d = tmp_dir("ev_names");
    let r = bound_receipt(&d, ANSWER, deps(&[("Fake.answer", &[])]), vec![]);
    let e = verify_lean_receipt_json(&r, Some(&d), None).unwrap_err();
    assert_eq!(e.code, RefusalCode::CertificateMismatch);
    assert!(e.message.contains("Fake.answer"));
    for key in ["answer", "Real.answer"] {
        let r = bound_receipt(&d, ANSWER, deps(&[(key, &[])]), vec![]);
        let rep = verify_lean_receipt_json(&r, Some(&d), None).unwrap();
        assert!(rep.declared_theorems.contains(&"Real.answer".to_string()));
    }
}

#[test]
fn evidence_lean_checked_and_toolchain() {
    let d = tmp_dir("ev_checked");
    let tc = "leanprover/lean4:v4.33.0";
    let r = bound_receipt(&d, ANSWER, deps(&[("answer", &[])]), vec![("toolchain", Json::str(tc))]);
    let sha = sha_file(&d.join("lean4/Probe/Fake.lean"));
    let census = |toolchain: &'static str| {
        let sha = sha.clone();
        move |_: &str| -> Result<Json, String> {
            Ok(Json::object([
                ("verified", Json::Bool(true)),
                ("source_sha256", Json::str(sha.clone())),
                ("toolchain", Json::str(toolchain)),
                ("dependencies", deps(&[("answer", &[])])),
            ]))
        }
    };
    let good = census("leanprover/lean4:v4.33.0");
    let rep = verify_lean_receipt_json(&r, Some(&d), Some(&good)).unwrap();
    assert_eq!(rep.evidence, Evidence::LeanChecked);
    assert!(rep.theorems_verified.contains(&"Real.answer".to_string()));
    let other = census("leanprover/lean4:v4.0.0");
    let e = verify_lean_receipt_json(&r, Some(&d), Some(&other)).unwrap_err();
    assert!(e.message.contains("toolchain"));
}

#[test]
fn evidence_authority_values() {
    let d = tmp_dir("ev_authority");
    for value in [Json::str("Grant"), Json::str("Read"), Json::Null, Json::str("")] {
        let r = bound_receipt(&d, ANSWER, deps(&[("answer", &[])]), vec![("authority_effect", value)]);
        assert_eq!(verify_lean_receipt_json(&r, Some(&d), None).unwrap_err().code, RefusalCode::ScopeViolation);
    }
    let r = bound_receipt(&d, ANSWER, deps(&[("answer", &[])]), vec![("authority_effect", Json::str("None"))]);
    assert!(verify_lean_receipt_json(&r, Some(&d), None).unwrap().authority_effect_none);
}

#[test]
fn evidence_malformed_axiom_lists_refused() {
    let d = tmp_dir("ev_malformed");
    let nested = || Json::Array(vec![strs(&["propext"])]);
    let cases: Vec<(Json, Json)> = vec![
        (nested(), deps(&[("answer", &[])])),
        (Json::Array(vec![Json::object([("x", Json::int(1))])]), deps(&[("answer", &[])])),
        (Json::str("propext"), deps(&[("answer", &[])])),
        (strs(&["propext"]), Json::object([("answer", nested())])),
        (strs(&["propext"]), Json::object([("answer", Json::Array(vec![Json::object([("a", Json::int(1))])]))])),
        (strs(&["propext"]), Json::object([("answer", Json::str("propext"))])),
        (strs(&["propext"]), deps(&[("answer", &["propext", "propext"])])),
    ];
    for (allowed, dependencies) in cases {
        let r = bound_receipt(&d, ANSWER, deps(&[("answer", &[])]), vec![]);
        let Json::Object(fields) = parse(&std::fs::read_to_string(&r).unwrap()).unwrap() else { panic!() };
        write_json(&r, &obj(fields, vec![("allowed_axioms", allowed), ("dependencies", dependencies)]));
        let e = verify_lean_receipt_json(&r, Some(&d), None).unwrap_err();
        assert!(matches!(e.code, RefusalCode::InvalidInput | RefusalCode::ScopeViolation), "{e}");
    }
}

#[test]
fn lean_text_scans() {
    // Expected values below were produced by the Python functions.
    assert_eq!(strip_lean_comments("a -- c\nb /- x\n /- y -/ -/ c"), "a \nb  \n c");
    let sorted_names = |src: &str, public: bool| {
        let mut v = declared_theorem_full_names(src, public);
        v.sort();
        v
    };
    let s = |xs: &[&str]| xs.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    assert_eq!(sorted_names("namespace A theorem t : T := p end A", false), s(&["A.t"]));
    assert_eq!(sorted_names("private  theorem x : T := p", true), s(&["x"]));
    assert_eq!(sorted_names("x private theorem y : T", false), s(&["y"]));
    assert_eq!(sorted_names("x private theorem y : T", true), s(&[]));
    // An attributed theorem on the same line is not seen (as in the Python).
    assert_eq!(sorted_names("@[simp] theorem a : T\ntheorem b : T", false), s(&["b"]));
    assert_eq!(
        sorted_names("namespace A.B\nprotected theorem c : T\nmutual\ntheorem d : T\nend\nend A.B", true),
        s(&["A.B.c", "A.B.d"])
    );
    assert_eq!(sorted_names("end\ntheorem e : T", false), s(&["e"]));
    assert_eq!(import_lines("import\nFoo"), s(&["Foo"]));
    assert_eq!(import_lines("import   \n\nX Y"), s(&["X Y"]));
    assert_eq!(import_lines("  \n import A"), s(&["A"]));
    assert!(has_untrusted_construct("constant\tc"));
    assert!(!has_untrusted_construct("x.axiom y"));
    assert!(has_untrusted_construct("axiom\n  _z"));
    assert!(has_untrusted_construct("unsafe  def x := extern"));
    assert!(has_untrusted_construct("private axiom x : False"));
    assert!(has_untrusted_construct("@[simp] noncomputable\nopaque f : Nat"));
    assert!(has_untrusted_construct("theorem t : True := by native_decide"));
    assert!(!has_untrusted_construct("theorem axiomatic_ok : True := Foo.axiom_x"));
    assert_eq!(import_lines("import A.B C\n  import   D\nimports X\n"), vec!["A.B C".to_string(), "D".to_string()]);
    let names = declared_theorem_full_names(
        "namespace A\nsection S\ntheorem t : True := trivial\nend S\nprivate theorem p : True := trivial\nend A\ntheorem top : True := trivial",
        true,
    );
    assert_eq!(names, vec!["A.t".to_string(), "top".to_string()]);
}

// ---------------------------------------------------------------- axiom auditor

#[test]
fn axiom_auditor_comment_safe_sorry_detection() {
    let d = tmp_dir("auditor");
    let ok = d.join("CommentOnly.lean");
    write(&ok, "-- here is a sorry in a comment\n/- another sorry in a multiline comment -/\ntheorem ok : True := trivial\n");
    let rep = audit_lean_axiom_file(&ok).unwrap();
    assert_eq!(rep.sorries_found, 0);
    assert_eq!(rep.module_name, "CommentOnly");
    let bad = d.join("RealSorry.lean");
    write(&bad, "theorem unproved : False := sorry\n");
    assert_eq!(audit_lean_axiom_file(&bad).unwrap_err().code, RefusalCode::CertificateMismatch);
    let census = d.join("Census.lean");
    write(&census, "-- 'x' depends on axioms: [propext, Classical.choice, Fake.cheat]\n");
    let e = audit_lean_axiom_file(&census).unwrap_err();
    assert!(e.message.contains("'Fake.cheat'"));
    // Documented gap: a declared axiom is not detected by this audit.
    let decl = d.join("Declared.lean");
    write(&decl, "axiom cheat : False\ntheorem t : False := cheat\n");
    assert!(audit_lean_axiom_file(&decl).is_ok());
    assert_eq!(audit_lean_axiom_file(&d.join("nope.lean")).unwrap_err().code, RefusalCode::InvalidInput);
    // Directory audit stops at the first failing file.
    assert!(audit_all_wdp_axioms(&d).is_err());
}

#[test]
fn lean_m5_module_axioms_parity() {
    let dir = repo_root().join("lean4").join("WitnessedDifference");
    for f in [
        "AmplitudeBridge.lean",
        "ComponentCompletion.lean",
        "ComponentRepair.lean",
        "ComponentReports.lean",
        "ComponentQuantum.lean",
        "ComplexGrowth.lean",
        "GuardedChainTransport.lean",
        "PresentationCompletion.lean",
        "PresentationDuality.lean",
        "ProtectedCharacterQuotient.lean",
        "DyadicCompactOpen.lean",
    ] {
        let rep = audit_lean_axiom_file(&dir.join(f)).unwrap_or_else(|e| panic!("{f}: {e}"));
        assert!(rep.allowed_axioms_only);
        assert_eq!(rep.sorries_found, 0);
    }
}

// ---------------------------------------------------------------- witnessed reasoning

#[test]
fn horn_closure_trace_and_collision() {
    let empty = HornTheory::<i32> { universe: vec![0, 1, 2], facts: BTreeSet::new(), rules: vec![] };
    assert!(verify_horn_closure_soundness_and_completeness(&empty).unwrap().is_empty());
    let t = HornTheory {
        universe: vec![0, 1, 2, 3],
        facts: [0].into_iter().collect(),
        rules: vec![
            HornRule { premises: vec![0], conclusion: 1 },
            HornRule { premises: vec![0, 1], conclusion: 2 },
        ],
    };
    assert_eq!(verify_horn_closure_soundness_and_completeness(&t).unwrap(), [0, 1, 2].into_iter().collect());
    assert!(verify_checked_trace(&t, &[0, 1, 2]));
    assert!(!verify_checked_trace(&t, &[1, 0, 2]));
    assert!(!verify_checked_trace(&t, &[0, 3]));
    let big = HornTheory::<i32> { universe: (0..13).collect(), facts: BTreeSet::new(), rules: vec![] };
    assert_eq!(verify_horn_closure_soundness_and_completeness(&big).unwrap_err().code, RefusalCode::BudgetExhausted);

    assert_eq!(verify_report_collision_obstruction(&[0, 1, 2], |w| w % 2, |w| *w), (false, Some((0, 2))));
    assert_eq!(verify_report_collision_obstruction(&[0, 1, 2], |_| 0, |_| 42), (true, None));
}

#[test]
fn executable_reasoning_proof_and_countermodel() {
    let ft = build_graph_theory(&["v0", "v1", "v2", "v3"], &[(0, 1), (1, 2)], 0);
    assert!(ft.is_valid());
    let step = |c: i64, r: Option<i64>, p: &[i64]| IndexStep { conclusion: c, rule: r, premises: p.to_vec() };
    let proof = ProofCertificate {
        theory: ft.clone(),
        goal: 2,
        steps: vec![step(0, None, &[]), step(1, Some(0), &[0]), step(2, Some(1), &[1])],
    };
    assert!(check_proof_certificate(&ft, 2, &proof));
    assert!(!check_countermodel_certificate(&ft, 2, &ModelCertificate { theory: ft.clone(), goal: 2, values: vec![true, true, false, false] }));
    assert!(check_countermodel_certificate(&ft, 3, &ModelCertificate { theory: ft.clone(), goal: 3, values: vec![true, true, true, false] }));
    let bad = ProofCertificate { theory: ft.clone(), goal: 3, steps: vec![step(0, None, &[]), step(3, Some(0), &[0])] };
    assert!(!check_proof_certificate(&ft, 3, &bad));
    assert_eq!(replay_steps(&ft, &[], &proof.steps), Some(vec![0, 1, 2]));
    assert!(!check_step(&ft, &[], &step(1, Some(0), &[0])));

    let disconnected = build_graph_theory(&["v0", "v1", "v2"], &[(0, 1)], 0);
    assert!(check_countermodel_certificate(
        &disconnected,
        2,
        &ModelCertificate { theory: disconnected.clone(), goal: 2, values: vec![true, true, false] }
    ));
    let dup = build_graph_theory(&["v0", "v0"], &[], 0);
    assert!(!dup.is_valid());
}

#[test]
fn incidence_reuse_relation_and_transfer() {
    let inc = verify_triangle_incidence_and_betti().unwrap();
    assert_eq!(inc.cycle_betti, (1, 1));
    assert_eq!(inc.filled_betti, (1, 0, 0));
    assert_eq!((inc.d1_image_rank, inc.d1_kernel_dim, inc.d2_rank), (2, 1, 1));

    let reuse = verify_retraction_tower_and_pullback_reuse(&bi(2)).unwrap();
    assert_eq!(reuse.c0_cardinality, 9);
    assert!(verify_retraction_tower_and_pullback_reuse(&bi(1)).is_ok());
    assert_eq!(bare2_cost(&bi(1)), bi(56));
    assert_eq!(guarded2_cost(&bi(1), &bi(8)), bi(33));
    assert_eq!(decode2(&encode2(&(bi(-1), bi(1)))), (bi(-1), bi(1)));

    let rel = verify_coordinate_retention_vs_overwrite().unwrap();
    assert!(rel.retained_decodable && !rel.overwritten_decodable);

    let z: BTreeSet<(i64, i64)> = [(0, 1), (2, 3)].into_iter().collect();
    let st: BTreeSet<(i64, i64)> = [(1, 10), (3, 30)].into_iter().collect();
    let rep: BTreeMap<i64, i64> = [(10, 7), (30, 8)].into_iter().collect();
    assert_eq!(compose_relational_update(&z, &st, &rep, &7), [(0, 10)].into_iter().collect());

    let observed: BTreeMap<i64, i64> = [(0, 0)].into_iter().collect();
    let queried: BTreeSet<i64> = [0].into_iter().collect();
    let unique = verify_observer_lift_fiber_compatibility(
        &[0, 1, 2, 3],
        &[0, 1],
        |x, i| [(x + i) % 2].into_iter().collect(),
        |x| x / 2,
        0,
        &queried,
        &observed,
        |x| x,
    )
    .unwrap();
    assert_eq!(unique.compatible_states, vec![0]);
    assert_eq!(unique.verified_answer, Some(0));
    assert!(!unique.abstain_required);
    let abstain = verify_observer_lift_fiber_compatibility(
        &[0, 1],
        &[0],
        |_, _| [0, 1].into_iter().collect(),
        |_| 0,
        0,
        &queried,
        &observed,
        |x| x,
    )
    .unwrap();
    assert_eq!(abstain.compatible_states, vec![0, 1]);
    assert_eq!(abstain.verified_answer, None);
    assert!(abstain.abstain_required);
    let empty_allowed = verify_observer_lift_fiber_compatibility(
        &[0],
        &[0],
        |_, _| BTreeSet::new(),
        |_| 0,
        0,
        &queried,
        &observed,
        |x| x,
    );
    assert_eq!(empty_allowed.unwrap_err().code, RefusalCode::InvalidInput);
}

#[test]
fn composition_instrument_and_tolerance_adapters() {
    let comp = verify_local_recoverability_and_no_signalling().unwrap();
    assert!(!comp.dump_right_recoverable);
    assert!(comp.no_signalling_ok);
    assert_eq!(comp.marginal_left, (bi(5), bi(12)));

    let inst = verify_kraus_instrument_adapter().unwrap();
    assert!(inst.both_complete && inst.same_effects && inst.post_vectors_differ);
    assert_eq!((inst.post_luders_true, inst.post_prepare_true), ((0, 1), (1, 0)));

    let tol = verify_tolerance_adapter_repair(&bi(3), &bi(1), &bi(2), &bi(4), &bi(5), &bi(5)).unwrap();
    assert_eq!(tol.post_repair_defect, bi(0));
    assert_eq!(tol.l1_4_cost, tol.l1_2_defect);
    assert_eq!(tol.marginal_repaired, (bi(5), bi(5)));
}

// ---------------------------------------------------------------- one-function calculi

#[test]
fn small_calculi() {
    assert!(cycle_add_balanced(&bi(0)).is_ok());
    assert_eq!(cycle_add_balanced(&bi(3)).unwrap_err().code, RefusalCode::CertificateMismatch);

    assert_eq!(budget_transport(&[q(1, 2), q(1, 3)], &q(1, 3)).unwrap(), q(1, 2));
    assert_eq!(budget_transport(&[qi(1)], &qi(2)).unwrap_err().code, RefusalCode::BudgetExhausted);

    assert_eq!(verify_form_positive(&GaussianRational { re: q(3, 5), im: q(4, 5) }), qi(1));

    assert!(verify_ranked_progress(&[bi(3), bi(1), bi(0)]).is_ok());
    assert!(verify_ranked_progress(&[bi(0), bi(1)]).is_err());
    assert!(verify_ranked_progress(&[bi(1), bi(1)]).is_err());

    assert_eq!(subdivision_residual_invariance(&qi(2), &qi(1), &qi(2), &qi(0), &qi(5)), qi(4));

    let (lo, hi) = bisection_step(&qi(1), &qi(2), &qi(2));
    assert_eq!((lo, hi), (qi(1), q(3, 2)));
    assert_eq!(bisection_step(&qi(1), &q(3, 2), &qi(2)), (q(5, 4), q(3, 2)));

    assert_eq!(verify_pauli_algebra(), Ok(true));

    assert_eq!(verify_projection_floor(&[qi(1), q(3, 2)]).unwrap(), q(3, 2));
    assert!(verify_projection_floor(&[qi(1)]).is_err());
    assert_eq!(verify_projection_floor(&[]).unwrap_err().code, RefusalCode::InvalidInput);
    let (norms, max) = projection_column_norms(&[q(1, 3), q(1, 3), q(1, 3)]).unwrap();
    assert_eq!(norms, vec![q(4, 3); 3]);
    assert_eq!(max, q(4, 3));
    assert_eq!(projection_column_norms(&[qi(1), qi(0), qi(0)]).unwrap().1, qi(2));
    assert!(projection_column_norms(&[qi(1), qi(1), qi(0)]).is_err());

    assert!(decoder_exists_iff_fiber_constant(|x: &i32| x % 2, &[0, 2, 4]).is_ok());
    assert!(decoder_exists_iff_fiber_constant(|x: &i32| *x, &[0, 1]).is_err());

    let u = |n: u64| BigUint::from(n);
    assert!(mem_dyadic_circle(&u(3), &u(8)));
    assert!(mem_dyadic_circle(&u(0), &u(1)));
    assert!(!mem_dyadic_circle(&u(8), &u(8)));
    assert!(!mem_dyadic_circle(&u(1), &u(6)));
    assert!(!mem_dyadic_circle(&u(0), &u(0)));

    assert_eq!(verify_doubling_inclusion(&[bi(1), bi(-3)]), vec![bi(2), bi(-6)]);
    assert_eq!(sum_add_mul_duality(&[bi(1), bi(2)], &[bi(3), bi(4)]).unwrap(), bi(11));
    assert!(sum_add_mul_duality(&[bi(1)], &[]).is_err());
    assert!(norm_numerator_zero_iff(&[qi(0), qi(2)]));
    assert!(!norm_numerator_zero_iff(&[qi(1), qi(-1)]));
    assert_eq!(s1_denominator(&q(2, 3)).unwrap(), q(3, 2));
    assert!(s1_denominator(&qi(0)).is_err());
    assert_eq!(geometric_sum_balance(&q(1, 2), 3), q(7, 4));
    assert_eq!(geometric_sum_balance(&qi(1), 5), qi(5));
    assert_eq!(geometric_sum_balance(&qi(2), 0), qi(0));
}
