//! Port of the 23-case PowerShell replay-packet corpus (original/code/tests/test_replay_packet.ps1),
//! as the retired Python suite had it: case 1 verifies, case 2 shows the source self-pass flag has
//! no effect, and the 21 tamper mutations of cases 3 to 23 are each refused.
use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use tfqm_auth_incompleteness::replay_packet::{self as rp, Refusal};

type Mutation = (Box<dyn Fn(&mut Value)>, &'static str);

const PACKET: &str = "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/";
const ROLES_TO_TAMPER: [&str; 7] = ["contract", "terminal_policy", "evaluator", "verifier", "formal_model", "formal_dependency", "lean_toolchain"];

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..").canonicalize().unwrap()
}

/// A temporary root holding a copy of the manifest and every artifact it binds.
fn fixture() -> tempfile::TempDir {
    let tmp = tempfile::tempdir().unwrap();
    let manifest: Value = serde_json::from_slice(&std::fs::read(repo().join(rp::map_path(rp::DEFAULT_MANIFEST))).unwrap()).unwrap();
    let mut rels = vec![rp::DEFAULT_MANIFEST.to_string()];
    rels.extend(manifest["artifacts"].as_array().unwrap().iter().map(|a| a["path"].as_str().unwrap().to_string()));
    for rel in rels {
        let dest = tmp.path().join(rp::map_path(&rel));
        std::fs::create_dir_all(dest.parent().unwrap()).unwrap();
        std::fs::copy(repo().join(rp::map_path(&rel)), dest).unwrap();
    }
    tmp
}

fn path(root: &Path, name: &str) -> PathBuf {
    root.join(rp::map_path(&format!("{PACKET}{name}")))
}

fn load(p: &Path) -> Value {
    serde_json::from_slice(&std::fs::read(p).unwrap()).unwrap()
}

fn store(p: &Path, v: &Value) {
    std::fs::write(p, serde_json::to_string_pretty(v).unwrap() + "\n").unwrap();
}

fn append(p: &Path, extra: &[u8]) {
    let mut bytes = std::fs::read(p).unwrap();
    bytes.extend_from_slice(extra);
    std::fs::write(p, bytes).unwrap();
}

fn redigest(root: &Path, role: &str) {
    let m = path(root, "packet_manifest.json");
    let mut manifest = load(&m);
    for a in manifest["artifacts"].as_array_mut().unwrap() {
        if a["role"] == role {
            let digest = rp::sha256_file(&root.join(rp::map_path(a["path"].as_str().unwrap()))).unwrap();
            a["sha256"] = json!(digest);
        }
    }
    store(&m, &manifest);
}

fn edit(root: &Path, name: &str, role: &str, f: impl FnOnce(&mut Value)) {
    let p = path(root, name);
    let mut v = load(&p);
    f(&mut v);
    store(&p, &v);
    redigest(root, role);
}

fn refused<T: std::fmt::Debug>(result: Result<T, Refusal>, needle: &str) {
    let e = result.unwrap_err().to_string();
    assert!(e.starts_with("REPLAY_PACKET_REFUSED: "), "{e}");
    assert!(e.contains(needle), "{e} lacks {needle}");
}

fn invoke(root: &Path) -> Result<Value, Refusal> {
    rp::invoke_replay_packet(root, rp::DEFAULT_MANIFEST)
}

fn check(root: &Path) -> Result<rp::CheckedPacket, Refusal> {
    rp::check_packet(root, rp::DEFAULT_MANIFEST)
}

#[test]
fn case_01_good_packet_verifies() {
    let result = invoke(&repo()).unwrap();
    assert_eq!(result["verification_status"], "verified");
    assert_eq!(result["terminal"], "open");
    assert_eq!(result["source_claimed_pass_used"], false);
    let ev = &result["evaluation"];
    assert_eq!(ev["clean_terminal_preserved"], true);
    assert_eq!(ev["full_report_adequate"], true);
    assert_eq!(ev["control_only_report_adequate"], false);
    assert_eq!(ev["control_only_authorization"], "open_due_to_inadequate_report");
    assert_eq!(ev["control_only_counterexample"], json!({"report": "stay", "first": "haltedBlank", "second": "haltedMarked"}));
    // Both marked-accepting sources step to haltedBlank, which the marked-cell contract rejects.
    let sources: Vec<&Value> = ev["marked_countertraces"].as_array().unwrap().iter().map(|c| &c["source"]).collect();
    assert_eq!(sources, [&json!("runningMarked"), &json!("haltedMarked")]);
}

#[test]
fn case_02_source_self_pass_flag_has_no_effect() {
    let t = fixture();
    edit(t.path(), "transition_proposal.json", "proposal", |p| p["source_claimed_pass"] = json!(false));
    let result = invoke(t.path()).unwrap();
    assert_eq!(result["verification_status"], "verified");
    assert_eq!(result["source_claimed_pass"], false);
    assert_eq!(result["source_claimed_pass_used"], false);
    assert_eq!(result["evaluation"]["control_only_authorization"], "open_due_to_inadequate_report");
}

#[test]
fn case_03_invalid_utf8_proposal() {
    let t = fixture();
    append(&path(t.path(), "transition_proposal.json"), b"\xff");
    redigest(t.path(), "proposal");
    refused(invoke(t.path()), "proposal is not valid UTF-8 JSON");
}

#[test]
fn case_04_duplicate_json_property() {
    let t = fixture();
    let p = path(t.path(), "transition_proposal.json");
    let text = std::fs::read_to_string(&p).unwrap().replace("\"schema_version\":", "\"schema_version\":\"duplicate\", \"schema_version\":");
    std::fs::write(&p, text).unwrap();
    redigest(t.path(), "proposal");
    refused(invoke(t.path()), "duplicate JSON property schema_version");
}

#[test]
fn case_05_case_variant_property() {
    let t = fixture();
    let p = path(t.path(), "transition_proposal.json");
    std::fs::write(&p, std::fs::read_to_string(&p).unwrap().replace("\"schema_version\":", "\"Schema_Version\":")).unwrap();
    redigest(t.path(), "proposal");
    refused(invoke(t.path()), "proposal has an invalid field set (missing: schema_version; extra: Schema_Version)");
}

#[test]
fn case_06_case_variant_protocol_value() {
    let t = fixture();
    edit(t.path(), "transition_proposal.json", "proposal", |p| p["proposal_id"] = json!("Finite-transition-table-v1"));
    refused(invoke(t.path()), "proposal identifier is not licensed");
}

#[test]
fn case_07_coercible_expected_result() {
    let t = fixture();
    edit(t.path(), "transition_contract.json", "contract", |c| c["expected"]["clean_terminal_preserved"] = json!(1));
    refused(invoke(t.path()), "clean_terminal_preserved must be Boolean");
}

#[test]
fn case_08_tampered_proposal_bytes() {
    let t = fixture();
    append(&path(t.path(), "transition_proposal.json"), b"\n");
    refused(check(t.path()), "artifact digest mismatch for proposal");
}

#[test]
fn case_09_manifest_path_escape() {
    let t = fixture();
    let m = path(t.path(), "packet_manifest.json");
    let mut manifest = load(&m);
    for a in manifest["artifacts"].as_array_mut().unwrap() {
        if a["role"] == "contract" {
            a["path"] = json!("../outside.json");
        }
    }
    store(&m, &manifest);
    refused(check(t.path()), "parent escape");
}

#[test]
fn cases_10_to_16_artifact_replacement() {
    for role in ROLES_TO_TAMPER {
        let t = fixture();
        let manifest = load(&path(t.path(), "packet_manifest.json"));
        let artifact = manifest["artifacts"].as_array().unwrap().iter().find(|a| a["role"] == role).unwrap();
        append(&t.path().join(rp::map_path(artifact["path"].as_str().unwrap())), b"# tamper\n");
        refused(check(t.path()), &format!("artifact digest mismatch for {role}"));
    }
}

#[test]
fn case_17_proposal_schema_injection() {
    let t = fixture();
    edit(t.path(), "transition_proposal.json", "proposal", |p| p["unlicensed_field"] = json!("injected"));
    refused(invoke(t.path()), "proposal has an invalid field set (extra: unlicensed_field)");
}

#[test]
fn case_18_proposal_schema_substitution() {
    let t = fixture();
    edit(t.path(), "transition_proposal.json", "proposal", |p| p["schema_version"] = json!("unlicensed.proposal.v1"));
    refused(invoke(t.path()), "proposal schema version is not supported");
}

#[test]
fn case_19_declared_outcome_substitution() {
    let t = fixture();
    edit(t.path(), "transition_contract.json", "contract", |c| c["expected"]["control_only_report_adequate"] = json!(true));
    refused(invoke(t.path()), "evaluator disagrees with the declared control-only adequacy result");
}

#[test]
fn case_20_terminal_policy_substitution() {
    let t = fixture();
    edit(t.path(), "terminal_policy.json", "terminal_policy", |p| p["on_verified"] = json!("authorized"));
    refused(invoke(t.path()), "terminal policy is not the declared bounded open policy");
}

#[test]
fn cases_21_to_23_execution_profile_substitution() {
    let cases = [
        ("json_parser", "JSON parser is not the declared bounded parser"),
        ("formal_replay_workdir", "formal replay work directory is not licensed"),
        ("formal_replay_command", "formal replay command is not licensed"),
    ];
    for (key, needle) in cases {
        let t = fixture();
        let m = path(t.path(), "packet_manifest.json");
        let mut manifest = load(&m);
        manifest["execution_profile"][key] = json!(format!("unlicensed {key}"));
        store(&m, &manifest);
        refused(check(t.path()), needle);
    }
}

#[test]
fn recorded_artifact_digests_match_formal_binding_manifest() {
    let r = repo();
    let text = std::fs::read_to_string(r.join(rp::map_path(&format!("{}formal_binding_manifest.md", rp::ORIGINAL_PREFIX)))).unwrap();
    let manifest = load(&r.join(rp::map_path(rp::DEFAULT_MANIFEST)));
    for a in manifest["artifacts"].as_array().unwrap() {
        if ["evaluator", "verifier", "formal_model", "formal_dependency"].contains(&a["role"].as_str().unwrap()) {
            assert!(text.contains(a["sha256"].as_str().unwrap()));
        }
    }
    assert!(text.contains(&rp::sha256_file(&r.join(rp::map_path(rp::DEFAULT_MANIFEST))).unwrap()));
}

#[test]
fn verify_refusal_carries_open_terminal() {
    let t = fixture();
    append(&path(t.path(), "transition_proposal.json"), b" ");
    let result = rp::verify(t.path(), None, rp::DEFAULT_MANIFEST);
    assert_eq!(result["verification_status"], "refused");
    assert_eq!(result["terminal"], "open");
    assert!(result["reason"].as_str().unwrap().starts_with("REPLAY_PACKET_REFUSED: artifact digest mismatch for proposal"));
    let good = rp::verify(&repo(), None, rp::DEFAULT_MANIFEST);
    assert_eq!((good["verification_status"].as_str(), good["formal_replay"].as_str()), (Some("verified"), Some("not_requested")));
}

#[test]
fn path_must_be_repository_relative() {
    let t = fixture();
    refused(rp::resolve_path(t.path(), &json!("/etc/passwd"), "x"), "x path is not repository-relative");
    refused(rp::resolve_path(t.path(), &json!("C:/Windows/x"), "x"), "x path is not repository-relative");
    refused(rp::resolve_path(t.path(), &json!("a\\..\\b"), "x"), "x path contains a parent escape");
    refused(rp::resolve_path(t.path(), &json!("missing.json"), "x"), "x path does not name a file");
    refused(rp::resolve_path(t.path(), &json!(" "), "x"), "x path must be a non-empty string");
}

#[cfg(unix)]
#[test]
fn symlinked_artifact_is_refused() {
    let t = fixture();
    let p = path(t.path(), "terminal_policy.json");
    let moved = p.with_extension("real");
    std::fs::rename(&p, &moved).unwrap();
    std::os::unix::fs::symlink(&moved, &p).unwrap();
    refused(check(t.path()), "artifact terminal_policy path may not traverse a reparse point");
}

#[test]
fn manifest_inventory_and_header_refusals() {
    let cases: Vec<Mutation> = vec![
        (Box::new(|m| m["schema_version"] = json!("x")), "manifest schema version is not supported"),
        (Box::new(|m| m["packet_id"] = json!("x")), "manifest packet identifier is not licensed"),
        (Box::new(|m| m["authority_effect"] = json!("Promote")), "manifest must declare AuthorityEffect None"),
        (Box::new(|m| m["manifest_trust_boundary"] = json!("x")), "proposal-external trust boundary"),
        (Box::new(|m| m["terminal_policy"] = json!("x")), "manifest terminal policy is not the bounded open policy"),
        (Box::new(|m| m["evidence_ceiling"] = json!("")), "manifest evidence ceiling must be a non-empty string"),
        (Box::new(|m| m["tcb"]["hash_algorithm"] = json!("MD5")), "manifest names an unsupported hash algorithm"),
        (Box::new(|m| m["tcb"]["custody_assumption"] = json!(" ")), "manifest tcb custody_assumption must be a non-empty string"),
        (Box::new(|m| m["execution_profile"]["runtime"] = json!("x")), "manifest execution profile is not the declared bounded profile"),
        (Box::new(|m| m["execution_profile"]["lean_toolchain"] = json!("x")), "manifest Lean toolchain is not the declared bounded toolchain"),
        (Box::new(|m| m["artifacts"] = json!({})), "manifest artifacts must be an array"),
        (Box::new(|m| { m["artifacts"].as_array_mut().unwrap().pop(); }), "manifest does not bind the exact artifact inventory"),
        (Box::new(|m| m["artifacts"][1] = m["artifacts"][0].clone()), "manifest contains a duplicate artifact role"),
        (Box::new(|m| m["artifacts"][0]["role"] = json!("oracle")), "manifest names an unlicensed artifact role oracle"),
        (Box::new(|m| m["artifacts"][0]["kind"] = json!("contract")), "artifact proposal does not use its licensed kind"),
        (Box::new(|m| m["artifacts"][0]["sha256"] = json!("ABC")), "artifact proposal has an invalid SHA-256 digest"),
        (Box::new(|m| m["artifacts"][0]["path"] = m["artifacts"][1]["path"].clone()), "artifact proposal does not use its licensed path"),
    ];
    for (mutate, needle) in cases {
        let t = fixture();
        let m = path(t.path(), "packet_manifest.json");
        let mut manifest = load(&m);
        mutate(&mut manifest);
        store(&m, &manifest);
        refused(check(t.path()), needle);
    }
}

#[test]
fn proposal_and_contract_refusals() {
    let proposal: Vec<Mutation> = vec![
        (Box::new(|p| p["authority_effect"] = json!("x")), "proposal must declare AuthorityEffect None"),
        (Box::new(|p| p["source_claimed_pass"] = json!("true")), "proposal source_claimed_pass must be Boolean"),
        (Box::new(|p| p["transitions"] = json!({})), "proposal transitions must be an array"),
        (Box::new(|p| { p["transitions"].as_array_mut().unwrap().pop(); }), "one transition for every configuration"),
        (Box::new(|p| p["transitions"][0]["to"] = json!("nowhere")), "transition configuration is outside the declared carrier"),
        (Box::new(|p| p["transitions"][0]["outcome"] = json!("jump")), "transition outcome is outside the declared carrier"),
        (Box::new(|p| p["transitions"][1]["from"] = p["transitions"][0]["from"].clone()), "proposal contains a duplicate transition source"),
        (Box::new(|p| p["transitions"][0]["from"] = json!("")), "transition from must be a non-empty string"),
    ];
    for (mutate, needle) in proposal {
        let t = fixture();
        edit(t.path(), "transition_proposal.json", "proposal", |p| mutate(p));
        refused(invoke(t.path()), needle);
    }
    let contract: Vec<Mutation> = vec![
        (Box::new(|c| c["schema_version"] = json!("x")), "contract schema version is not supported"),
        (Box::new(|c| c["contract_id"] = json!("x")), "contract identifier is not licensed"),
        (Box::new(|c| c["authority_effect"] = json!("x")), "contract must declare AuthorityEffect None"),
        (Box::new(|c| c["clean_terminal_rejects"] = json!(["haltedMarked", "haltedMarked"])), "contains duplicate values"),
        (Box::new(|c| c["clean_terminal_rejects"] = json!(["haltedBlank"])), "differs from its declared finite carrier"),
        (Box::new(|c| c["marked_cell_accepts"] = json!(["runningMarked", 1])), "must contain only strings"),
        (Box::new(|c| c["marked_cell_accepts"] = json!("runningMarked")), "must be an array of strings"),
        (Box::new(|c| c["reports"]["full_report"] = json!("x")), "contract report interfaces are not the declared pair"),
        (Box::new(|c| c["reports"]["control_only_report"] = json!("x")), "contract report interfaces are not the declared pair"),
        (Box::new(|c| c["expected"]["required_marked_countertrace"] = json!("haltedMarked")), "required_marked_countertrace is not licensed"),
        (Box::new(|c| c["expected"]["control_only_authorization"] = json!("x")), "control_only_authorization is not licensed"),
        (Box::new(|c| c["expected"]["clean_terminal_preserved"] = json!(false)), "declared clean-terminal result"),
        (Box::new(|c| c["expected"]["full_report_adequate"] = json!(false)), "declared full-report adequacy result"),
    ];
    for (mutate, needle) in contract {
        let t = fixture();
        edit(t.path(), "transition_contract.json", "contract", |c| mutate(c));
        refused(invoke(t.path()), needle);
    }
}

#[test]
fn evaluation_follows_the_table() {
    let r = repo();
    let proposal = load(&path(&r, "transition_proposal.json"));
    let contract = load(&path(&r, "transition_contract.json"));
    // Send runningMarked to haltedMarked: clean terminal broken, so the declared result disagrees.
    let mut p = proposal.clone();
    for row in p["transitions"].as_array_mut().unwrap() {
        if row["from"] == "runningMarked" {
            row["to"] = json!("haltedMarked");
        }
    }
    refused(rp::transition_evaluation(&p, &contract), "declared clean-terminal result");
    let mut c = contract.clone();
    c["expected"]["clean_terminal_preserved"] = json!(false);
    // With the expectation changed, runningMarked is no longer a countertrace.
    refused(rp::transition_evaluation(&p, &c), "did not find the required marked-cell countertrace");
    // Give every row its own outcome where possible: the control report separates the marked cells.
    let mut q = proposal.clone();
    let outcomes = ["advance", "halt", "stay", "advance"];
    for (row, o) in q["transitions"].as_array_mut().unwrap().iter_mut().zip(outcomes) {
        row["outcome"] = json!(o);
    }
    let mut c2 = contract.clone();
    c2["expected"]["control_only_report_adequate"] = json!(true);
    c2["expected"]["control_only_authorization"] = json!("eligible_for_scoped_decision");
    refused(rp::transition_evaluation(&q, &c2), "control_only_authorization is not licensed");
}

#[test]
fn map_path_redirects_only_licensed_prefixes() {
    assert_eq!(rp::map_path("lean4/genx/lean-toolchain"), "atlas/papers/000_anomalon_cosmos/ANA-004-WDP/docs/authorization_incompleteness/evidence/reconstructed/lean-toolchain");
    assert_eq!(rp::map_path(&format!("{}x.json", rp::ORIGINAL_PREFIX)), "atlas/papers/000_anomalon_cosmos/ANA-004-WDP/docs/authorization_incompleteness/evidence/original/x.json");
    assert_eq!(rp::map_path("other/x.json"), "other/x.json");
}

#[test]
fn formal_replay_of_bound_original_lean_files() {
    // Integration: runs only where elan is installed.
    if std::process::Command::new("elan").arg("--version").output().is_err() {
        return;
    }
    let result = rp::verify(&repo(), Some((rp::DEFAULT_TOOLCHAIN, "elan")), rp::DEFAULT_MANIFEST);
    assert_eq!(result["verification_status"], "verified", "{result}");
    assert_eq!(result["formal_replay"], "pass");
    assert_eq!(result["terminal"], "open");
}

#[test]
fn toolchain_file_must_match_the_declared_runtime() {
    let t = fixture();
    let manifest = load(&path(t.path(), "packet_manifest.json"));
    let artifact = manifest["artifacts"].as_array().unwrap().iter().find(|a| a["role"] == "lean_toolchain").unwrap();
    std::fs::write(t.path().join(rp::map_path(artifact["path"].as_str().unwrap())), "leanprover/lean4:v4.35.0\n").unwrap();
    redigest(t.path(), "lean_toolchain");
    refused(check(t.path()), "Lean toolchain file does not match the declared runtime");
}
