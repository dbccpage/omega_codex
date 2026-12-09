//! Exact published carrier statements recovered through existing Omega proofs.
#[path = "support/lggr_custody.rs"]
mod lggr_custody;
use lggr_custody::input_path as recorded_path;
use codex_check_common::{repo_root, sha256_hex};
use checks_g09::lean_mutation::{run_captured, Compiled};
use std::{env, fs, path::Path, process::Command, time::{Duration, SystemTime, UNIX_EPOCH}};
const LEAN_DIR: &str = "lean4/DerivationSources/N09Information/LggrCarrierRecovery";
const ARCHIVE: &str = "atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4";
// These literals are bound by the standard execution receipt through this test file.
// Editing a separate manifest cannot silently change the checked proof/oracle/source inputs.
const PINNED_LF_INPUTS: &[(&str, &str)] = &[
    ("fm/lean/Studies/N09Information/LggrCarrierRecovery/CarrierRecovery.lean", "a4e38c23434f6cb2d364c18a5a8fa54e46cdb72ac53d9e50554481213a97b34e"),
    ("fm/lean/ProofChecks/DerivationSources/N09Information/LggrCarrierRecovery/Oracle.lean", "ec4fa45b7111d3c93878707446a46b38d762cd435d41a9a2a7d7ea08bc588604"),
    ("fm/lean/WitnessedDifference/EvaluatorGluingDefect.lean", "17084784861207dd2d35e67b30c81a6e3ac5f495bcb3bc757f2e71b71f31907e"),
    ("fm/lean/Math/WitnessedDifference/FiberMinimaxAcceptor.lean", "6e521df06047e2ad80dae3c39c882ba9faae91211959609239429820d36d265b"),
    ("fm/lean/Studies/ZeroEquivalence.lean", "493f9d4a76a88e0a5648052346f773ff0ad1aa2d3d6d381c4eba2e0c6eb8085d"),
    ("fm/lean/PrimitiveDifference.lean", "8ea8cc47eae4bedcc2a0e00b6af257313918b2165a159f85f54f866da03d41c8"),
    ("lean-toolchain", "302cd63c54178885b89e669f33b38f12f4dd7ae7e5cac537b3203e3768d8fb2b"),
];
const PINNED_RAW_SOURCES: &[(&str, &str)] = &[
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/01_local_green_counterexample.lean", "33d15d3ba1fa82213ead724b176cd4c0643a78532dd0ea4282c1dad2dbfcf8eb"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/primitive_difference.lean", "76d9f9dc1ddd85ad293f026dbb7f0bc3437e169c2d37bee69ea8ba727926bb69"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/21_carrier_kernel_quotient.lean", "0869eecc6941a14259b0718537ef7650bfbd90f175e83bf6ce02f5c9c0c9001e"),
];
const SOURCE_ORDER: &[&str] = &["01_local_green_counterexample", "primitive_difference", "21_carrier_kernel_quotient"];
fn raw_pins_match_archive() {
    assert_eq!(PINNED_RAW_SOURCES.len(), SOURCE_ORDER.len());
    for ((path, _), name) in PINNED_RAW_SOURCES.iter().zip(SOURCE_ORDER) {
        assert_eq!(*path, format!("{ARCHIVE}/{name}.lean"), "{path}");
    }
}
fn lean(root: &Path, scratch: &Path, args: &[&str]) -> Compiled {
    let mut cmd = Command::new("lean");
    cmd.args(args).current_dir(root).env("LEAN_PATH", env::join_paths([scratch, &root.join(".lake/build/lib/lean")]).unwrap());
    let seconds = if args.last().is_some_and(|arg| arg.ends_with("/Oracle.lean")) { 300 } else { 120 };
    run_captured(cmd, Some(Duration::from_secs(seconds)))
}
fn ok(result: Compiled, stage: &str) -> String {
    assert!(result.ok(), "{stage}: {}", result.out);
    result.out.replace("\r\n", "\n")
}
fn bit(mask: usize, index: usize) -> usize { (mask >> index) & 1 }
fn packet(p: usize, q: usize, i: usize) -> (usize, usize) { (bit(p, i & 1), bit(q, (i >> 1) & 1)) }
fn signed(local: usize, global: usize) -> i32 { match (local,global) { (1,0) => -1, (0,1) => 1, _ => 0 } }
#[test]
fn source_carrier_family_recovers_with_actual_lean() {
    raw_pins_match_archive();
    let root = repo_root();
    for (path, digest) in PINNED_LF_INPUTS {
        let bytes = fs::read_to_string(recorded_path(&root, path)).unwrap().replace("\r\n", "\n");
        assert_eq!(sha256_hex(bytes.as_bytes()), *digest, "receipt-bound input changed: {path}");
    }
    for (path, digest) in PINNED_RAW_SOURCES {
        assert_eq!(sha256_hex(&fs::read(recorded_path(&root, path)).unwrap()), *digest, "receipt-bound published source changed: {path}");
    }
    let manifest: serde_json::Value = serde_json::from_slice(&fs::read(root.join("anomalon/omega_engine_operations/operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_carrier_recovery.json")).unwrap()).unwrap();
    for (path, expected) in manifest["inputs_sha256_lf"].as_object().unwrap() {
        lggr_custody::check_text(&root, &serde_json::json!({"path": path, "sha256_lf": expected}));
    }
    for source in manifest["published_sources"].as_array().unwrap() {
        assert_eq!(sha256_hex(&fs::read(recorded_path(&root, source["omega_path"].as_str().unwrap())).unwrap()), source["sha256"].as_str().unwrap());
    }
    let scratch = root.join(".lake/lggr_carrier_recovery").join(format!("{}-{}", std::process::id(), SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()));
    fs::create_dir_all(&scratch).unwrap();
    let mut build = Command::new("lake");
    build.args(["build", "WitnessedDifference.EvaluatorGluingDefect", "WitnessedDifference.FiberMinimaxAcceptor", "ZeroEquivalence"]).current_dir(&root);
    ok(run_captured(build, Some(Duration::from_secs(120))), "canonical modules");
    let archive_dir = recorded_path(&root, ARCHIVE);
    for name in SOURCE_ORDER {
        let source = archive_dir.join(format!("{name}.lean"));
        let object = scratch.join(format!("{name}.olean"));
        ok(lean(&root, &scratch, &["-R", archive_dir.to_str().unwrap(), "-o", object.to_str().unwrap(), source.to_str().unwrap()]), name);
    }
    let source = root.join(LEAN_DIR).join("CarrierRecovery.lean");
    let object = scratch.join("CarrierRecovery.olean");
    let proof = ok(lean(&root, &scratch, &["-R", LEAN_DIR, "-o", object.to_str().unwrap(), source.to_str().unwrap()]), "recovery");
    for name in ["from_to", "to_from", "bool_int_transport", "local_product_transport", "delta_transport", "recover_I1", "recover_I2", "recover_I3", "recover_I4", "recover_I5", "recover_I6", "recover_I7a"] {
        assert!(proof.contains(&format!("'LggrCarrierRecovery.{name}' does not depend on any axioms")), "{name}: {proof}");
    }
    assert!(proof.contains("'LggrCarrierRecovery.recover_I7b' depends on axioms: [Quot.sound]"));
    assert!(!proof.contains("sorryAx"));
    fs::write(scratch.join("proof.txt"), &proof).unwrap();
    println!("{proof}");
    let oracle = lean(&root, &scratch, &[&format!("{LEAN_DIR}/Oracle.lean")]);
    fs::write(scratch.join("oracle-output.txt"), &oracle.out).unwrap();
    let observed = ok(oracle, "finite oracle");
    let mut expected = String::new();
    let mut active = 0usize;
    let mut without_class = 0usize;
    let mut without_green = 0usize;
    let mut without_mixing = 0usize;
    for p in 0..4 { for q in 0..4 { for a in 0..4 { for b in 0..4 { for g in 0..16 { for i in 0..4 { for j in 0..4 {
        let px=packet(p,q,i); let py=packet(p,q,j);
        let lx=bit(a,px.0)*bit(b,px.1); let ly=bit(a,py.0)*bit(b,py.1);
        let gx=bit(g,i); let gy=bit(g,j);
        let same=px==py; let green=lx==1; let mixed=gx!=gy;
        let dx=signed(lx,gx); let dy=signed(ly,gy);
        if same { assert_eq!(lx,ly); }
        if same && green && mixed { active+=1; assert!(dx == -1 || dy == -1); assert!(gx+gy<lx+ly); }
        if !same && green && mixed && dx != -1 && dy != -1 { without_class+=1; }
        if same && !green && mixed && dx != -1 && dy != -1 { without_green+=1; }
        if same && green && !mixed && dx != -1 && dy != -1 { without_mixing+=1; }
        expected.push_str(&format!("P {p} {q} {a} {b} {g} {i} {j} {} {} {} {dx} {dy} {dx} {dy} {lx} {ly} {gx} {gy}\n", same as usize, green as usize, mixed as usize));
    }}}}}}}
    assert!(active>0 && without_class>0 && without_green>0 && without_mixing>0);
    for p in 0..4 { for e in 0..4 { for t in 0..4 { for i in 0..2 { for j in 0..2 {
        let same=bit(p,i)==bit(p,j); let ei=bit(e,bit(p,i)); let ej=bit(e,bit(p,j)); let ti=bit(t,i); let tj=bit(t,j);
        if same { assert_eq!(ei,ej); if ti!=tj {assert!(ei!=ti || ej!=tj);} }
        expected.push_str(&format!("C {p} {e} {t} {i} {j} {} {ei} {ej} {ti} {tj}\n",same as usize));
    }}}}}
    for p in 0..4 { for q in 0..4 { for a in 0..4 { for b in 0..4 { for g in 0..16 { for i in 0..4 {
        let pair=packet(p,q,i); let local=bit(a,pair.0)*bit(b,pair.1); let global=bit(g,pair.0+2*pair.1);
        expected.push_str(&format!("Q {p} {q} {a} {b} {g} {i} {local} {global}\n"));
    }}}}}}
    assert_eq!(observed.lines().count(),82176);
    assert_eq!(observed,expected,"ordered source/canonical/Rust comparison");
    fs::write(scratch.join("comparison.txt"), &observed).unwrap();
    println!("ROWS 82176 SHA256 {} ACTIVE {active} NO_CLASS {without_class} NO_GREEN {without_green} NO_MIXING {without_mixing}",sha256_hex(observed.as_bytes()));
    let original=fs::read_to_string(&source).unwrap();
    let mutants=[
        ("wrong_bool_embedding", "PaperAE004.b2i v = WitnessedDifference.EvaluatorGluingDefect.b2i v", "PaperAE004.b2i v = WitnessedDifference.EvaluatorGluingDefect.b2i (!v)"),
        ("wrong_defect_sign", "PaperAE004.deltaComposed p q a b g d = -1 := by", "PaperAE004.deltaComposed p q a b g d = 1 := by"),
        ("missing_same_carrier", "(same : PaperAE004.jointCarrier p q c = PaperAE004.jointCarrier p q c')", "(same : True)"),
        ("missing_green", "(green : PaperAE004.LocallyGreen p q a b c)", "(green : True)"),
        ("missing_mixing", "(mixed : g c ≠ g c')", "(mixed : True)"),
        ("wrong_gap_direction", "PaperAE004.b2i (g c) + PaperAE004.b2i (g c') <", "PaperAE004.b2i (g c) + PaperAE004.b2i (g c') >"),
        ("all_traces_wrong", "∃ s : A, PaperAE004.inducedEvaluator p e s ≠ t s", "∀ s : A, PaperAE004.inducedEvaluator p e s ≠ t s"),
        ("missing_factor_invariance", "(invariant : (PaperAE004.jointCarrierPD p q).InvariantCongruent g)", "(invariant : True)"),
        ("missing_nonfactor_collision", "(different : g x ≠ g y)", "(different : True)"),
    ];
    for (label,before,after) in mutants {
        assert!(original.contains(before), "missing mutation anchor {label}");
        let mutant=scratch.join(format!("{label}.lean"));
        fs::write(&mutant,original.replacen(before,after,1)).unwrap();
        let result=lean(&root,&scratch,&[mutant.to_str().unwrap()]);
        assert!(!result.ok() && result.out.contains("error:"), "false control survived {label}: {}",result.out);
        assert!(!result.out.contains("unknownIdentifier") && !result.out.contains("unknown module") && !result.out.contains("unexpected token"), "infrastructure failure {label}: {}",result.out);
        fs::write(scratch.join(format!("{label}.txt")),result.out).unwrap();
        println!("REJECTED {label}");
    }
    println!("PASS: 8 source claims; 13 declaration axiom audits; 82176 exact ordered rows; 9 rejected controls");
}
