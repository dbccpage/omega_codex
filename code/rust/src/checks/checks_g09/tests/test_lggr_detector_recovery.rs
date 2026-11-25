//! Execute unchanged source definitions and recovered proofs, then compare independent finite tables.
#[path = "support/lggr_custody.rs"]
mod lggr_custody;
use lggr_custody::input_path as recorded_path;
use codex_check_common::{repo_root,sha256_hex};
use checks_g09::lean_mutation::{run_captured,Compiled};
use checks_g09::lggr_epk::{DetectorAdequacyGuard,DetectorAdequacyStatus::*,EvaluatorVerdictTriple};
use checks_g09::expert_aggregation::VerdictInput;
use std::{env,fs,path::Path,process::Command,time::{Duration,SystemTime,UNIX_EPOCH}};
const LEAN_DIR: &str = "lean4/DerivationSources/N09Information/LggrDetectorRecovery";
const ARCHIVE:&str="atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4";
const LF_PINS:&[(&str,&str)]=&[
    ("lean4/DerivationSources/N09Information/LggrDetectorRecovery/DetectorRecovery.lean","dc55468b70deee4f8dd4dd16d4b1fe993c9453fea4b1e3ade59e7420acc147f4"),
    ("lean4/DerivationSources/N09Information/LggrDetectorRecovery/Oracle.lean","4c2883c56df5bdec1fc47f61ccf5e852d8535fb20808d0358bf1444cf9266b28"),
    ("lean4/WitnessedDifference/EvaluatorGluingDefect.lean","17084784861207dd2d35e67b30c81a6e3ac5f495bcb3bc757f2e71b71f31907e"),
    ("lean-toolchain","302cd63c54178885b89e669f33b38f12f4dd7ae7e5cac537b3203e3768d8fb2b"),
    ("code/rust/src/checks/checks_g09/src/lggr_epk/metrics.rs","c50661789474b0115318306598a0b7c5c1810ee6900c80989ef50f30c0ed0d92"),
    ("code/rust/src/checks/checks_g09/src/lggr_epk/data.rs","93ecce31223a9725f23f3a35a72565f359462ebe15182416eb4a76da96253cf6"),
];
const RAW_PINS:&[(&str,&str)]=&[
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/01_local_green_counterexample.lean","33d15d3ba1fa82213ead724b176cd4c0643a78532dd0ea4282c1dad2dbfcf8eb"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/02_delta_partition.lean","46cb89b84053de3048ac1083ec186732d00d30029ece2dac2fa85e1bdc44ca18"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/07_dashboard_insufficiency.lean","a27218d2d7bde525a21f8665c9c1d8d5083a0bf744f6717bf76fc46b9d42cbfe"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/09_defect_class_normal_forms.lean","cb5cb9a100f12b78ec204e2e60991da2d7496a524513616dc2f89a31ca81544f"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/10_egd_zero_gate.lean","0d33e82130b7397823f065253f38eb4833053bb1b69ff6aab9834b28949abbf2"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/11_egd_decomposition.lean","0f86440b0792acb1db568a31f1e660bc8f986c0eb09a0c6c53948b9dedf96cee"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/12_signed_defect_balance.lean","9896afe762875a3b3a129f3cc72a46fa2f3bdb3409a09e713f8762363b515a0a"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/13_two_rate_dashboard_insufficiency.lean","e7b423f1a7b37ae43949cbf557b3f5e49f4445ad031df4399ff54a064ebb227b"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/14_defect_moment_reconstruction.lean","21fb7acd829b62c72cb352695ae2da57d765071c786f5cd287869240b7950179"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/15_ngd_exposure_decomposition.lean","2f0ae644b67c4372abe67eddfce636ce70268b2e8eb92c65bb404f8c920c7826"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/primitive_difference.lean","76d9f9dc1ddd85ad293f026dbb7f0bc3437e169c2d37bee69ea8ba727926bb69"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/08_primitive_difference_bridge.lean","df956ccb2c60c954829d5a3ecc8d859fbe5ba7f8770b11e4d3492c6d1edee061"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/16_diagnostic_quotient_sufficiency.lean","fb5e2ef49b54b2e927d591e83c09f9e7000488845fe2fb6fb262bc358978e547"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/17_defect_packet_non_sufficiency.lean","a7aaacd09857f058cf883ec21710b8ee9d45a5f07a248a70053961a70b7bd811"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/22_detector_adequacy.lean","a5a0df55f51e4886a03d7039a09df6bdd23e756f90f83b8b675069b56d142eb4"),
];
const SOURCE_ORDER:&[&str]=&["01_local_green_counterexample","02_delta_partition","07_dashboard_insufficiency","09_defect_class_normal_forms","10_egd_zero_gate","11_egd_decomposition","12_signed_defect_balance","13_two_rate_dashboard_insufficiency","14_defect_moment_reconstruction","15_ngd_exposure_decomposition","primitive_difference","08_primitive_difference_bridge","16_diagnostic_quotient_sufficiency","17_defect_packet_non_sufficiency","22_detector_adequacy"];
fn raw_pins_match_archive() {
    assert_eq!(RAW_PINS.len(), SOURCE_ORDER.len());
    for ((path, _), name) in RAW_PINS.iter().zip(SOURCE_ORDER) {
        assert_eq!(*path, format!("{ARCHIVE}/{name}.lean"), "{path}");
    }
}
fn lean(root:&Path,scratch:&Path,args:&[&str])->Compiled {
    let mut c=Command::new("lean");
    c.args(args).current_dir(root).env("LEAN_PATH",env::join_paths([scratch,&root.join(".lake/build/lib/lean")]).unwrap());
    run_captured(c,Some(Duration::from_secs(180)))
}
fn success(r:Compiled,stage:&str)->String { assert!(r.ok(),"{stage}: {}",r.out);r.out.replace("\r\n","\n") }
#[test]
fn exact_detector_source_recovery() {
    raw_pins_match_archive();
    let root=repo_root();
    for (p,h) in LF_PINS {assert_eq!(sha256_hex(fs::read_to_string(recorded_path(&root, p)).unwrap().replace("\r\n","\n").as_bytes()),*h,"input {p}");}
    for (p,h) in RAW_PINS {assert_eq!(sha256_hex(&fs::read(recorded_path(&root, p)).unwrap()),*h,"source {p}");}
    let scratch=root.join(".lake/lggr_detector_recovery").join(format!("{}-{}",std::process::id(),SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()));
    fs::create_dir_all(&scratch).unwrap();
    let mut build=Command::new("lake");build.args(["build","WitnessedDifference.EvaluatorGluingDefect"]).current_dir(&root);
    success(run_captured(build,Some(Duration::from_secs(120))),"canonical build");
    let archive_dir = recorded_path(&root, ARCHIVE);
    for name in SOURCE_ORDER {
        let src=archive_dir.join(format!("{name}.lean"));let obj=scratch.join(format!("{name}.olean"));
        let r=lean(&root,&scratch,&["-R",archive_dir.to_str().unwrap(),"-o",obj.to_str().unwrap(),src.to_str().unwrap()]);
        fs::write(scratch.join(format!("source-{name}.txt")),&r.out).unwrap();success(r,name);
    }
    let obj=scratch.join("DetectorRecovery.olean");let src=root.join(LEAN_DIR).join("DetectorRecovery.lean");
    let r=lean(&root,&scratch,&["-R",LEAN_DIR,"-o",obj.to_str().unwrap(),src.to_str().unwrap()]);
    fs::write(scratch.join("proof.txt"),&r.out).unwrap();let proof=success(r,"recovery");
    for name in ["count_transport","ngd_transport","lrgr_transport","failure_transport","recover_H2a","failure_partition","recover_H2b","absent_red_counts","egd_transport","pgd_transport","egd_partition","recover_H2c","delta_transport","recover_H1_aligned","recover_H1_copied","recover_H1_constants","copied_needs_passing_peer"] {
        let prefix=format!("'LggrDetectorRecovery.{name}' ");
        let line=proof.lines().find(|line|line.starts_with(&prefix)).expect("missing actual axiom output");
        assert!(line.ends_with("does not depend on any axioms") || line.ends_with("depends on axioms: [propext, Quot.sound]") || line.ends_with("depends on axioms: [propext]"),"{line}");
    }
    assert!(!proof.contains("sorryAx") && !proof.contains("Classical.choice"));println!("{proof}");
    let r=lean(&root,&scratch,&[&format!("{LEAN_DIR}/Oracle.lean")]);fs::write(scratch.join("oracle.txt"),&r.out).unwrap();let observed=success(r,"oracle");
    let mut expected=String::new();let mut green_samples=0;let mut strict_samples=0;let mut aligned_samples=0;
    for n in 0..=4u32 {for code in 0..8usize.pow(n) {
        let triples:Vec<_>=(0..n).map(|k| {let v=(code>>(3*k))&7;((v&1)!=0,(v&2)!=0,(v&4)!=0)}).collect();
        let mut bins=[0usize;4];for &(a,b,g) in &triples {bins[2*(a&&b) as usize+g as usize]+=1;}
        let (lr,pg,ng,ok)=(bins[0],bins[1],bins[2],bins[3]);let eg=ng+pg;let fail=lr+ng;let pass=pg+ok;
        let green=lr+pg==0;let aligned=ng+pg==0;
        assert_eq!(n as usize-pass,ng+lr);assert_eq!(ng<fail,lr>0);
        if green {green_samples+=1;assert_eq!(lr,0);assert_eq!(pg,0);assert_eq!(ng,eg);assert_eq!(eg,n as usize-pass);}
        if lr>0 {strict_samples+=1;}if aligned {aligned_samples+=1;}
        expected.push_str(&format!("{n} {code} {ng} {pg} {lr} {eg} {fail} {pass} {ng} {pg} {lr} {eg} {fail} {} {}\n",green as u8,aligned as u8));
        // Independently compute observed warning cases and exercise the existing P3 implementation.
        let ts:Vec<_>=triples.iter().map(|&(a,b,g)|EvaluatorVerdictTriple::new(VerdictInput::Bool(a),VerdictInput::Bool(b),VerdictInput::Bool(g)).unwrap()).collect();
        let mut warnings=vec![];
        if n==0 {warnings.push(ALL_REJECTING);}else {
            let c1=triples.iter().filter(|t|t.0).count();let c2=triples.iter().filter(|t|t.1).count();
            if green {warnings.push(VACUOUS_LOCAL);}if c1==0||c2==0 {warnings.push(ALL_REJECTING);}
            if ng+ok==0 && c1>0 && c2>0 {warnings.push(CONSTANT_LOCAL_PRODUCT_ZERO);}
            if pass==0 {warnings.push(CONSTANT_GLOBAL_REJECT);}if fail==0 {warnings.push(CONSTANT_GLOBAL_ACCEPT);}
            if aligned {warnings.push(OBSERVED_AGREEMENT_SAMPLE_LEVEL);}if warnings.is_empty(){warnings.push(NO_LISTED_DEGENERACY_OBSERVED);}
        }
        assert_eq!(DetectorAdequacyGuard::audit::<()>(&ts,None,None),warnings,"warning fixture {n}/{code}");
    }}
    assert_eq!(observed,expected);assert_eq!(observed.lines().count(),4681);
    assert!(green_samples>0 && strict_samples>0 && aligned_samples>0);
    println!("ROWS 4681 SHA256 {} GREEN {green_samples} STRICT {strict_samples} ALIGNED {aligned_samples}",sha256_hex(observed.as_bytes()));
    let original=fs::read_to_string(&src).unwrap();
    for (name,before,after) in [
        ("wrong_global_transport","⟨t.e1,t.e2,t.eg⟩","⟨t.e1,t.e2,!t.eg⟩"),
        ("ngd_is_not_lrgr_witness","guard.lrgrWitness","guard.ngdWitness"),
        ("wrong_complement","samples.length - globalPassCount samples = classCount","samples.length + globalPassCount samples = classCount"),
        ("green_condition_required","(green : ∀ t ∈ samples, isLocalGreenTriple t = true)","(green : True)"),
        ("aligned_defect_wrong","(aligned : g = (a && b)) : deltaEval a b g = 0","(aligned : g = (a && b)) : deltaEval a b g = 1"),
        ("copied_peer_required","(v : Bool) : deltaEval v true v = 0","(v : Bool) : deltaEval v false v = 0")
    ] {
        assert!(original.contains(before));let p=scratch.join(format!("{name}.lean"));fs::write(&p,original.replacen(before,after,1)).unwrap();
        let r=lean(&root,&scratch,&[p.to_str().unwrap()]);fs::write(scratch.join(format!("{name}.txt")),&r.out).unwrap();
        assert!(!r.ok() && r.out.contains("error:"),"false control {name}: {}",r.out);
        assert!(!r.out.contains("unknown module") && !r.out.contains("unknown identifier") && !r.out.contains("unexpected token"),"invalid control {name}: {}",r.out);
        println!("REJECTED {name}");
    }
    println!("PASS: 4 claim records; 17 theorem axiom audits; 4681 source/canonical/Rust rows and existing warning comparisons; 6 rejected controls");
}
