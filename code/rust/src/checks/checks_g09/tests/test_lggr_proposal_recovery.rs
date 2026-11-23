//! Exact P5 recovery through existing finite sums and independent-corpus composition.
#[path = "support/lggr_custody.rs"]
mod lggr_custody;
use lggr_custody::input_path as recorded_path;
use codex_check_common::{repo_root,sha256_hex};
use checks_g09::lean_mutation::{run_captured,Compiled};
use std::{env,fs,path::Path,process::Command,time::{Duration,SystemTime,UNIX_EPOCH}};
const LEAN_DIR: &str = "lean4/DerivationSources/09_information/lggr_proposal_recovery";
const ARCHIVE:&str="atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4";
const LF_PINS:&[(&str,&str)]=&[
    ("lean4/DerivationSources/09_information/lggr_proposal_recovery/ProposalRecovery.lean","f94e6d27a437d8875b9e03dde78d8533c8d20e2fa4230a95ed9ef20f0063cf04"),
    ("lean4/DerivationSources/09_information/lggr_proposal_recovery/Oracle.lean","b98629dab87aefbd269d780831820b17e0224430b9977bbd6533339a8366efee"),
    ("lean4/WitnessedDifference/PathSum.lean","c80830766d961ae8c359c66d253ea14b676213d6d5fd9e8538269120fcf7719b"),
    ("lean4/WitnessedDifference/LggrIKernelComposition.lean","36b349d3284bce7bc593ce0b59781a540ff5bdd2cbbfcc4f7786e4eafdfc2bd9"),
    ("lean-toolchain","302cd63c54178885b89e669f33b38f12f4dd7ae7e5cac537b3203e3768d8fb2b"),
    ("code/rust/src/checks/checks_g09/tests/test_lggr_epk.rs","7fdc6f86b6d9250ead7bd6780ec1fc31cbda82a17caeaac0f67f49abdd52d7da"),
    ("code/rust/src/checks/checks_g09/src/lggr_epk/kernel.rs","353452889e4cf556a68d09004a365228611da213dcab315a4b8ab17b438b0dc8"),
    ("code/rust/src/checks/checks_g09/src/lggr_epk/data.rs","93ecce31223a9725f23f3a35a72565f359462ebe15182416eb4a76da96253cf6"),
];
const RAW_PINS:&[(&str,&str)]=&[
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/01_local_green_counterexample.lean","33d15d3ba1fa82213ead724b176cd4c0643a78532dd0ea4282c1dad2dbfcf8eb"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/02_delta_partition.lean","46cb89b84053de3048ac1083ec186732d00d30029ece2dac2fa85e1bdc44ca18"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/03_kernel_composition.lean","aa8ba48eb4138e337714c2d8ff50f13ea8cc3c4bcd47befdbb6c1c77a6bb06e6"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/03b_product_of_sums.lean","3142e58a5a550a60cec4a6ddafe59b5ab9e7e3be7958f8d5d7daf33f160ee465"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/04_defect_corrected_kernel.lean","0493a3f2d7de33469c240c3e89172700d5e08ca79656a60daea0ec53fcb711db"),
    ("atlas/archive/040_lggr/010_lggr_i_evaluated_path_kernels/lean4/05_proposal_weighted_composition.lean","d6b20aa4594ff27c596eb1df431e944f624740bef794e56ad5a6f6bf84dbdeda"),
];
const SOURCE_ORDER:&[&str]=&["01_local_green_counterexample","02_delta_partition","03_kernel_composition","03b_product_of_sums","04_defect_corrected_kernel","05_proposal_weighted_composition"];
fn raw_pins_match_archive() {
    assert_eq!(RAW_PINS.len(), SOURCE_ORDER.len());
    for ((path, _), name) in RAW_PINS.iter().zip(SOURCE_ORDER) {
        assert_eq!(*path, format!("{ARCHIVE}/{name}.lean"), "{path}");
    }
}
fn lean(root:&Path,scratch:&Path,args:&[&str])->Compiled {
    let mut c=Command::new("lean");c.args(args).current_dir(root).env("LEAN_PATH",env::join_paths([scratch,&root.join(".lake/build/lib/lean")]).unwrap());
    run_captured(c,Some(Duration::from_secs(180)))
}
fn success(r:Compiled,stage:&str)->String {assert!(r.ok(),"{stage}: {}",r.out);r.out.replace("\r\n","\n")}
fn digit(code:usize,k:u32)->i64 {((code/3usize.pow(k))%3) as i64}
fn ev(c:usize,k:u32,b:usize)->i64 {if b==1 {1-digit(c,k)}else{digit(c,k)-1}}
fn prop(c:usize,k:u32,b:usize)->i64 {digit(c,k)+b as i64}
fn action(c:usize,k:u32,b:usize)->i64 {digit(c,k)-b as i64-1}
fn rows(v:usize)->Vec<(Vec<usize>,Vec<usize>)> {
    let full=(vec![0,1],vec![0,1]);let ragged=(vec![1],vec![1,0]);
    match v {0=>vec![],1=>vec![(vec![],vec![0]),(vec![1],vec![])],2=>vec![full],3=>vec![full,ragged],4=>vec![full.clone(),full,ragged],_=>vec![(vec![1,0,1],vec![0,1]),ragged]}
}
#[test]
fn exact_proposal_source_and_independent_corpus() {
    raw_pins_match_archive();
    let root=repo_root();
    for (p,h)in LF_PINS {lggr_custody::check_text(&root,&serde_json::json!({"path":p,"sha256_lf":h}));}
    for (p,h)in RAW_PINS {assert_eq!(sha256_hex(&fs::read(recorded_path(&root, p)).unwrap()),*h,"published {p}");}
    let scratch=root.join(".lake/lggr_proposal_recovery").join(format!("{}-{}",std::process::id(),SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()));fs::create_dir_all(&scratch).unwrap();
    let mut build=Command::new("lake");build.args(["build","WitnessedDifference.LggrIKernelComposition"]).current_dir(&root);
    success(run_captured(build,Some(Duration::from_secs(180))),"canonical build");
    let archive_dir = recorded_path(&root, ARCHIVE);
    for n in SOURCE_ORDER {let src=archive_dir.join(format!("{n}.lean"));let obj=scratch.join(format!("{n}.olean"));let r=lean(&root,&scratch,&["-R",archive_dir.to_str().unwrap(),"-o",obj.to_str().unwrap(),src.to_str().unwrap()]);fs::write(scratch.join(format!("source-{n}.txt")),&r.out).unwrap();success(r,n);}
    let src=root.join(LEAN_DIR).join("ProposalRecovery.lean");let obj=scratch.join("ProposalRecovery.olean");let r=lean(&root,&scratch,&["-R",LEAN_DIR,"-o",obj.to_str().unwrap(),src.to_str().unwrap()]);fs::write(scratch.join("proof.txt"),&r.out).unwrap();let proof=success(r,"recovery");
    for name in ["sum_transport","flatten_map_transport","cartesian_transport","row_factor_from_omega","matrix_factor_from_omega","recover_P5_source","recover_P5_independent_corpus"] {
        let prefix=format!("'LggrProposalRecovery.{name}' ");let line=proof.lines().find(|l|l.starts_with(&prefix)).expect("missing axiom audit");
        assert!(line.ends_with("does not depend on any axioms")||line.ends_with("depends on axioms: [propext]")||line.ends_with("depends on axioms: [propext, Quot.sound]"),"{line}");
    }
    assert!(!proof.contains("Classical.choice")&&!proof.contains("sorryAx"));println!("{proof}");
    let r=lean(&root,&scratch,&[&format!("{LEAN_DIR}/Oracle.lean")]);fs::write(scratch.join("oracle.txt"),&r.out).unwrap();let observed=success(r,"oracle");
    let mut expected=String::new();let mut omissions=[0usize;3];let mut repeated=0;let mut prior=vec![0i64;729];
    for v in 0..6 {for code in 0..729 {
        let (mut z,mut matrix,mut no_q,mut no_a,mut no_e)=(0i64,0i64,0i64,0i64,0i64);
        for (ls,rs)in rows(v) {
            let lsum:i64=ls.iter().map(|&l|ev(code,0,l)*prop(code,2,l)*action(code,4,l)).sum();
            let rsum:i64=rs.iter().map(|&r|ev(code,1,r)*prop(code,3,r)*action(code,5,r)).sum();matrix+=lsum*rsum;
            for r in rs {for &l in &ls {let e=ev(code,0,l)*ev(code,1,r);let q=prop(code,2,l)*prop(code,3,r);let a=action(code,4,l)*action(code,5,r);z+=e*q*a;no_q+=e*a;no_a+=e*q;no_e+=q*a;}}
        }
        assert_eq!(z,matrix);for (i,wrong)in [no_q,no_a,no_e].into_iter().enumerate(){omissions[i]+=usize::from(wrong!=z);}
        if v==3 {prior[code]=z;}if v==4&&z!=prior[code]{repeated+=1;}
        expected.push_str(&format!("R {v} {code} {z} {matrix} {z} {no_q} {no_a} {no_e}\n"));
    }}
    for mask in 0..16 {for weights in 0..81 {
        let code=weights*9;let mut z=0i64;
        for b in 0..2 {for r in 0..2 {for l in 0..(if b==0 {2}else{1}) {
            let el=(mask>>(if b==0 {l}else{0}))&1;let er=(mask>>(r+2))&1;
            let ql=if b==0 {prop(code,2,l)}else{digit(code,2)+2};let al=if b==0 {action(code,4,l)}else{digit(code,4)-2};
            let qr=prop(code,3,r)+b as i64;let ar=action(code,5,r)-b as i64;
            z+=(el*er)as i64*ql*al*qr*ar;
        }}}
        expected.push_str(&format!("C {mask} {weights} {z} {z}\n"));
    }}
    assert_eq!(observed,expected);assert_eq!(observed.lines().count(),5670);assert!(omissions.iter().all(|&n|n>0)&&repeated>0);
    println!("ROWS 5670 SHA256 {} OMISSIONS {omissions:?} MULTIPLICITY {repeated}",sha256_hex(observed.as_bytes()));
    let original=fs::read_to_string(&src).unwrap();
    for (name,before,after)in [
        ("proposal_premise_disconnected","globalProposal p = proposalRight p.right * proposalLeft p.left","globalProposal p = 0"),
        ("action_premise_disconnected","globalAction p = actionRight p.right * actionLeft p.left","globalAction p = 0"),
        ("evaluator_premise_disconnected","globalEval p = evalRight p.right * evalLeft p.left","globalEval p = 0"),
        ("matrix_wrong_sign","flatKernel (rows.map BoundaryRow.pairs) (pairProductContribution wl wr) = matrixKernel rows wl wr","flatKernel (rows.map BoundaryRow.pairs) (pairProductContribution wl wr) = -matrixKernel rows wl wr"),
        ("independent_evaluator_or","= (er b r && el b l)","= (er b r || el b l)"),
        ("independent_proposal_adds","= qr b r * ql b l)","= qr b r + ql b l)"),
        ("independent_action_adds","= ar b r * al b l)","= ar b r + al b l)")
    ] {
        assert!(original.contains(before),"missing anchor {name}");let p=scratch.join(format!("{name}.lean"));fs::write(&p,original.replacen(before,after,1)).unwrap();let r=lean(&root,&scratch,&[p.to_str().unwrap()]);fs::write(scratch.join(format!("{name}.txt")),&r.out).unwrap();
        assert!(!r.ok()&&r.out.contains("error:"),"control {name}: {}",r.out);let lower=r.out.to_lowercase();assert!(!lower.contains("unknown module")&&!lower.contains("unknown identifier")&&!lower.contains("unexpected token"),"invalid control {name}: {}",r.out);println!("REJECTED {name}");
    }
    println!("PASS: exact source P5 and independent-corpus recovery; 7 axiom audits; 5670 exact rows; 7 rejected controls");
}
