use codex_check_common::recorded_path;
use codex_check_common::{repo_root,sha256_hex};
use checks_g09::lean_mutation::{run_captured,Compiled};
use checks_g07::lggr_collision as target;
use std::{env,fs,path::Path,process::Command,time::{Duration,SystemTime,UNIX_EPOCH}};
use serde_json::{json,Value};
#[allow(dead_code)]
#[path="../../../../../dag/derivations/09_information/lggr_collision_recovery/source/rust/canon.rs"] mod canon;
#[allow(dead_code)]
#[path="../../../../../dag/derivations/09_information/lggr_collision_recovery/source/rust/descent.rs"] mod descent;
#[allow(dead_code)]
#[path="../../../../../dag/derivations/09_information/lggr_collision_recovery/source/rust/streaming.rs"] mod streaming;
pub type Q=num_rational::BigRational;
pub fn q(n:i64)->Q {Q::from_integer(n.into())}
const LEAN_DIR: &str = "lean4/DerivationSources/N09Information/LggrCollisionRecovery";
// Current replay inputs. The recorded run at 4be6a1d1 keeps its own source hashes.
const PINS:&[(&str,&str)]=&[("lean4/DerivationSources/N09Information/LggrCollisionRecovery/Source/Lean4/LggrVII.lean","bfa2af7f8da648ea0bd4e0a735f1f13ada50e6f25ece0ddf79fe1b2be19bfd6d"),
("lean4/DerivationSources/N09Information/LggrCollisionRecovery/Source/Lean4/LggrVIII.lean","3c9749e8eda8269012c4d076f76256089ac80c809a0eb2a0d6abf110e62daf3f"),
("dag/derivations/09_information/lggr_collision_recovery/source/rust/canon.rs","88f6f25c9d9c800bb1844a08569d4f38bde43b7e294c81d1be8dc505fca9f2ed"),
("dag/derivations/09_information/lggr_collision_recovery/source/rust/descent.rs","a1a8de2cc52fc430bf82724607b49473990d1686b12a9bf9f134613f51355f06"),
("dag/derivations/09_information/lggr_collision_recovery/source/rust/streaming.rs","46e3d97c56082498702fa94ece74069bf0e71513eeddd42a0483f2d59b6c107b"),
("fm/lean/Studies/N09Information/LggrCollisionRecovery/CollisionRecovery.lean","8fa87b8fc58ccad2ead47839bda2867ba41bbdb648181f5c7926c976f95c3d98"),
("fm/lean/ProofChecks/DerivationSources/N09Information/LggrCollisionRecovery/Oracle.lean","aba91d48a158d4f57df9697640a4811320b67b761783e6d50aa43e7449eb4fed"),
("code/rust/checks/checks_g07/lggr_collision.rs","92321b6494b7f2557c335f33e8057c7f25092269339416d13763e912e4986d3f"),
("code/rust/checks/checks_g07/Cargo.toml","440bdd37bf1fcdbda82058376435596bc139aabfea07bc7645e39557e026573c"),
("fm/lean/Math/WitnessedDifference/FiberMinimaxAcceptor.lean","6e521df06047e2ad80dae3c39c882ba9faae91211959609239429820d36d265b"),
("fm/lean/Math/WitnessedDifference/ComponentReports.lean","e80886ed8fa2387e0b2f6bedae6e8ca5c3be9e081e0c9568e59b9f22c6d5ffb2"),
("lean-toolchain","302cd63c54178885b89e669f33b38f12f4dd7ae7e5cac537b3203e3768d8fb2b"),
("code/rust/presentation/observers/kernels.rs","47b8495522f84b18f01269b39dc70085fa35750100b3e3fa99cd3abfc8c982b3"),
("code/rust/presentation/observers/finite.rs","689bb88f6868518118c3c3d0550d3e7fb57efbf68ca0895a4cf6af759a0c6f24"),
("code/rust/wdp_standalone_calculi/witnessed_reasoning.rs","93fec7f3d2b1f4c0df66799c9fa791d0de094d97bc1fa27bdde09457ba7d3bf2"),
("code/rust/spine/information/decoder_minimax.rs","c3bc366fc8faeebb9e7e5bbdf2f584659fbadf5c999873df46393d0a6ac0d1c3")];
fn verify_inputs() {
    let root = repo_root();
    for &(path, digest) in PINS {
        let bytes = fs::read(recorded_path(&root, path)).expect(path);
        let hash = if path.to_ascii_lowercase().contains("/source/") {
            sha256_hex(&bytes)
        } else {
            sha256_hex(std::str::from_utf8(&bytes).unwrap().replace("\r\n", "\n").as_bytes())
        };
        assert_eq!(hash, digest, "input {path}");
    }
}
fn convert(r:&descent::Row)->target::Row{target::Row{state_id:r.state_id.clone(),report:r.report.clone(),query:r.query.clone()}}
#[test]
fn runtime_source_parity(){
 verify_inputs();let(mut tables,mut prefixes,mut floors,mut post)=(0usize,0usize,0usize,0usize);
 for n in 0..=5u32 {for code in 0..6usize.pow(n){
 let rows:Vec<_>=(0..n).map(|i|{let v=(code/6usize.pow(i))%6;descent::Row{state_id:format!("x{}",n-i),report:json!(v/2),query:json!(v%2)}}).collect();
 let newrows:Vec<_>=rows.iter().map(convert).collect();
 match(descent::analyze(&rows),target::analyze(&newrows)){
 (descent::Descent::Decoder(a),target::Descent::Decoder(b))=>assert_eq!(a,b),
 (descent::Descent::Collision(a,b),target::Descent::Collision(c,d))=>assert_eq!((a,b),(c,d)),_=>panic!("variant mismatch")}
 let mut old=streaming::FiberMonitor::default();let mut new=target::FiberMonitor::default();
 for r in &rows{assert_eq!(old.observe(&r.state_id,&r.report,&r.query),new.observe(&r.state_id,&r.report,&r.query));assert_eq!(old.collision,new.collision);prefixes+=1;}
 tables+=1;
 }}
 for pc in 0..27usize{for qc in 0..8usize{for ec in 0..8usize{let p:Vec<_>=(0..3).map(|i|(pc/3usize.pow(i))%3).collect();let qv:Vec<_>=(0..3).map(|i|(qc>>i)&1).collect();for i in 0..3{for j in 0..3{let a=descent::Row{state_id:format!("{i}"),report:json!(p[i]),query:json!(qv[i])};let b=descent::Row{state_id:format!("{j}"),report:json!(p[j]),query:json!(qv[j])};let e=|v:&Value|json!((ec>>v.as_u64().unwrap())&1);let err=target::report_only_errors_on_collision(e,&convert(&a),&convert(&b));assert_eq!(err,descent::report_only_errors_on_collision(e,&a,&b));if p[i]==p[j]&&qv[i]!=qv[j]{assert!(err>=1);}floors+=1;}}}}}
 for pc in 0..27usize{for fc in 0..27usize{let p:Vec<_>=(0..3).map(|i|(pc/3usize.pow(i))%3).collect();let f:Vec<_>=(0..3).map(|i|(fc/3usize.pow(i))%3).collect();for i in 0..3{for j in 0..3{if p[i]==p[j]{assert_eq!(f[p[i]],f[p[j]]);post+=1;}}}}}
 let big:Value=serde_json::from_str("123456789012345678901234567890123456789").unwrap();let values=vec![json!(null),json!(true),json!(1),json!("1"),json!(1.0),json!([1,true]),json!({"b":2,"a":1}),json!("é😀"),json!("\u{7f}"),big];
 for(i,v)in values.iter().enumerate(){for(j,w)in values.iter().enumerate(){let rs=vec![target::Row{state_id:"a".into(),report:v.clone(),query:json!(false)},target::Row{state_id:"b".into(),report:w.clone(),query:json!(true)}];assert_eq!(matches!(target::analyze(&rs),target::Descent::Collision(..)),i==j);}}
 let mut old=streaming::FiberMonitor::default();let mut new=target::FiberMonitor::default();for q in [0,1,0]{assert_eq!(old.observe("same",&json!(0),&json!(q)),new.observe("same",&json!(0),&json!(q)));assert_eq!(old.collision,new.collision);}assert_eq!(new.collision,Some(("same".into(),"same".into())));
 assert_eq!((tables,prefixes,floors),(9331,44790,15552));println!("PASS tables={tables} prefix_updates={prefixes} error_counts={floors} postprocessing_equalities={post} typed_json_pairs=100 duplicate_ID_latch=preserved");
}
fn lean(root:&Path,scratch:&Path,args:&[&str])->Compiled{let mut c=Command::new("lean");c.args(args).current_dir(root).env("LEAN_PATH",env::join_paths([scratch,&root.join(".lake/build/lib/lean")]).unwrap());run_captured(c,Some(Duration::from_secs(240)))}
fn ok(r:Compiled,label:&str)->String{assert!(r.ok(),"{label}: {}",r.out);r.out.replace("\r\n","\n")}
#[test]
fn exact_lean_recovery_and_oracle(){
 verify_inputs();let root=repo_root();let scratch=root.join(".lake/lggr_collision_recovery").join(format!("{}-{}",std::process::id(),SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()));fs::create_dir_all(&scratch).unwrap();
 let mut cmd=Command::new("lake");cmd.args(["build","+WitnessedDifference.FiberMinimaxAcceptor"]).current_dir(&root);ok(run_captured(cmd,Some(Duration::from_secs(180))),"canonical build");
 for module in ["LggrVII", "LggrVIII"] {
     let source = recorded_path(&root, format!("{LEAN_DIR}/Source/Lean4/{module}.lean"));
     let source_root = source.parent().unwrap();
     let object = scratch.join(format!("{module}.olean"));
     let run = lean(&root, &scratch, &["-R", source_root.to_str().unwrap(), "-o",
                   object.to_str().unwrap(), source.to_str().unwrap()]);
     fs::write(scratch.join(format!("{module}.txt")), &run.out).unwrap();
     ok(run, module);
 }
 let src=root.join(LEAN_DIR).join("CollisionRecovery.lean");let obj=scratch.join("CollisionRecovery.olean");let r=lean(&root,&scratch,&["-R",LEAN_DIR,"-o",obj.to_str().unwrap(),src.to_str().unwrap()]);fs::write(scratch.join("proof.txt"),&r.out).unwrap();let proof=ok(r,"recovery");
 for name in ["recover_collision","recover_postprocessing","recover_ceiling","recover_extension","recover_stream_postprocessing","recover_stream_ceiling","recover_single_error_bound"]{assert!(proof.lines().any(|l|l==format!("'LggrCollisionRecovery.{name}' does not depend on any axioms")),"{name}: {proof}");}println!("{proof}");
 let r=lean(&root,&scratch,&[&format!("{LEAN_DIR}/Oracle.lean")]);fs::write(scratch.join("oracle.txt"),&r.out).unwrap();let observed=ok(r,"oracle");let mut expected=String::new();
 for pc in 0..27usize{for qc in 0..8usize{for ec in 0..8usize{let p:Vec<_>=(0..3).map(|i|(pc/3usize.pow(i))%3).collect();let q:Vec<_>=(0..3).map(|i|(qc>>i)&1).collect();let global=(0..3).any(|i|(0..3).any(|j|p[i]==p[j]&&q[i]!=q[j]));for i in 0..3{for j in 0..3{let collision=p[i]==p[j]&&q[i]!=q[j];let err=usize::from(((ec>>p[i])&1)!=q[i])+usize::from(((ec>>p[j])&1)!=q[j]);expected.push_str(&format!("{pc} {qc} {ec} {i} {j} {collision} {global} {err} {}\n",err>0));}}}}}assert_eq!(observed,expected);println!("LEAN_RUST_ROWS {} SHA256 {}",observed.lines().count(),sha256_hex(observed.as_bytes()));
 let original=fs::read_to_string(src).unwrap();for(name,before,after)in[("decoder_allowed","¬ LggrVII.FactorsThrough p q","LggrVII.FactorsThrough p q"),("both_wrong","e (p x) ≠ q x ∨ e (p y) ≠ q y","e (p x) ≠ q x ∧ e (p y) ≠ q y"),("extension_reversed","sub : ∀ z, z ∈ ts → z ∈ us","sub : ∀ z, z ∈ us → z ∈ ts"),("error_floor_two","statePredictionError p q E y ≥ 1","statePredictionError p q E y ≥ 2")]{assert_eq!(original.matches(before).count(),1);let p=scratch.join(format!("{name}.lean"));fs::write(&p,original.replacen(before,after,1)).unwrap();let r=lean(&root,&scratch,&[p.to_str().unwrap()]);fs::write(scratch.join(format!("{name}.txt")),&r.out).unwrap();assert!(!r.ok()&&r.out.contains("error:"));let low=r.out.to_lowercase();assert!(!low.contains("unknown module")&&!low.contains("unknown identifier")&&!low.contains("unexpected token"),"{name}: {}",r.out);println!("REJECTED {name}");}
}
