//! Execute the finite decoder recovery and compare actual Lean lookups with both Rust implementations.
use codex_check_common::recorded_path;
use codex_check_common::{repo_root,sha256_hex};
use serde_json::json;
use std::{env,fs,path::Path,process::{Command,Output},time::{SystemTime,UNIX_EPOCH}};
#[allow(dead_code)]
#[path="../../checks_g07/src/lggr_collision.rs"] mod target;
pub use target::canon;
#[allow(dead_code)]
#[path="../../../../../../dag/derivations/09_information/lggr_collision_recovery/source/rust/descent.rs"] mod source;
const LEAN_DIR: &str = "lean4/DerivationSources/09_information/lggr_finite_decoder_recovery";
const PINS:&[(&str,&str)]=&[("lean4/DerivationSources/09_information/lggr_finite_decoder_recovery/DecoderRecovery.lean","04342053b47efa5337495ad2961cc97d9611d3e06bbcfec17cb8ee85eea2cbfb"),
("lean4/DerivationSources/09_information/lggr_finite_decoder_recovery/Oracle.lean","ca9d4ff9d672e6a414cf51d7cac47b3401353d320a1179f5e32320c5630868ee"),
("lean4/RetentionAndRefusal.lean","2734680344a49f7066e784cc9380f43518edb8ec4173f3d898d20d3ed69675bc"),
("lean-toolchain","302cd63c54178885b89e669f33b38f12f4dd7ae7e5cac537b3203e3768d8fb2b"),
("code/rust/src/checks/checks_g07/src/lggr_collision.rs","fd77b67ef59c67b54d3e57cde45ab9a446526da30cf1fc5d8a0165851245b703"),
("code/rust/src/presentation/observers/kernels.rs","47b8495522f84b18f01269b39dc70085fa35750100b3e3fa99cd3abfc8c982b3"),
("code/rust/src/presentation/observers/finite.rs","689bb88f6868518118c3c3d0550d3e7fb57efbf68ca0895a4cf6af759a0c6f24"),
("code/rust/src/wdp_standalone_calculi/witnessed_reasoning.rs","93fec7f3d2b1f4c0df66799c9fa791d0de094d97bc1fa27bdde09457ba7d3bf2"),
("dag/derivations/09_information/lggr_collision_recovery/source/rust/canon.rs","88f6f25c9d9c800bb1844a08569d4f38bde43b7e294c81d1be8dc505fca9f2ed"),
("dag/derivations/09_information/lggr_collision_recovery/source/rust/descent.rs","a1a8de2cc52fc430bf82724607b49473990d1686b12a9bf9f134613f51355f06")];
fn lean(root:&Path,scratch:&Path,args:&[&str])->Output{Command::new("lean").args(args).current_dir(root).env("LEAN_PATH",env::join_paths([scratch,&root.join(".lake/build/lib/lean")]).unwrap()).output().expect("execute Lean")}
fn output(r:Output)->String {format!("{}{}",String::from_utf8_lossy(&r.stdout),String::from_utf8_lossy(&r.stderr)).replace("\r\n","\n")}
fn successful(r:Output,where_:&str)->String{let success=r.status.success();let text=output(r);assert!(success,"{where_}: {text}");text}
#[test]
fn occupied_decoder_matches_lean_and_original_source(){
 if env::var("OMEGA_TEST_LEAN_MUTATIONS").as_deref()!=Ok("1"){eprintln!("skipped: set OMEGA_TEST_LEAN_MUTATIONS=1 for actual Lean and Rust recovery replay");return;}
 let root=repo_root();for(p,h)in PINS{let b=if p.contains("/source/"){fs::read(recorded_path(&root, p)).unwrap()}else{fs::read_to_string(recorded_path(&root, p)).unwrap().replace("\r\n","\n").into_bytes()};assert_eq!(sha256_hex(&b),*h,"input {p}");}
 let scratch=root.join(".lake/lggr_finite_decoder_recovery").join(format!("{}-{}",std::process::id(),SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos()));fs::create_dir_all(&scratch).unwrap();
 successful(Command::new("lake").args(["build","RetentionAndRefusal"]).current_dir(&root).output().unwrap(),"canonical build");
 let src=root.join(LEAN_DIR).join("DecoderRecovery.lean");let obj=scratch.join("DecoderRecovery.olean");let r=lean(&root,&scratch,&["-R",LEAN_DIR,"-o",obj.to_str().unwrap(),src.to_str().unwrap()]);let proof=successful(r,"recovery");fs::write(scratch.join("proof.txt"),&proof).unwrap();
 for n in ["recover_finite_decoder_or_collision","decoder_excludes_collision"]{assert!(proof.lines().any(|l|l==format!("'LggrFiniteDecoderRecovery.{n}' does not depend on any axioms")));}assert!(!proof.contains("sorryAx"));println!("{proof}");
 let observed=successful(lean(&root,&scratch,&[&format!("{LEAN_DIR}/Oracle.lean")]),"oracle");fs::write(scratch.join("oracle.txt"),&observed).unwrap();
 let mut expected=String::new();let(mut tables,mut decodable,mut collisions,mut lookups)=(0usize,0usize,0usize,0usize);
 for n in 0..=5u32{for code in 0..6usize.pow(n){for variant in 0..3{
 let base:Vec<_>=(0..n).collect();let indices=match variant{0=>base.clone(),1=>base.iter().rev().copied().collect(),_=>[base.clone(),base].concat()};
 let rows:Vec<_>=indices.iter().map(|&i|{let v=(code/6usize.pow(i))%6;target::Row{state_id:format!("x{}",n-i),report:json!(v/2),query:json!(v%2)}}).collect();
 let originals:Vec<_>=rows.iter().map(|r|source::Row{state_id:r.state_id.clone(),report:r.report.clone(),query:r.query.clone()}).collect();
 let bad=(0..rows.len()).any(|i|(0..rows.len()).any(|j|rows[i].report==rows[j].report&&rows[i].query!=rows[j].query));
 let mut ds=[-2i64;4];match(target::analyze(&rows),source::analyze(&originals)){
 (target::Descent::Decoder(d),source::Descent::Decoder(old))=>{
 assert!(!bad);assert_eq!(d,old);assert!(source::decoder_valid(&originals,&d));
 let occupied:std::collections::BTreeSet<_>=rows.iter().map(|r|canon::canonical(&r.report)).collect();assert_eq!(d.keys().cloned().collect::<std::collections::BTreeSet<_>>(),occupied);
 for a in 0..4{ds[a]=d.get(&a.to_string()).map_or(-1,|v|v.parse().unwrap());let expected_row=rows.iter().find(|r|r.report==json!(a));assert_eq!(ds[a],expected_row.map_or(-1,|r|r.query.as_i64().unwrap()));lookups+=1;}decodable+=1;},
 (target::Descent::Collision(a,b),source::Descent::Collision(c,d))=>{assert!(bad);assert_eq!((&a,&b),(&c,&d));let x=rows.iter().find(|r|r.state_id==a).unwrap();let y=rows.iter().find(|r|r.state_id==b).unwrap();assert_eq!(x.report,y.report);assert_ne!(x.query,y.query);collisions+=1;},_=>panic!("source/target alternative mismatch")}
 expected.push_str(&format!("{n} {code} {variant} {bad} {} {} {} {}\n",ds[0],ds[1],ds[2],ds[3]));tables+=1;
 }}}
 assert_eq!(observed,expected);assert_eq!(tables,27993);println!("PASS tables={tables} decodable={decodable} collisions={collisions} occupied_and_absent_lookups={lookups} SHA256 {}",sha256_hex(observed.as_bytes()));
 let original=fs::read_to_string(&src).unwrap();for(name,before,after)in[
 ("on_image_none","none (p x) = some (q x)) ∧","none (p x) = none) ∧"),
 ("support_reversed","none a ≠ none ↔","none a = none ↔"),
 ("collision_branch_false","      CollisionOn H p q := by","      False := by"),
 ("exclusivity_reversed",": ¬ CollisionOn H p q := by",": CollisionOn H p q := by")]{assert_eq!(original.matches(before).count(),1,"{name}");let p=scratch.join(format!("{name}.lean"));fs::write(&p,original.replacen(before,after,1)).unwrap();let r=lean(&root,&scratch,&[p.to_str().unwrap()]);let failed=!r.status.success();let diagnostic=output(r);fs::write(scratch.join(format!("{name}.txt")),&diagnostic).unwrap();assert!(failed&&diagnostic.contains("error:"),"{name}: {diagnostic}");let low=diagnostic.to_lowercase();assert!(!low.contains("unknown identifier")&&!low.contains("unknown module")&&!low.contains("unexpected token"),"{name}: {diagnostic}");println!("REJECTED {name}");}
}
