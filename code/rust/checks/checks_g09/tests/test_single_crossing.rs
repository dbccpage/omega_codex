//! F3 conditional reversal: actual Lean, independent exact arithmetic and negative controls.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{Harness, Mutation, run_captured};
use codex_check_common::{repo_root, sha256_hex};
use std::time::Duration;
const DIR: &str = "dag/derivations/09_information/der_9127/evidence/";
const H: Harness=Harness {prebuild:Some("WitnessedDifference.SingleCrossing"),timeout:true,
    ..Harness::new("fm/lean/Math/WitnessedDifference/SingleCrossing.lean","SingleCrossingMutant.lean")};
const MUTATIONS: &[Mutation]=&[
 ("closed_witness","∃ c v, x < c ∧ c < y ∧","∃ c v, x ≤ c ∧ c < y ∧"),
 ("reversed_secant","∧ f y-f x = v*(y-x)","∧ f y-f x = v*(x-y)"),
 ("wrong_derivative","∀ x, lo < x → x < hi → HasDerivAt f x (d x)","∀ x, lo < x → x < hi → HasDerivAt f x 0"),
 ("nonstrict_left","(∀ x, lo < x → x < star → 0 < d x)","(∀ x, lo < x → x < star → 0 ≤ d x)"),
 ("nonstrict_right","(∀ x, star < x → x < hi → d x < 0)","(∀ x, star < x → x < hi → d x ≤ 0)"),
 ("wrong_increase","(hy : y ≤ star) : f x < f y :=","(hy : y ≤ star) : f y < f x :="),
 ("wrong_decrease","(hy : y ≤ hi) : f y < f x :=","(hy : y ≤ hi) : f x < f y :="),
 ("includes_star","(hne : x ≠ star) : f x < f star :=","(hne : True) : f x < f star :="),
 ("nonunique","(he : f x = f star) : x = star :=","(he : f x = f star) : x ≠ star :="),
 ("nonstationary","(hhi : star < 1) : d star = 0 :=","(hhi : star < 1) : d star = 1 :="),
 ("zero_radius","(hf : HasDerivAt f a v) (hr : 0 < r)","(hf : HasDerivAt f a v) (hr : 0 ≤ r)"),
 ("wrong_peak_slope","def peakSlope (x : Q) : Q := 1-x-x","def peakSlope (x : Q) : Q := 1+x+x"),
 ("source_sign","    0 < derivative alpha :=\n  h.1 alpha hlt","    derivative alpha < 0 :=\n  h.1 alpha hlt"),
 ("source_negative","    derivative alpha < 0 :=\n  h.2 alpha hgt","    0 < derivative alpha :=\n  h.2 alpha hgt"),
 ("endpoint_loses","endpointSpike mid < endpointSpike 1 := by decide","endpointSpike 1 < endpointSpike mid := by decide"),
 ("endpoint_mvt","theorem endpoint_spike_not_mean_value : ¬ MeanValueOn","theorem endpoint_spike_not_mean_value : MeanValueOn"),
];
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q(i128, i128);
#[allow(dead_code)]
impl Q {
    fn new(mut n: i128, mut d: i128) -> Self {
        assert_ne!(d, 0);
        if d < 0 {
            n = n.checked_neg().unwrap();
            d = d.checked_neg().unwrap();
        }
        let (mut a, mut b) = (n.checked_abs().unwrap(), d);
        while b != 0 {
            let r = a % b;
            a = b;
            b = r;
        }
        Self(n / a, d / a)
    }
    fn add(self, b: Self) -> Self {
        Self::new(
            self.0
                .checked_mul(b.1)
                .unwrap()
                .checked_add(b.0.checked_mul(self.1).unwrap())
                .unwrap(),
            self.1.checked_mul(b.1).unwrap(),
        )
    }
    fn neg(self) -> Self {
        Self(self.0.checked_neg().unwrap(), self.1)
    }
    fn sub(self, b: Self) -> Self {
        self.add(b.neg())
    }
    fn mul(self, b: Self) -> Self {
        Self::new(
            self.0.checked_mul(b.0).unwrap(),
            self.1.checked_mul(b.1).unwrap(),
        )
    }
    fn inv(self) -> Self {
        if self.0 == 0 {
            Self(0, 1)
        } else {
            Self::new(self.1, self.0)
        }
    }
    fn div(self, b: Self) -> Self {
        self.mul(b.inv())
    }
    fn pow(self, n: i32) -> Self {
        let mut p = Self(1, 1);
        for _ in 0..n.unsigned_abs() {
            p = p.mul(self)
        }
        if n < 0 {
            p.inv()
        } else {
            p
        }
    }
    fn le(self, b: Self) -> bool {
        self.0.checked_mul(b.1).unwrap() <= b.0.checked_mul(self.1).unwrap()
    }
    fn lt(self, b: Self) -> bool {
        self.0.checked_mul(b.1).unwrap() < b.0.checked_mul(self.1).unwrap()
    }
    fn text(self) -> String {
        format!("{}/{}", self.0, self.1)
    }
}


fn peak(x:Q)->Q {x.mul(Q(1,1).sub(x))}
fn slope(x:Q)->Q {Q(1,1).sub(x).sub(x)}
fn spike(x:Q)->Q {if x==Q(1,1) {Q(1,1)} else {peak(x)}}
fn bowl(x:Q)->Q {let y=x.sub(Q(1,2));y.mul(y)}
fn multiple(x:Q)->Q {x.sub(Q(1,4)).mul(x.sub(Q(1,2))).mul(x.sub(Q(3,4)))}
fn table()->String {
 let mut rows=Vec::new();
 for i in 0..33 {
  let x=Q::new(i,32);
  let mut row=vec!["P".into(),i.to_string()];
  row.extend([x,peak(x),slope(x),spike(x),bowl(x),Q(2,1).mul(x.sub(Q(1,2))),multiple(x)].into_iter().map(Q::text));
  rows.push(row.join(" "));
 }
 for i in 0..33 {for j in i+1..33 {
  let x=Q::new(i,32);let y=Q::new(j,32);let c=x.add(y).div(Q(2,1));
  assert!(x.lt(c)&&c.lt(y)); assert_eq!(peak(y).sub(peak(x)),slope(c).mul(y.sub(x)));
  if j<=16 {assert!(peak(x).lt(peak(y)));}
  if i>=16 {assert!(peak(y).lt(peak(x)));}
  let mut row=vec!["M".into(),i.to_string(),j.to_string()];
  row.extend([x,y,c,peak(y).sub(peak(x)),slope(c),slope(c).mul(y.sub(x)),spike(y).sub(spike(x))].into_iter().map(Q::text));
  rows.push(row.join(" "));
 }}
 for i in 0..5 {for j in 0..9 {
  let star=i-2;let a=j-4;let sign=if a<star {1} else if a>star {-1} else {0};
  rows.push(format!("I {i} {j} {}/1 1/1 {sign}/1",star-a));
 }}
 rows.join("\n")+"\n"
}
#[test] fn exact_reversal_and_scope_controls() {
 assert_eq!(table().lines().count(),606);
 let mid=Q(1,2);assert_eq!(peak(mid),Q(1,4));assert_eq!(slope(mid),Q(0,1));
 // Boundary maximum/no crossing: identity has derivative one on the full interval.
 assert!(Q(0,1).lt(Q(1,1)));assert!(!Q(1,1).lt(Q(0,1)));
 // Zero slope is insufficient: the constant score has no strict peak.
 assert!(!Q(0,1).lt(Q(0,1)));
 // A stationary minimum has the opposite crossing.
 assert!(bowl(mid).lt(bowl(Q(1,4))));
 assert!(Q(2,1).mul(Q(1,4).sub(mid)).lt(Q(0,1)));
 assert!(Q(0,1).lt(Q(2,1).mul(Q(3,4).sub(mid))));
 // Three crossings in a declared cubic slope are not the single-crossing premise.
 assert!(multiple(Q(1,8)).lt(Q(0,1)));assert!(Q(0,1).lt(multiple(Q(3,8))));
 assert!(multiple(Q(5,8)).lt(Q(0,1)));assert!(Q(0,1).lt(multiple(Q(7,8))));
 // Same interior derivative and strict crossing do not control a discontinuous endpoint.
 assert!(spike(mid).lt(spike(Q(1,1))));
 assert_ne!(spike(Q(1,1)).sub(spike(mid)),slope(Q(3,4)).mul(Q(1,1).sub(mid)));
}
#[test] fn proof_statements_reject_sixteen_false_variants() {
 H.assert_table_well_formed(MUTATIONS);
 let original=H.original();let control=H.compile(&original);assert!(control.ok(),"{}",control.out);
 for (name,old,new) in MUTATIONS {
  let r=H.compile(&original.replacen(old,new,1));
  assert!(!r.ok()&&r.out.contains("error:"),"{name}: {}",r.out);
 }
}
fn run_table(text:&str)->(bool,String) {
 let root=repo_root();let p=root.join(".lake/f3-check-table.tsv");
 std::fs::write(&p,text).unwrap();
 let mut cmd=std::process::Command::new("lake");
 cmd.args(["env","lean","--run","fm/lean/ProofChecks/DerivationSources/N09Information/Der9127/Evidence/CrossingOracle.lean"]).arg(&p).current_dir(&root);
 let r=run_captured(cmd,Some(Duration::from_secs(180)));(r.ok(),r.out)
}
#[test] fn actual_lean_comparison_and_corruptions() {
 let built=std::process::Command::new("lake").args(["build","WitnessedDifference.SingleCrossing"]).current_dir(repo_root()).output().unwrap();
 assert!(built.status.success(),"{}",String::from_utf8_lossy(&built.stdout));
 let good=table();let r=run_table(&good);assert!(r.0,"{}",r.1);
 assert_eq!(r.1.trim(),"F3 VERIFIED: 33 points; 528 mean-value pairs; 45 integer sign probes");
 let rows:Vec<_>=good.lines().map(str::to_owned).collect();let mut bad=Vec::new();
 // Each field of a mean-value row, and each distinctive point/control value.
 for (row,cols) in [(33,10),(0,9),(561,6)] {for col in 0..cols {
  let mut rs=rows.clone();let mut fs:Vec<_>=rs[row].split(' ').map(str::to_owned).collect();
  fs[col]="999/1".into();rs[row]=fs.join(" ");bad.push(rs.join("\n")+"\n");
 }}
 bad.push(rows[..605].join("\n")+"\n");bad.push(good.trim_end().into());
 let mut swap=rows.clone();swap.swap(0,1);bad.push(swap.join("\n")+"\n");
 let mut dup=rows.clone();dup[1]=dup[0].clone();bad.push(dup.join("\n")+"\n");
 bad.push(good.replacen("0/1","0/2",1));bad.push(good.replacen("0/1","0/0",1));
 bad.push(good.replacen("0/1","+0/1",1));bad.push(good.clone()+"\n");
 assert_eq!(bad.len(),33);
 for (i,b) in bad.iter().enumerate(){let r=run_table(b);assert!(!r.0&&r.1.contains("f3-crossing:"),"corruption {i}: {}",r.1);}
 let fixture=repo_root().join(format!("{DIR}comparison.tsv"));
 if std::env::var("OMEGA_F3_RECORD").as_deref()==Ok("1"){
  assert!(!fixture.exists(),"refuse to overwrite existing evidence");std::fs::write(&fixture,&good).unwrap();
 }
 assert_eq!(std::fs::read_to_string(fixture).unwrap(),good);
}
#[test] fn custody_and_exact_source_proof_reuse() {
 let root=repo_root();let manifest:serde_json::Value=serde_json::from_slice(&std::fs::read(root.join(format!("{DIR}source_custody.json"))).unwrap()).unwrap();
 for input in manifest["inputs"].as_array().unwrap(){
  let p=input["path"].as_str().unwrap();assert_eq!(sha256_hex(&std::fs::read(recorded_path(&root, p)).unwrap()),input["sha256"].as_str().unwrap(),"{p}");
 }
 assert_eq!(manifest["complete_f3_import"],false);assert_eq!(manifest["lggr_deletion_eligible"],false);
 let source=std::fs::read_to_string(root.join(manifest["published_leaf"].as_str().unwrap())).unwrap().replace("\r\n","\n");
 let part=source.split("def SingleCrossing").nth(1).unwrap().split("#print axioms").next().unwrap();
 assert!(H.original().contains(&format!("def SingleCrossing{part}")),"source integer proofs changed");
}
