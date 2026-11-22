//! Bounded F2 calculus: semantic counterexamples, Lean proof mutants and exact arithmetic agreement.
use codex_check_common::recorded_path;
use checks_g09::lean_mutation::{gate_on,Harness,Mutation};
use codex_check_common::{repo_root,sha256_hex};
const L: Harness=Harness {prebuild:Some("WitnessedDifference.ActivationScore"),timeout:true,..Harness::new("lean4/WitnessedDifference/LocalCalculus.lean","LocalCalculusMutant.lean")};
const A: Harness=Harness {prebuild:Some("WitnessedDifference.ActivationScore"),timeout:true,..Harness::new("lean4/WitnessedDifference/ActivationScore.lean","ActivationScoreMutant.lean")};
const LM: &[Mutation]=&[
("wrong_product_rule","a (v*g a+f a*w)","a (v*g a-f a*w)"),
("nonpunctured_limit","∀ h, h ≠ 0 → mag h < d", "∀ h, mag h < d"),
("vacuous_radius","∃ d, 0 < d ∧ ∀ h", "∃ d, 0 ≤ d ∧ ∀ h"),
("one_epsilon","∀ e, 0 < e → ∃ d", "∀ e, 1 < e → ∃ d"),
("one_sided_increments","∀ h, h ≠ 0 → mag h < d", "∀ h, 0 < h → mag h < d"),
];
const AM: &[Mutation]=&[
("wrong_f2_sign","c*(1-D a)-C a*d","c*(1-D a)+C a*d"),
("wrong_score","def score (C D : R → R) (x : R) : R := C x*(1-D x)","def score (C D : R → R) (x : R) : R := C x*(1+D x)"),
("boundary_stationary","HasDerivAt (fun x : Q => x) 1 1", "HasDerivAt (fun x : Q => x) 1 0"),
("stationary_sufficient","theorem bowl_not_maximum : ¬ UnitLocalMax bowl mid", "theorem bowl_not_maximum : UnitLocalMax bowl mid"),
("cusp_differentiable","theorem cusp_no_derivative : ¬ ∃ v : Q", "theorem cusp_no_derivative : ∃ v : Q"),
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

fn abs(x:Q)->Q {if x.0<0 {x.neg()} else {x}}
fn peak(x:Q)->Q {x.mul(Q(1,1).sub(x))}
fn cubic(x:Q)->Q {x.mul(x).add(Q(1,1)).mul(Q(1,1).sub(x))}
fn bowl(x:Q)->Q {let y=x.sub(Q(1,2)); y.mul(y)}
fn cusp(x:Q)->Q {abs(x.sub(Q(1,2))).neg()}
fn dq(f:fn(Q)->Q,a:Q,h:Q)->Q {assert_ne!(h,Q(0,1)); f(a.add(h)).sub(f(a)).div(h)}
fn table()->String {
 let mut rows=Vec::new();
 for (i,a) in [Q(-1,1),Q(0,1),Q(1,4),Q(1,2),Q(1,1),Q(2,1)].into_iter().enumerate(){
 for (j,h) in [Q(-1,2),Q(1,2),Q(-1,4),Q(1,4),Q(-1,8),Q(1,8),Q(-1,16),Q(1,16)].into_iter().enumerate(){
 let derivative=Q(1,1).sub(a).sub(a);
 let slope=a.add(a).mul(Q(1,1).sub(a)).sub(a.mul(a).add(Q(1,1)));
 let error=abs(dq(peak,a,h).sub(derivative));assert_eq!(error,abs(h));
 let mut row=vec!["F2".into(),i.to_string(),j.to_string()];
 row.extend([peak(a),cubic(a),dq(cubic,a,h),slope,dq(peak,a,h),derivative,dq(bowl,Q(1,2),h),dq(cusp,Q(1,2),h),error].into_iter().map(Q::text));
 rows.push(row.join(" "));
 }}
 rows.join("\n")+"\n"
}
#[test] fn anchors(){L.assert_table_well_formed(LM);A.assert_table_well_formed(AM);}
#[test] fn compiling_originals_and_false_variants(){
 if !gate_on("f2_calculus_mutants"){return}
 for (h,ms) in [(L,LM),(A,AM)]{
 let r=h.compile(&h.original());assert!(r.ok(),"{}",r.out);
 h.assert_mutations_fail(ms);
 }
}
#[test] fn exact_controls(){
 assert_eq!(dq(|x|x,Q(1,1),Q(-1,16)),Q(1,1));
 assert!(bowl(Q(9,16)).0>0); assert_eq!(bowl(Q(1,2)),Q(0,1));
 assert_eq!(dq(cusp,Q(1,2),Q(1,16)),Q(-1,1));
 assert_eq!(dq(cusp,Q(1,2),Q(-1,16)),Q(1,1));
 assert_ne!(Q(1,1).sub(Q(1,4)),Q(1,4)); // nonstationary F2 point
 assert_eq!(peak(Q(1,2)),Q(1,4));
 assert_eq!(table().lines().count(),48);
}
#[test] fn executable_lean_agreement_and_corruptions(){
 if !gate_on("f2_calculus_lean_oracle"){return}
 let root=repo_root();let good=table();
 let fresh=root.join(".lake/f2-comparison.tsv"); std::fs::write(&fresh,&good).unwrap();
 let run=|text:&str| {
 std::fs::write(&fresh,text).unwrap();
 let r=std::process::Command::new("lake").args(["env","lean","--run","lean4/DerivationSources/09_information/der_9126/evidence/CalculusOracle.lean"]).arg(&fresh).current_dir(&root).output().unwrap();
 (r.status.success(),format!("{}{}",String::from_utf8_lossy(&r.stdout),String::from_utf8_lossy(&r.stderr)))
 };
 let r=run(&good);assert!(r.0,"{}",r.1); assert_eq!(r.1.trim(),"F2 VERIFIED: 48 rows; positive and negative nonzero increments");
 let rows:Vec<_>=good.lines().map(str::to_owned).collect();let mut bads=Vec::new();
 for col in 0..12 {let mut rs=rows.clone();let mut fs:Vec<_>=rs[0].split(' ').map(str::to_owned).collect();fs[col]="999/1".into();rs[0]=fs.join(" ");bads.push(rs.join("\n")+"\n");}
 bads.push(rows[..47].join("\n")+"\n");bads.push(good.trim_end().to_owned());
 let mut swapped=rows.clone();swapped.swap(0,1);bads.push(swapped.join("\n")+"\n");
 let mut duplicate=rows.clone();duplicate[1]=duplicate[0].clone();bads.push(duplicate.join("\n")+"\n");
 for bad in bads {let r=run(&bad);assert!(!r.0 && r.1.contains("f2-calculus:"),"{}",r.1);}
 std::fs::write(&fresh,&good).unwrap();
 if std::env::var("OMEGA_F2_RECORD_FIXTURE").as_deref()==Ok("1"){std::fs::write(root.join("dag/derivations/09_information/der_9126/evidence/comparison.tsv"),&good).unwrap();}
 assert_eq!(good,std::fs::read_to_string(root.join("dag/derivations/09_information/der_9126/evidence/comparison.tsv")).unwrap().replace("\r\n","\n"));
}
#[test] fn source_custody_and_claim_ceiling(){
 let root=repo_root();let m:serde_json::Value=serde_json::from_slice(&std::fs::read(root.join("dag/derivations/09_information/der_9126/evidence/source_custody.json")).unwrap()).unwrap();
 for i in m["inputs"].as_array().unwrap(){let p=i["path"].as_str().unwrap();assert_eq!(sha256_hex(&std::fs::read(recorded_path(&root, p)).unwrap()),i["sha256"].as_str().unwrap(),"{p}");}
 assert_eq!(m["complete_f2_import"],false);assert_eq!(m["lggr_deletion_eligible"],false);
}
