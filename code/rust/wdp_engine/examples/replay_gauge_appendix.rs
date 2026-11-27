//! Exact interval replay of PDF Appendix A, pp.221-225.
//! Formula transcription is supplied; this does not derive a physical theory.
//! Reuses engine_kernel elementary/interval and the existing zeta enclosures.
//! Report bounds enclose real formula values, not mpmath execution rounding.
use engine_kernel::{elementary as e, interval::Interval};
use engine_quantum_physics::quantum_import_finite_maps::{zeta3_big_interval, zeta5_big_interval};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use serde_json::{json, Value};
use std::ops::{Add, Div, Mul, Neg, Sub};

const BITS: u32 = 96;
#[derive(Clone)]
struct I(Interval);
fn q(n: i64) -> Q { Q::from_integer(n.into()) }
fn floor_ratio(n: BigInt, d: &BigInt) -> BigInt {
    let v = &n / d;
    if n.is_negative() && &n % d != BigInt::zero() { v - 1 } else { v }
}
// Widen to a dyadic grid with at least 128 relative bits. This adapter
// bounds denominator growth; all function evaluations stay with their owners.
fn compact(x: Interval) -> I {
    let a = x.lo().abs().max(x.hi().abs());
    if a.is_zero() { return I(x); }
    let shift = 128 + a.denom().bits() as i64 - a.numer().bits() as i64;
    let scale = BigInt::one() << shift.unsigned_abs();
    let (lo, hi) = if shift >= 0 {
        (Q::new(floor_ratio(x.lo().numer() * &scale, x.lo().denom()), scale.clone()),
         Q::new(-floor_ratio(-x.hi().numer() * &scale, x.hi().denom()), scale))
    } else {
        (Q::from_integer(floor_ratio(x.lo().numer().clone(), &(x.lo().denom() * &scale)) * &scale),
         Q::from_integer(-floor_ratio(-x.hi().numer(), &(x.hi().denom() * &scale)) * scale))
    };
    let out = Interval::try_new(lo, hi).unwrap();
    assert!(x.subset_of(&out));
    I(out)
}
impl Add for I { type Output = I; fn add(self, r: I) -> I { compact(self.0.add(&r.0)) } }
impl Sub for I { type Output = I; fn sub(self, r: I) -> I { compact(self.0.sub(&r.0)) } }
impl Mul for I { type Output = I; fn mul(self, r: I) -> I { compact(self.0.mul(&r.0)) } }
impl Div for I { type Output = I; fn div(self, r: I) -> I { compact(self.0.try_divide(&r.0).expect("nonzero denominator")) } }
impl Neg for I { type Output = I; fn neg(self) -> I { compact(self.0.mul_scalar(&q(-1))) } }
fn n(v: i64) -> I { I(Interval::point(q(v))) }
fn d(s: &str) -> I { I(Interval::point(s.parse::<Q>().expect("rational literal"))) }
fn pow(x: I, k: u32) -> I { (0..k).fold(n(1), |a, _| a * x.clone()) }
fn sqrt(x: I) -> I {
    compact(Interval::try_new(e::sqrt_enclosure(x.0.lo(), BITS + 128).unwrap().lo().clone(),
                             e::sqrt_enclosure(x.0.hi(), BITS + 128).unwrap().hi().clone()).unwrap())
}
fn ln(x: I) -> I {
    compact(Interval::try_new(e::ln_enclosure(x.0.lo(), BITS).unwrap().lo().clone(),
                             e::ln_enclosure(x.0.hi(), BITS).unwrap().hi().clone()).unwrap())
}
fn exp(x: I) -> I {
    let r = x / n(16);
    let inner = compact(Interval::try_new(e::exp_enclosure(r.0.lo(), BITS).unwrap().lo().clone(),
                                         e::exp_enclosure(r.0.hi(), BITS).unwrap().hi().clone()).unwrap());
    pow(inner, 16)
}
fn sin(x: I) -> I { compact(e::sin_enclosure(&x.0, BITS).unwrap()) }
fn abs(x: I) -> I {
    if x.0.lo() >= &Q::zero() { x }
    else if x.0.hi() <= &Q::zero() { -x }
    else { I(Interval::new(Q::zero(), x.0.lo().abs().max(x.0.hi().abs()))) }
}
fn bounds(x: &I) -> Value { json!({"lo": x.0.lo().to_string(), "hi": x.0.hi().to_string()}) }
fn row(rows: &mut Vec<Value>, name: &str, value: I, reference: Option<(&str, &str)>) {
    let mut r = json!({"quantity":name, "enclosure":bounds(&value)});
    if let Some((v, s)) = reference {
        let delta = value.clone() - d(v);
        r["reference"] = json!(v);
        r["reference_sigma"] = json!(s);
        r["relative_deviation"] = bounds(&(delta.clone() / d(v)));
        if s != "0" {
            let pull = delta / d(s);
            r["pull"] = bounds(&pull);
            r["entire_interval_within_one_sigma"] = json!(pull.0.lo() >= &q(-1) && pull.0.hi() <= &q(1));
            r["entire_interval_outside_one_sigma"] = json!(pull.0.hi() < &q(-1) || pull.0.lo() > &q(1));
        }
    }
    rows.push(r);
}
fn main() {
    assert_eq!(std::env::args_os().len(), 1, "no runtime parameters");
    let pi = compact(e::pi_enclosure(BITS).unwrap());
    let z3b = zeta3_big_interval(60); // even cutoff required by the owner
    let z5b = zeta5_big_interval(128);
    let z3 = compact(Interval::try_new(z3b.lo, z3b.hi).unwrap());
    let z5 = compact(Interval::try_new(z5b.lo, z5b.hi).unwrap());
    let mut rows = Vec::new();
    for (name, v) in [("pi",pi.clone()),("zeta3",z3.clone()),("zeta5",z5.clone())] {
        row(&mut rows, name, v, None);
    }
    let alpha = n(9)/(n(8)*pow(pi.clone(),4)) * sqrt(sqrt(pow(pi.clone(),5)/n(1920)));
    let v = n(246220);
    row(&mut rows, "alpha_inverse", n(1)/alpha.clone(), Some(("137035999178/1000000000","21/1000000000")));
    let zp0 = -ln(n(2)*pi.clone())/n(2);
    let zp2 = -z3.clone()/(n(4)*pow(pi.clone(),2));
    let zp4 = n(3)*z5.clone()/(n(4)*pow(pi.clone(),4));
    for (name, x) in [("zeta_prime_0",zp0.clone()),("zeta_prime_minus2",zp2.clone()),("zeta_prime_minus4",zp4)] {
        row(&mut rows,name,x,None);
    }
    row(&mut rows,"zeta1_prime_0",zp2-zp0,Some(("888490076/1000000000","0")));
    let kappa = exp(z3.clone()/(n(24)*pow(pi.clone(),2)))/(n(4)*pow(pi.clone(),2));
    let lam3 = sqrt(n(2)*pi.clone())*v.clone()*pow(kappa.clone(),6);
    let a3 = n(6)*sqrt(n(2))*exp(z3.clone()/(n(24)*pow(pi.clone(),2)));
    let sigma3 = z3.clone()/(n(4)*pow(pi.clone(),2));
    let beta = z5.clone()/(n(8)*pow(pi.clone(),4));
    let tau3log = ln(n(3))/(n(3)-sigma3.clone()*sqrt(n(2)));
    let mut ml = Vec::new();
    for k in 1..=3 {
        let exponent = a3.clone()*n(k)-z3.clone()*n(k*k)+beta.clone()*n(k*(k+1))/n(2)
                     +n(k)*alpha.clone()/n(6)+if k==3 {sigma3.clone()*tau3log.clone()} else {n(0)};
        ml.push(lam3.clone()*n(k+1)*exp(exponent));
    }
    for (i,name,r,s) in [(0,"electron_mass_MeV","51099895069/100000000000","16/100000000000"),
                         (1,"muon_mass_MeV","1056583755/10000000","23/10000000"),
                         (2,"tau_mass_MeV","177693/100","9/100")] {
        row(&mut rows,name,ml[i].clone(),Some((r,s)));
    }
    row(&mut rows,"muon_electron_ratio",ml[1].clone()/ml[0].clone(),
        Some(("10565837550000/51099895069","0")));
    row(&mut rows,"tau_electron_ratio",ml[2].clone()/ml[0].clone(),
        Some(("177693000000000/51099895069","0")));
    row(&mut rows,"muon_anchored_electron_MeV",ml[1].clone()/ml[0].clone()*d("51099895069/100000000000"),
        Some(("1056583755/10000000","23/10000000")));
    row(&mut rows,"tau_anchored_electron_MeV",ml[2].clone()/ml[0].clone()*d("51099895069/100000000000"),
        Some(("177693/100","9/100")));
    let lamb = v.clone()/n(2)*sin(pi.clone()/n(8))*exp(-(n(2)+n(1)/(n(4)*pi.clone()))*alpha.clone());
    let ab = -alpha.clone()*sqrt(n(2))/pi.clone();
    let zb = sqrt(n(3))*alpha.clone()/(n(2)*pi.clone());
    let rf = n(8)+zb.clone();
    let tw = sqrt(n(3))/n(2)*exp(ab.clone()+zb.clone());
    let tz = sin(n(4)*pi.clone()/rf.clone())/(n(4)*sin(pi.clone()/rf));
    let th = n(2)/n(3)*exp(n(3)*ab+n(9)*zb);
    let mw = lamb.clone()*n(2)*exp(alpha.clone()/n(6))*tw;
    let mz = lamb.clone()*n(3)*exp(n(2)*alpha.clone()/n(6))*tz;
    let mh = lamb*n(4)*exp(n(3)*alpha.clone()/n(6))*th;
    for (name,x,r,s) in [("W_mass_MeV",mw.clone(),"803692/10","133/10"),
                        ("Z_mass_MeV",mz.clone(),"91188","2"),("H_mass_MeV",mh,"125200","110")] {
        row(&mut rows,name,x,Some((r,s)));
    }
    let spec5 = (n(3)*z5.clone()+n(5)*pow(pi.clone(),2)*z3.clone())/(n(8)*pow(pi.clone(),4));
    let kap5 = exp(spec5.clone()/n(6))/(n(8)*pow(pi.clone(),3));
    let lam5 = n(2)*pi.clone()/sqrt(n(3))*v.clone()*pow(kap5,3);
    let a5 = exp(spec5/n(6))*sqrt(n(3))*(n(2)+sigma3.clone());
    let c5 = z3.clone()/n(12);
    let s5 = z3.clone()/(n(16)*pow(pi.clone(),2));
    let mut mq = Vec::new();
    for k in 1..=3 {
        let lt = match k {1=>n(2)/(n(3)*sqrt(n(3))),
            2=>n(2)/pi.clone()+z3.clone()/(n(24)*pi.clone()),
            _=>n(2)/pi.clone()-z3.clone()/(n(24)*pi.clone())};
        let tq = [1,4,3][(k-1) as usize];
        let pref = if k==1 {n(2)/n(3)} else {n(1)};
        let base = a5.clone()*n(k)+c5.clone()*n(k*k)+beta.clone()*n(k*(k+1))/n(2)+s5.clone()*ln(n(tq));
        mq.push(lam5.clone()*n(k+1)*exp(base.clone()-lt.clone()*n(k))*pref.clone());
        mq.push(lam5.clone()*n(k+1)*exp(base+lt*n(k))*pref);
    }
    for (i,name,r,s) in [(0,"up_mass_MeV","216/100","7/100"),(1,"down_mass_MeV","467/100","9/100"),
        (2,"strange_mass_MeV","934/10","8/10"),(3,"charm_mass_MeV","1270","20"),
        (4,"bottom_mass_MeV","4180","30"),(5,"top_mass_MeV","172760","300")] {
        row(&mut rows,name,mq[i].clone(),Some((r,s)));
    }
    let kap9 = exp(d("-41364/100000")/n(16))/(n(32)*pow(pi.clone(),5));
    let lam9 = sqrt(n(2)*pi.clone())*v.clone()*pow(kap9,4);
    let c9 = -(z3.clone()/n(8))*(n(1)+z3.clone()/n(28));
    let s9 = z3.clone()/(n(8)*pow(pi.clone(),2));
    let mut mn = Vec::new();
    for k in 1..=3 {
        let ex = sqrt(n(5))*n(k)+c9.clone()*n(k*k)+beta.clone()*n(k*(k+1))/n(2)
               +s9.clone()*ln(n([1,4,3][(k-1) as usize]));
        let m = lam9.clone()*n(k+1)*exp(ex)*n(1000000);
        row(&mut rows,&format!("neutrino{k}_eV"),m.clone(),None);
        mn.push(m);
    }
    row(&mut rows,"dm21_eV2",pow(mn[1].clone(),2)-pow(mn[0].clone(),2),Some(("753/10000000","18/10000000")));
    row(&mut rows,"dm31_eV2",pow(mn[2].clone(),2)-pow(mn[0].clone(),2),Some(("2453/1000000","33/1000000")));
    let hbar = d("1054571817/10000000000000000000000000000000000000000000");
    let c = n(299792458);
    let mevkg = d("178266192/100000000000000000000000000000000000000");
    let meff2 = pow(v,2)/((n(2)*pi.clone()+alpha.clone())*pow(alpha.clone(),16));
    let g = hbar.clone()*c.clone()/(meff2*pow(mevkg,2));
    row(&mut rows,"G_SI",g.clone(),Some(("667430/10000000000000000","15/10000000000000000")));
    row(&mut rows,"Planck_length_m",sqrt(hbar*g/pow(c,3)),None);
    let scs = n(2)+z3.clone()/n(24);
    row(&mut rows,"Lambda_Planck",n(3)*exp(-scs/alpha.clone()),None);
    let dphi = alpha.clone()*exp(-alpha.clone()*z3*n(13)/(n(24)*pi.clone())
               -pow(alpha.clone(),2)*z5/(n(4)*pow(pi.clone(),2))
               -pow(alpha.clone(),3)*d("1748452/1000000")/n(56)
               -pow(alpha.clone(),4)*d("41364/100000")/n(16));
    for k in 0..3 {
        // For k=0 the mathematical ratio is exactly one; preserve that dependency.
        let l = if k==0 {n(0)} else {ln(ml[k].clone()/ml[0].clone())};
        let d4 = pow(alpha.clone()/(n(2)*pi.clone()),2)*(pi.clone()/n(12))
                  *(n(1)-alpha.clone()*sigma3.clone()*pi.clone()/n(6))*l.clone()*(l.clone()-n(2));
        let d5 = pow(alpha.clone()/(n(2)*pi.clone()),3)*(-(n(1)/n(2)-n(4)*sigma3.clone()))*l.clone();
        let d6 = -pow(alpha.clone()/(n(2)*pi.clone()),4)*(n(1)-sigma3.clone())*pow(l.clone(),2)*(l-n(2));
        let val = dphi.clone()/(n(2)*pi.clone())+d4+d5+d6;
        let refs = [("115965218059/100000000000000","13/100000000000000"),
                    ("1165920715/1000000000000","146/1000000000000"),
                    ("1177365/1000000000","0")];
        row(&mut rows,["a_e","a_mu","a_tau"][k],val,Some(refs[k]));
    }
    row(&mut rows,"V_us",sqrt(mq[1].clone()/mq[2].clone()),Some(("2245/10000","8/10000")));
    row(&mut rows,"V_cb",n(2)/n(3)*abs(sqrt(mq[2].clone()/mq[4].clone())-sqrt(mq[3].clone()/mq[5].clone())),
        Some(("421/10000","8/10000")));
    row(&mut rows,"sin2_thetaW_geometric",n(3)/(n(4)*pi),None);
    row(&mut rows,"sin2_thetaW_onshell",n(1)-pow(mw/mz,2),None);
    println!("{}",serde_json::to_string_pretty(&json!({
        "schema":"gauge_appendix_interval_replay.v1",
        "scope":"Real formula enclosures for Appendix A sections 1-10; no physical derivation or 40-digit claim.",
        "elementary_absolute_bits":BITS,"adapter_relative_grid_bits":128,
        "zeta3_even_terms":60,"zeta5_cutoff":128,
        "rows":rows
    })).unwrap());
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn signed_and_extreme_compaction_preserves_bounds() {
        for x in [q(0),Q::new(1.into(),3.into()),Q::new((-1).into(),3.into()),
                  Q::new(1.into(),BigInt::one()<<500),Q::from_integer(BigInt::one()<<500)] {
            let src=Interval::new(x.clone(),x+Q::new(1.into(),BigInt::one()<<520));
            assert!(src.subset_of(&compact(src.clone()).0));
        }
    }
    #[test]
    fn tiny_square_root_and_negative_exponential_round_trip() {
        let x=d("1/10000000000000000000000000000000000000000");
        let root=sqrt(pow(x.clone(),2));
        assert!(x.0.subset_of(&root.0));
        assert!(root.0.lo()> &Q::zero());
        let ex=exp(d("-281"));
        let back=ln(ex);
        assert!(d("-281").0.subset_of(&back.0));
        assert!(back.0.hi()-back.0.lo()<Q::new(1.into(),1000000000.into()));
    }
    #[test]
    fn owner_refusals_and_independent_forward_identity() {
        assert!(e::ln_enclosure(&q(0),BITS).is_err());
        assert!(e::sqrt_enclosure(&q(-1),BITS).is_err());
        assert!(n(1).0.try_divide(&Interval::new(q(-1),q(1))).is_none());
        let x=d("7/13");
        let back=ln(exp(x.clone()));
        assert!(x.0.subset_of(&back.0));
        let s=sin(compact(e::pi_enclosure(BITS).unwrap())/n(6));
        assert!(d("1/2").0.subset_of(&s.0));
        assert!(s.0.is_disjoint_from(&d("3/5").0));
    }
}

