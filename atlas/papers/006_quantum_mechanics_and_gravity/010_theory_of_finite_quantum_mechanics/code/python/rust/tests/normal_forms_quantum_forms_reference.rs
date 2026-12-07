//! Reference replay for the fermion-sign and quantile-sketch forms
//! (BSS-NF, MIC-NF, epsilon-BQNF quantile sketch).
//!
//! The expected JSON was produced by the Python source (`python3 -I`, commit
//! 17a9adf) on the same inputs.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/tests/domain_forms_reference.rs,
//! keeping only the quantum-forms part: the `bssnf`, `micnf` and `quantile`
//! sections of the pinned Python output, the BSS-NF sign-pattern property and
//! the quantile-sketch refusals of `reconciliation_shape_errors`. The tower,
//! topology, reconciliation and ASRF sections test modules not copied here.
//! AuthorityEffect: None.

use std::collections::HashMap;

use num_bigint::BigInt;
use num_rational::BigRational;
use serde_json::{json, Value};
use theory_of_finite_qm::qm::normal_forms::domain::pyfmt::fraction_str;
use theory_of_finite_qm::qm::normal_forms::domain::quantum_forms::*;
use theory_of_finite_qm::qm::normal_forms::domain::scalar::Scalar;

fn q(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}
fn si(n: i64) -> Scalar {
    Scalar::from(n)
}
fn sv(xs: &[i64]) -> Vec<Scalar> {
    xs.iter().map(|&x| si(x)).collect()
}
fn err_json(e: theory_of_finite_qm::qm::normal_forms::domain::DomainError) -> Value {
    json!({"err": e.class_name(), "msg": e.message})
}
fn bssnf() -> Value {
    let bs = |r: Result<BssnfResult, theory_of_finite_qm::qm::normal_forms::domain::DomainError>| match r {
        Ok(r) => {
            let m = r.transformed_matrix.map(|m| m.iter().map(|row| row.iter().map(fraction_str).collect::<Vec<_>>()).collect::<Vec<_>>());
            json!({"t": r.terminal, "g": r.gaugeable, "gauge": r.gauge, "cycle": r.odd_cycle, "m": m})
        }
        Err(e) => err_json(e),
    };
    let im = |rows: &[&[i64]]| -> Vec<Vec<Scalar>> { rows.iter().map(|r| sv(r)).collect() };
    let mut tri_ok = im(&[&[1, 1, -1], &[1, 2, -1], &[-1, -1, 0]]);
    tri_ok[2][2] = q(1, 2).into();
    json!({
        "stoq": bs(verify_bssnf(&im(&[&[0, -1], &[-1, 0]]))),
        "flip": bs(verify_bssnf(&im(&[&[0, 1], &[1, 0]]))),
        "tri_frust": bs(verify_bssnf(&im(&[&[0, 1, 1], &[1, 0, 1], &[1, 1, 0]]))),
        "tri_ok": bs(verify_bssnf(&tri_ok)),
        "square_frust": bs(verify_bssnf(&im(&[&[0, 1, 0, 1], &[1, 0, 1, 0], &[0, 1, 0, -1], &[1, 0, -1, 0]]))),
        "disconnected": bs(verify_bssnf(&im(&[&[0, 1, 0, 0], &[1, 0, 0, 0], &[0, 0, 0, 1], &[0, 0, 1, 0]]))),
        "path5": bs(verify_bssnf(&im(&[&[0, 1, 0, 0, 0], &[1, 0, -2, 0, 0], &[0, -2, 0, 3, 0], &[0, 0, 3, 0, 1], &[0, 0, 0, 1, 0]]))),
        "frust5": bs(verify_bssnf(&im(&[&[0, 1, 0, 0, 1], &[1, 0, 1, 0, 0], &[0, 1, 0, 1, 0], &[0, 0, 1, 0, 1], &[1, 0, 0, 1, 0]]))),
        "empty": bs(verify_bssnf(&[])),
        "ragged": bs(verify_bssnf(&[sv(&[1, 2]), sv(&[3])])),
        "float": bs(verify_bssnf(&[vec![si(1), Scalar::Float(0.5)], vec![Scalar::Float(0.5), si(1)]])),
        "asym": bs(verify_bssnf(&im(&[&[1, 2], &[3, 1]]))),
    })
}

fn micnf() -> Value {
    let sec = |name: &str, w: Scalar, s: i64| MicnfSector { path_id: name.to_string(), weight: w, sign: s };
    let sectors = vec![sec("a", q(1, 2).into(), 1), sec("b", q(1, 2).into(), -1), sec("c", si(3), 1), sec("d", si(2), 1), sec("e", si(2), -1)];
    let ids = |xs: &[&str]| -> Vec<String> { xs.iter().map(|s| s.to_string()).collect() };
    let inv = |xs: &[(&str, &str)]| -> HashMap<String, String> { xs.iter().map(|(a, b)| (a.to_string(), b.to_string())).collect() };
    let mc = |r: Result<MicnfResult, theory_of_finite_qm::qm::normal_forms::domain::DomainError>| match r {
        Ok(r) => {
            let pairs: Vec<[String; 2]> = r.pairs.iter().map(|(a, b)| [a.clone(), b.clone()]).collect();
            json!([r.terminal, pairs, r.survivors, fraction_str(&r.signed_sum), fraction_str(&r.survivor_sum)])
        }
        Err(e) => err_json(e),
    };
    json!({
        "ok": mc(verify_micnf(&sectors, &ids(&["a", "b", "d", "e"]), &inv(&[("a", "b"), ("b", "a"), ("d", "e"), ("e", "d")]))),
        "fixed": mc(verify_micnf(&sectors, &ids(&["a"]), &inv(&[("a", "a")]))),
        "signpres": mc(verify_micnf(&sectors, &ids(&["a", "c"]), &inv(&[("a", "c"), ("c", "a")]))),
        "weight": mc(verify_micnf(&sectors, &ids(&["a", "e"]), &inv(&[("a", "e"), ("e", "a")]))),
        "negsurv": mc(verify_micnf(&sectors, &ids(&["a", "b"]), &inv(&[("a", "b"), ("b", "a")]))),
        "missing": mc(verify_micnf(&sectors, &ids(&["zz"]), &inv(&[]))),
        "notinto": mc(verify_micnf(&sectors, &ids(&["a"]), &inv(&[("a", "b")]))),
        "nopartner": mc(verify_micnf(&sectors, &ids(&["a"]), &inv(&[]))),
        "notinv": mc(verify_micnf(&sectors, &ids(&["a", "b", "d"]), &inv(&[("a", "b"), ("b", "d"), ("d", "a")]))),
        "float": mc(verify_micnf(&[sec("a", Scalar::Float(0.5), 1)], &[], &inv(&[]))),
        "sign": mc(verify_micnf(&[sec("a", si(1), 2)], &[], &inv(&[]))),
        "empty": mc(verify_micnf(&[], &[], &inv(&[]))),
        "dup": mc(verify_micnf(&[sec("a", si(1), 1), sec("b", si(2), 1), sec("a", si(5), 1)], &[], &inv(&[]))),
    })
}

fn quantile() -> Value {
    let qr = |r: Result<QuantileRepairResult, theory_of_finite_qm::qm::normal_forms::domain::DomainError>| match r {
        Ok(r) => json!([r.terminal, r.estimated_quantile, r.true_quantile, r.error_delta, r.tolerance, r.within_tolerance, r.reason]),
        Err(e) => err_json(e),
    };
    let mut sk = QuantileSketchCochain::new(10.0);
    for x in [1.0, 5.0, 12.0, 18.0, 25.0, 33.0, 47.0, 47.0, 49.0, 51.0] {
        sk.add(x).unwrap();
    }
    for x in [51.0, 999.0, 25.0] {
        sk.remove(x).unwrap();
    }
    let vals = [1.0, 5.0, 12.0, 18.0, 33.0, 47.0, 47.0, 49.0];
    let mut s2 = QuantileSketchCochain::new(0.5);
    for x in [-1.25, -0.2, 0.1, 0.7, 3.3] {
        s2.add(x).unwrap();
    }
    let est: Vec<Option<f64>> = [0.0, 0.25, 0.5, 0.9, 1.0].iter().map(|&p| sk.estimate_quantile(p)).collect();
    let buckets = |s: &QuantileSketchCochain| json!(s.buckets.iter().map(|(k, v)| [*k, *v]).collect::<Vec<_>>());
    json!({
        "buckets": buckets(&sk), "count": sk.total_count,
        "est": est,
        "repair": qr(verify_quantile_sketch_repair(Some(&sk), &vals, 0.5, 15.0)),
        "tight": qr(verify_quantile_sketch_repair(Some(&sk), &vals, 0.5, 0.001)),
        "q9": qr(verify_quantile_sketch_repair(Some(&sk), &vals, 0.9, 2.5)),
        "none": qr(verify_quantile_sketch_repair(None, &vals, 0.5, 15.0)),
        "emptyvals": qr(verify_quantile_sketch_repair(Some(&sk), &[], 0.5, 15.0)),
        "emptysketch": qr(verify_quantile_sketch_repair(Some(&QuantileSketchCochain::default()), &vals, 0.5, 15.0)),
        "one": qr(verify_quantile_sketch_repair(Some(&sk), &[7.5], 0.3, 15.0)),
        "badq": qr(verify_quantile_sketch_repair(Some(&sk), &vals, 1.5, 15.0)),
        "neg": [buckets(&s2), s2.estimate_quantile(0.5), s2.estimate_quantile(1.0), s2.estimate_quantile(0.0)],
        "empty_est": QuantileSketchCochain::default().estimate_quantile(0.5),
    })
}

fn build() -> Value {
    json!({
        "bssnf": bssnf(),
        "micnf": micnf(),
        "quantile": quantile(),
    })
}

#[test]
fn forms_outputs_match_python() {
    let want: Value = serde_json::from_str(PINNED).unwrap();
    let got = build();
    let (w, g) = (want.as_object().unwrap(), got.as_object().unwrap());
    assert_eq!(w.keys().collect::<Vec<_>>(), g.keys().collect::<Vec<_>>());
    for (k, wv) in w {
        match (wv.as_object(), g[k].as_object()) {
            (Some(wm), Some(gm)) => {
                assert_eq!(wm.keys().collect::<Vec<_>>(), gm.keys().collect::<Vec<_>>(), "{k}");
                for (k2, wv2) in wm {
                    assert_eq!(&gm[k2], wv2, "{k}.{k2}");
                }
            }
            _ => assert_eq!(&g[k], wv, "{k}"),
        }
    }
}

#[test]
fn bssnf_property_over_sign_patterns() {
    // Triangle sign patterns: frustrated iff an odd number of positive off-diagonal entries.
    for signs in 0..8u32 {
        let s = |bit: u32| if signs >> bit & 1 == 1 { 1 } else { -1 };
        let m = [[0, s(0), s(1)], [s(0), 0, s(2)], [s(1), s(2), 0]];
        let rows: Vec<Vec<Scalar>> = m.iter().map(|r| sv(r)).collect();
        let r = verify_bssnf(&rows).unwrap();
        assert_eq!(r.gaugeable, signs.count_ones() % 2 == 0, "{m:?}");
        if let Some(t) = r.transformed_matrix {
            for i in 0..3 {
                for j in 0..3 {
                    if i != j {
                        assert!(t[i][j] <= q(0, 1));
                    }
                }
            }
        } else {
            let c = r.odd_cycle.unwrap();
            assert_eq!(c.first(), c.last());
        }
    }
}

#[test]
fn quantile_sketch_refuses_non_finite_values() {
    let mut s = QuantileSketchCochain::new(1.0);
    assert!(s.add(f64::NAN).is_err());
    assert!(s.add(f64::INFINITY).is_err());
    assert!(s.remove(f64::NAN).is_err());
}

const PINNED: &str = r##"
{
 "bssnf": {
  "asym": {
   "err": "ValueError",
   "msg": "NonSymmetricRefusal: H[0][1] != H[1][0]"
  },
  "disconnected": {
   "cycle": null,
   "g": true,
   "gauge": [
    0,
    1,
    0,
    1
   ],
   "m": [
    [
     "0",
     "-1",
     "0",
     "0"
    ],
    [
     "-1",
     "0",
     "0",
     "0"
    ],
    [
     "0",
     "0",
     "0",
     "-1"
    ],
    [
     "0",
     "0",
     "-1",
     "0"
    ]
   ],
   "t": "StoquasticExactRepair"
  },
  "empty": {
   "err": "ValueError",
   "msg": "Matrix cannot be empty"
  },
  "flip": {
   "cycle": null,
   "g": true,
   "gauge": [
    0,
    1
   ],
   "m": [
    [
     "0",
     "-1"
    ],
    [
     "-1",
     "0"
    ]
   ],
   "t": "StoquasticExactRepair"
  },
  "float": {
   "err": "ValueError",
   "msg": "FloatContaminationRefusal at H[0][1]: floats forbidden"
  },
  "frust5": {
   "cycle": [
    2,
    1,
    0,
    4,
    3,
    2
   ],
   "g": false,
   "gauge": null,
   "m": null,
   "t": "OddCycleFrustratedObstruction"
  },
  "path5": {
   "cycle": null,
   "g": true,
   "gauge": [
    0,
    1,
    1,
    0,
    1
   ],
   "m": [
    [
     "0",
     "-1",
     "0",
     "0",
     "0"
    ],
    [
     "-1",
     "0",
     "-2",
     "0",
     "0"
    ],
    [
     "0",
     "-2",
     "0",
     "-3",
     "0"
    ],
    [
     "0",
     "0",
     "-3",
     "0",
     "-1"
    ],
    [
     "0",
     "0",
     "0",
     "-1",
     "0"
    ]
   ],
   "t": "StoquasticExactRepair"
  },
  "ragged": {
   "err": "ValueError",
   "msg": "Matrix must be square: row 1 has length 1 != 2"
  },
  "square_frust": {
   "cycle": [
    3,
    0,
    1,
    2,
    3
   ],
   "g": false,
   "gauge": null,
   "m": null,
   "t": "OddCycleFrustratedObstruction"
  },
  "stoq": {
   "cycle": null,
   "g": true,
   "gauge": [
    0,
    0
   ],
   "m": [
    [
     "0",
     "-1"
    ],
    [
     "-1",
     "0"
    ]
   ],
   "t": "RestrictedSignGaugeRepair"
  },
  "tri_frust": {
   "cycle": [
    1,
    0,
    2,
    1
   ],
   "g": false,
   "gauge": null,
   "m": null,
   "t": "OddCycleFrustratedObstruction"
  },
  "tri_ok": {
   "cycle": [
    1,
    0,
    2,
    1
   ],
   "g": false,
   "gauge": null,
   "m": null,
   "t": "OddCycleFrustratedObstruction"
  }
 },
 "micnf": {
  "dup": [
   "MeronExactCancellation",
   [],
   [
    "a",
    "b"
   ],
   "7",
   "7"
  ],
  "empty": [
   "MeronExactCancellation",
   [],
   [],
   "0",
   "0"
  ],
  "fixed": [
   "FixedPointViolationRefusal",
   [],
   [],
   "0",
   "0"
  ],
  "float": {
   "err": "ValueError",
   "msg": "FloatContaminationRefusal: weight for a must be rational"
  },
  "missing": {
   "err": "ValueError",
   "msg": "Cancellation path 'zz' not in declared sectors"
  },
  "negsurv": [
   "NegativeSurvivorRefusal",
   [],
   [],
   "0",
   "0"
  ],
  "nopartner": {
   "err": "ValueError",
   "msg": "Involution map must map cancellation set into itself: a -> None"
  },
  "notinto": {
   "err": "ValueError",
   "msg": "Involution map must map cancellation set into itself: a -> b"
  },
  "notinv": {
   "err": "ValueError",
   "msg": "Involution property violated: Xi(Xi(a)) = d != a"
  },
  "ok": [
   "MeronExactCancellation",
   [
    [
     "a",
     "b"
    ],
    [
     "d",
     "e"
    ]
   ],
   [
    "c"
   ],
   "3",
   "3"
  ],
  "sign": {
   "err": "ValueError",
   "msg": "Sign must be +1 or -1, got 2"
  },
  "signpres": [
   "SignPreservingPairRefusal",
   [],
   [],
   "0",
   "0"
  ],
  "weight": [
   "WeightMismatchRefusal",
   [],
   [],
   "0",
   "0"
  ]
 },
 "quantile": {
  "badq": {
   "err": "ValueError",
   "msg": "Quantile parameter q must be in [0, 1], got 1.5"
  },
  "buckets": [
   [
    0,
    2
   ],
   [
    1,
    2
   ],
   [
    3,
    1
   ],
   [
    4,
    3
   ]
  ],
  "count": 8,
  "empty_est": null,
  "emptysketch": [
   "Recompute",
   null,
   25.5,
   null,
   15.0,
   false,
   "EmptyQuantileSketch"
  ],
  "emptyvals": [
   "Recompute",
   null,
   null,
   null,
   15.0,
   false,
   "EmptyPartitionValues"
  ],
  "est": [
   0.0,
   10.0,
   20.0,
   47.333333333333336,
   50.0
  ],
  "neg": [
   [
    [
     -3,
     1
    ],
    [
     -1,
     1
    ],
    [
     0,
     1
    ],
    [
     1,
     1
    ],
    [
     6,
     1
    ]
   ],
   0.25,
   3.5,
   -1.5
  ],
  "none": [
   "Recompute",
   null,
   25.5,
   null,
   15.0,
   false,
   "MissingQuantileSketch"
  ],
  "one": [
   "Repair",
   12.0,
   7.5,
   4.5,
   15.0,
   true,
   "Quantile error 4.5000 within tolerance 15.0"
  ],
  "q9": [
   "Repair",
   47.333333333333336,
   47.599999999999994,
   0.2666666666666586,
   2.5,
   true,
   "Quantile error 0.2667 within tolerance 2.5"
  ],
  "repair": [
   "Repair",
   20.0,
   25.5,
   5.5,
   15.0,
   true,
   "Quantile error 5.5000 within tolerance 15.0"
  ],
  "tight": [
   "Recompute",
   20.0,
   25.5,
   5.5,
   0.001,
   false,
   "Quantile error 5.5000 exceeds tolerance 0.001"
  ]
 }
}
"##;
