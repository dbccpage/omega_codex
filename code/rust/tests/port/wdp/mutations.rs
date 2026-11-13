//! Ports of the wdp parts of test_adversarial_chapter_mutations.py and the e2e tier
//! tests (tier2 boundaries, tier4 scenario). Float-injection cases are omitted: the
//! Rust signatures take exact types only.
use std::collections::{BTreeMap, BTreeSet};

use omega_codex_kernels::wdp::chapters::*;
use omega_codex_kernels::wdp::cochains::complete_graph_cycle_rank;
use omega_codex_kernels::wdp::core_types::{rat, rint, AuthorityEffect, RefusalCode, Value};
use omega_codex_kernels::wdp::discrete_gauge_and_topology::*;
use omega_codex_kernels::wdp::genesis_and_sn::{all_pairs_count, demand_step};
use omega_codex_kernels::wdp::obstruction::{compute_obstruction_signature, DiagnosticClass};
use omega_codex_kernels::wdp::quantum_foundations::{pythagorean_phase_unit, pythagorean_power_mod5};
use omega_codex_kernels::wdp::rejection_and_compression::detect_sharp_horizon_collision;
use omega_codex_kernels::wdp::witness::{make_witness, verify_witness, Registration};

use super::common::triangle;

#[test]
fn forged_role_coercion_is_refused() {
    let payload: BTreeMap<String, Value> = [("val".to_owned(), Value::from(1i64))].into_iter().collect();
    let tok = create_typed_witness(WitnessRole::Registration, "tag_0", payload).unwrap();
    let r = adapt_witness_role(&tok, WitnessRole::Evaluation, &["ADAPTER_OBSERVATION_TO_EVALUATION"]).unwrap_err();
    assert_eq!(r.code, RefusalCode::ScopeViolation);
}

#[test]
fn thickening_exact_thresholds_and_horizon_one() {
    let (c0, c1, e) = (rint(0), rint(2), rat(1, 2));
    assert_eq!(classify_thickened_affine(&c0, &c1, &e, &rat(1, 2)).unwrap(), ThickenedVerdict::Decide0);
    assert_eq!(classify_thickened_affine(&c0, &c1, &e, &rat(3, 2)).unwrap(), ThickenedVerdict::Decide1);
    assert_eq!(classify_thickened_affine(&c0, &c1, &e, &rint(1)).unwrap(), ThickenedVerdict::AbstainNoRule);
    let c = detect_sharp_horizon_collision(1).unwrap();
    assert_eq!(c.collision_horizon, 3);
    assert!(c.sharp_collision_confirmed);
}

#[test]
fn wave1_scenario() {
    let reg = Registration::new("carrier_0", "omega_0".into(), 0);
    let receipt = make_witness(&reg, &"omega_0".into(), "eval_0").unwrap();
    assert_eq!(receipt.authority_effect, AuthorityEffect::None);
    assert_eq!(receipt.receipt_digest.len(), 64);
    assert_eq!(verify_witness(&receipt).unwrap().receipt_digest, receipt.receipt_digest);

    let n = 4;
    assert_eq!(all_pairs_count(n).unwrap(), 6);
    assert_eq!(complete_graph_cycle_rank(n), 3);
    let s0: BTreeSet<String> = (0..n).flat_map(|i| (i + 1..n).map(move |j| format!("d_{i}_{j}"))).collect();
    let d1: BTreeSet<String> = ["d_0_1", "d_0_2"].iter().map(|s| (*s).to_owned()).collect();
    let step1 = demand_step(&s0, &d1, &BTreeSet::new());
    assert_eq!((step1.s_next, step1.d), (4, 2));
    assert_eq!(step1.remaining, s0.difference(&d1).cloned().collect());
    let step2 = demand_step(&step1.nxt, &step1.nxt, &BTreeSet::new());
    assert_eq!(step2.s_next, 0);

    let k3 = triangle();
    let delta = vec![rint(1), rint(1), rint(0)];
    let w = vec![rint(1); 3];
    let sig = compute_obstruction_signature(&k3, &delta, Some(&w[..])).unwrap();
    assert!(sig.phi1 > rint(0) && sig.gamma2 > rint(0));
    assert_eq!(sig.diagnostic_class, DiagnosticClass::ActiveClosureFailure);

    assert_eq!(pythagorean_phase_unit().unwrap().norm_sq(), rint(1));
    assert_eq!(pythagorean_power_mod5(4).unwrap(), (3, 4));

    let dt = edge_sign_gauge_transport(&k3, &delta, &[1, 1, 1]).unwrap();
    let sig_t = compute_obstruction_signature(&k3, &dt, Some(&w[..])).unwrap();
    assert_eq!((sig_t.phi1, sig_t.gamma2), (sig.phi1, sig.gamma2));
    assert_eq!(meron_plaquette_syndrome_recovery(&[1, 1, 0, 0]), vec![0]);
    assert_eq!(toric_star_syndrome_sum(&[1, 1, 0, 0]), 0);
    assert_eq!(classify_thickened_affine(&rint(0), &rint(1), &rat(1, 10), &rat(1, 20)).unwrap(), ThickenedVerdict::Decide0);
}

#[test]
fn chain_refusal_when_registration_unretained() {
    let mut reg = Registration::new("carrier_fail", "mark_x".into(), 0);
    reg.retained = false;
    assert_eq!(make_witness(&reg, &"mark_x".into(), "evaluator").unwrap_err().code, RefusalCode::NotRetained);
}

#[test]
fn chapter_mutations_fail_closed() {
    // Negative duration, negative calibration radius, negative error bound.
    assert!(duration_sum(&[rint(1), rat(-1, 2)]).is_err());
    let st = [CalibrationStage::new(rint(1), rint(0), rat(-1, 10), rint(0), rint(0))];
    assert!(compose_affine_calibrations(&st, &rint(0), &rint(0)).is_err());
    // Non-square history matrix and mis-shaped instrument branches.
    assert!(history_matrix_power_sum(&[vec![rint(1), rint(0)]], 0, 0, 1).is_err());
    assert_eq!(
        verify_classical_instrument(&[vec![rint(1)]], &[vec![rint(0), rint(0)], vec![rint(0), rint(0)]]).unwrap_err().code,
        RefusalCode::InvalidInput
    );
    // A tampered token digest is not what the digest function produces.
    let payload: BTreeMap<String, Value> = [("k".to_owned(), Value::from("v"))].into_iter().collect();
    let mut tok = create_typed_witness(WitnessRole::Observation, "t", payload).unwrap();
    tok.payload.insert("k".into(), Value::from("w"));
    assert_ne!(compute_payload_digest(tok.role, &tok.tag, &tok.payload).unwrap(), tok.digest);
}
