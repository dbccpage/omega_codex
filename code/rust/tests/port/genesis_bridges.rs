#![cfg(feature = "port_gb")]
//! Port of the genesis-bridge parts of the code/python tests:
//! unit/test_genesis_bridges_unit.py, integration/test_m5_genesis_bridges_pipeline.py,
//! e2e/test_e2e_m5_genesis_to_wdp_boundary.py (steps 1-4; the LP step belongs to
//! standalone calculi), mutation/test_adversarial_m5_genesis_and_router_mutations.py,
//! mutation/test_adversarial_challenger_iter2_poset_simplex_stress.py (poset part),
//! mutation/test_adversarial_challenger_stress_m5.py (genesis firewall part),
//! mutation/test_tier5_adversarial_core_supplements.py (genesis part) and
//! mutation/test_tier5_adversarial_genesis_calculi_po.py (section 1).
//!
//! Python assertions that pass a float, a bool, a non-list or a non-dict are not
//! ported: those inputs do not type-check against the Rust signatures. The
//! assertions on `check_star_shaped_simple_connectivity` and on the replay
//! digest are not ported because those were dropped (see the module docs).

use num_bigint::BigInt;
use num_rational::BigRational;

use omega_codex_kernels::wdp_genesis_bridges::adapter_completeness::unique_factorization_iff;
use omega_codex_kernels::wdp_genesis_bridges::admission_count::every_step_mass_monotone;
use omega_codex_kernels::wdp_genesis_bridges::character_quotient::{
    annihilator_mod, double_annihilator_mod, subgroup_le_double_annihilator,
};
use omega_codex_kernels::wdp_genesis_bridges::context_floor::mask_plugs_to_tuple;
use omega_codex_kernels::wdp_genesis_bridges::foundational_bridges::inscription_distinct_marks_apart;
use omega_codex_kernels::wdp_genesis_bridges::guarded_chain::add_vec_sub_vec_cancel;
use omega_codex_kernels::wdp_genesis_bridges::legacy_adapters::repair_invariance_annihilation;
use omega_codex_kernels::wdp_genesis_bridges::local_observation::blind_observer_collision;
use omega_codex_kernels::wdp_genesis_bridges::observer_future_compression::rational_rank;
use omega_codex_kernels::wdp_genesis_bridges::original_observer::history_update_append;
use omega_codex_kernels::wdp_genesis_bridges::policy_adapter::infimum_reindex_iff;
use omega_codex_kernels::wdp_genesis_bridges::presentation_completion::relative_control_fiber_constant;
use omega_codex_kernels::wdp_genesis_bridges::presentation_duality::character_lipschitz_bound;
use omega_codex_kernels::wdp_genesis_bridges::primitive_floor::endpoints_apart;
use omega_codex_kernels::wdp_genesis_bridges::proposal_admission::factorization_iff_fiber_constancy;
use omega_codex_kernels::wdp_genesis_bridges::refinement_factorization::factorization_requires_kernel;
use omega_codex_kernels::wdp_genesis_bridges::schedule_topology::prefix_safe_schedule;
use omega_codex_kernels::wdp_genesis_bridges::self_reference::linked_report_available;
use omega_codex_kernels::wdp_genesis_bridges::source25_transport::verify_source25_transport;
use omega_codex_kernels::wdp_genesis_bridges::*;

fn q(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}
fn qi(n: i64) -> BigRational {
    q(n, 1)
}
fn qv(xs: &[i64]) -> Vec<BigRational> {
    xs.iter().map(|&x| qi(x)).collect()
}
fn bi(n: i64) -> BigInt {
    BigInt::from(n)
}
fn bv(xs: &[i64]) -> Vec<BigInt> {
    xs.iter().map(|&x| bi(x)).collect()
}
fn table(rows: &[&[i64]]) -> Vec<Vec<BigInt>> {
    rows.iter().map(|r| bv(r)).collect()
}
fn ins(v: &str) -> ReplayEvent {
    ReplayEvent::Inscribe(Some(v.to_string()))
}
fn code<T: std::fmt::Debug>(r: Outcome<T>) -> RefusalCode {
    r.expect_err("expected a refusal").code
}
fn bits(a: u8, b: u8) -> [bool; 2] {
    [a == 1, b == 1]
}
fn packet(u: [u8; 2], ri: [u8; 2], ra: [u8; 2], o: [u8; 2], eq: [[u8; 2]; 2]) -> RetentionPacket {
    RetentionPacket {
        u: bits(u[0], u[1]),
        r_idle: bits(ri[0], ri[1]),
        r_act: bits(ra[0], ra[1]),
        readout: bits(o[0], o[1]),
        equiv: [bits(eq[0][0], eq[0][1]), bits(eq[1][0], eq[1][1])],
    }
}
const ID: [[u8; 2]; 2] = [[1, 0], [0, 1]];
const ALL: [[u8; 2]; 2] = [[1, 1], [1, 1]];
fn diamond(a: BigRational, b: BigRational, c: BigRational, d: BigRational) -> SwapDiamondReceipt {
    SwapDiamondReceipt {
        p_uv1: a,
        p_v1w: b,
        p_uv2: c,
        p_v2w: d,
    }
}

// ---------------------------------------------------------------------------
// unit/test_genesis_bridges_unit.py
// ---------------------------------------------------------------------------

#[test]
fn unit_vacuum_inertia_and_replay() {
    let vac = VacuumState::default();
    assert_eq!(vac.mark, "<>");
    assert_eq!(vac.carrier_size, 0);
    let state = deterministic_replay(&[ins("A"), ins("B")]).unwrap();
    assert_eq!(state.final_mark, "<>:A:B");
    assert_eq!(state.event_count, 2);
}

#[test]
fn unit_proposal_guard_refusal() {
    let guard = ProposalAdmissionGuard::new(Some(&["RULE_INSCRIBE"]));
    let ok = Proposal {
        rule: Some("RULE_INSCRIBE".into()),
        event: ReplayEvent::Idle,
    };
    assert!(guard.evaluate_proposal(&ok).is_ok());
    let bad = Proposal {
        rule: Some("RULE_UNADMITTED".into()),
        event: ReplayEvent::Idle,
    };
    assert_eq!(code(guard.evaluate_proposal(&bad)), RefusalCode::NoRule);
}

#[test]
fn unit_scale_factor_difference() {
    let res = scale_factor_difference(&qv(&[1, 2, 3]), &[1, 2], &[0, 1]).unwrap();
    assert_eq!(res, qv(&[1, 1]));
}

#[test]
fn unit_arity_cost_uniqueness() {
    let rep = verify_arity_cost_uniqueness(|k| qi((k * k) as i64), 4).unwrap();
    assert!(rep.is_unique);
    assert_eq!(rep.selected_arity, 1);
    assert_eq!(rep.costs, qv(&[1, 4, 9, 16]));
}

#[test]
fn unit_retention_packet_census() {
    let c = classify_all_1024_packets();
    assert_eq!(c.total_packets, 1024);
    assert_eq!(c.distinction_retaining_count, 16);
    assert_eq!(c.symmetric_count, 4);
}

#[test]
fn unit_root_gauge_normalization() {
    let t = table(&[&[0, 2, 5], &[-2, 0, 3], &[-5, -3, 0]]);
    let n = root_gauge_normalize(&t).unwrap();
    assert!(n.iter().flatten().all(|v| *v == bi(0)));
}

#[test]
fn unit_causal_poset_swap_diamond() {
    let r = diamond(q(1, 2), q(1, 3), q(1, 3), q(1, 2));
    assert_eq!(verify_swap_diamond(&r), Ok(true));
}

#[test]
fn unit_horizon_compression_and_collision() {
    let rep = evaluate_future_horizon_compression(&bv(&[2, 2]), &bi(2)).unwrap();
    assert!(rep.is_reconstructed);
    let w = verify_horizon_collision_at_2h_plus_1(&bi(2)).unwrap();
    assert!(w.collided);
    assert_eq!(w.t_boundary, bi(5));
}

#[test]
fn unit_causal_poset_incomparability_reflexivity() {
    let s = CausalSwapSystem::new(&["e1", "e2"], &[("e1", "e2")]);
    assert!(!s.is_incomparable("e1", "e1"));
    assert!(!s.is_incomparable("e2", "e2"));
}

#[test]
fn unit_causal_poset_incomparability_transitivity() {
    let s = CausalSwapSystem::new(
        &["e1", "e2", "e3", "e4"],
        &[("e1", "e2"), ("e2", "e3"), ("e3", "e4")],
    );
    for (a, b) in [
        ("e1", "e2"),
        ("e2", "e3"),
        ("e1", "e3"),
        ("e1", "e4"),
        ("e2", "e4"),
        ("e3", "e1"),
        ("e4", "e1"),
    ] {
        assert!(!s.is_incomparable(a, b), "{a} {b}");
    }
}

#[test]
fn unit_causal_poset_diamond_and_disjoint_incomparability() {
    let d = CausalSwapSystem::new(
        &["u", "v1", "v2", "w"],
        &[("u", "v1"), ("v1", "w"), ("u", "v2"), ("v2", "w")],
    );
    assert!(!d.is_incomparable("u", "w"));
    assert!(d.is_incomparable("v1", "v2"));
    assert!(d.is_incomparable("v2", "v1"));
    let j = CausalSwapSystem::new(&["a", "b", "c", "d"], &[("a", "b"), ("c", "d")]);
    assert!(j.is_incomparable("a", "c"));
    assert!(j.is_incomparable("b", "d"));
    assert!(j.is_incomparable("a", "d"));
}

// ---------------------------------------------------------------------------
// integration/test_m5_genesis_bridges_pipeline.py
// ---------------------------------------------------------------------------

#[test]
fn integration_genesis_bridges_multi_stage_pipeline() {
    assert_eq!(VacuumState::default().mark, "<>");
    let guard = ProposalAdmissionGuard::new(Some(&["RULE_INSCRIBE", "RULE_EXTEND"]));
    let p1 = Proposal {
        rule: Some("RULE_INSCRIBE".into()),
        event: ins("v0"),
    };
    let p2 = Proposal {
        rule: Some("RULE_EXTEND".into()),
        event: ins("v1"),
    };
    assert!(guard.evaluate_proposal(&p1).is_ok());
    assert!(guard.evaluate_proposal(&p2).is_ok());
    let replay = deterministic_replay(&[p1.event, p2.event]).unwrap();
    assert_eq!(replay.final_mark, "<>:v0:v1");

    let diff = scale_factor_difference(&qv(&[0, 10, 25]), &[1, 2], &[0, 1]).unwrap();
    assert_eq!(diff, qv(&[10, 15]));

    let t = table(&[&[0, 10, 25], &[-10, 0, 15], &[-25, -15, 0]]);
    assert!(root_gauge_normalize(&t)
        .unwrap()
        .iter()
        .flatten()
        .all(|v| *v == bi(0)));

    let rep = evaluate_future_horizon_compression(&bv(&[3, 1]), &bi(2)).unwrap();
    assert!(rep.is_reconstructed);
    assert_eq!(rep.reconstructed_counts, bv(&[3, 1]));
}

// ---------------------------------------------------------------------------
// e2e/test_e2e_m5_genesis_to_wdp_boundary.py, steps 1-4
// ---------------------------------------------------------------------------

#[test]
fn e2e_genesis_to_wdp_boundary_steps_1_to_4() {
    assert!(deterministic_replay(&[ins("mark0"), ins("mark1"), ins("mark2")]).is_ok());
    let diff = scale_factor_difference(&qv(&[10, 20, 35]), &[1, 2], &[0, 1]).unwrap();
    assert_eq!(diff, qv(&[10, 15]));
    assert_eq!(classify_all_1024_packets().distinction_retaining_count, 16);
    assert!(
        evaluate_future_horizon_compression(&bv(&[1, 1]), &bi(1))
            .unwrap()
            .is_reconstructed
    );
    assert!(verify_horizon_collision_at_2h_plus_1(&bi(1)).unwrap().collided);
}

// ---------------------------------------------------------------------------
// mutation/test_adversarial_m5_genesis_and_router_mutations.py (genesis part)
// ---------------------------------------------------------------------------

#[test]
fn mutation_tampered_swap_diamond_curl() {
    let r = diamond(qi(1), qi(0), qi(1), qi(1));
    assert_eq!(code(verify_swap_diamond(&r)), RefusalCode::CertificateMismatch);
}

#[test]
fn mutation_horizon_compression_over_boundary_refused() {
    let r = evaluate_future_horizon_compression(&bv(&[3, 2]), &bi(2));
    assert_eq!(code(r), RefusalCode::ScopeViolation);
}

#[test]
fn mutation_tampered_poset_swap_cycle_creation() {
    let s = CausalSwapSystem::new(&["e1", "e2", "e3"], &[("e1", "e2"), ("e2", "e3")]);
    assert!(!s.is_incomparable("e1", "e3"));
    assert!(!s.is_incomparable("e3", "e1"));
}

// ---------------------------------------------------------------------------
// mutation/test_adversarial_challenger_iter2_poset_simplex_stress.py (poset part)
// ---------------------------------------------------------------------------

#[test]
fn iter2_poset_chains_transitivity() {
    for k in [3usize, 5, 10, 25, 50, 100] {
        let names: Vec<String> = (0..k).map(|i| format!("e{i}")).collect();
        let s = CausalSwapSystem {
            events: names.clone(),
            precedences: (0..k - 1)
                .map(|i| (names[i].clone(), names[i + 1].clone()))
                .collect(),
        };
        for i in 0..k {
            for j in i + 1..k {
                assert!(!s.is_incomparable(&names[i], &names[j]), "k={k} {i}<{j}");
                assert!(!s.is_incomparable(&names[j], &names[i]));
            }
        }
    }
}

#[test]
fn iter2_poset_reflexivity() {
    let events = ["alpha", "beta", "gamma", "delta"];
    let s = CausalSwapSystem::new(&events, &[("alpha", "beta"), ("beta", "gamma")]);
    for e in events {
        assert!(!s.is_incomparable(e, e));
    }
    let single = CausalSwapSystem::new(&["singleton"], &[]);
    assert!(!single.is_incomparable("singleton", "singleton"));
    assert!(!single.is_incomparable("unknown", "unknown"));
}

#[test]
fn iter2_poset_diamond_wings_and_disjoint_dags() {
    let d = CausalSwapSystem::new(
        &["u", "v1", "v2", "w"],
        &[("u", "v1"), ("v1", "w"), ("u", "v2"), ("v2", "w")],
    );
    assert!(d.is_incomparable("v1", "v2") && d.is_incomparable("v2", "v1"));
    for (a, b) in [("u", "w"), ("u", "v1"), ("u", "v2"), ("v1", "w"), ("v2", "w")] {
        assert!(!d.is_incomparable(a, b));
    }

    let wings: Vec<String> = (0..10).map(|i| format!("w_{i}")).collect();
    let mut precs = Vec::new();
    for w in &wings {
        precs.push(("source".to_string(), w.clone()));
        precs.push((w.clone(), "sink".to_string()));
    }
    let mut events = vec!["source".to_string()];
    events.extend(wings.iter().cloned());
    events.push("sink".to_string());
    let wide = CausalSwapSystem {
        events,
        precedences: precs,
    };
    for i in 0..10 {
        for j in i + 1..10 {
            assert!(wide.is_incomparable(&wings[i], &wings[j]));
            assert!(wide.is_incomparable(&wings[j], &wings[i]));
        }
        assert!(!wide.is_incomparable("source", &wings[i]));
        assert!(!wide.is_incomparable(&wings[i], "sink"));
    }
    assert!(!wide.is_incomparable("source", "sink"));

    let c1: Vec<String> = (0..5).map(|i| format!("c1_{i}")).collect();
    let c2: Vec<String> = (0..5).map(|i| format!("c2_{i}")).collect();
    let mut precs = Vec::new();
    for c in [&c1, &c2] {
        for i in 0..4 {
            precs.push((c[i].clone(), c[i + 1].clone()));
        }
    }
    let disjoint = CausalSwapSystem {
        events: c1.iter().chain(&c2).cloned().collect(),
        precedences: precs,
    };
    for x in &c1 {
        for y in &c2 {
            assert!(disjoint.is_incomparable(x, y) && disjoint.is_incomparable(y, x));
        }
    }

    let anti: Vec<String> = (0..15).map(|i| format!("a_{i}")).collect();
    let s = CausalSwapSystem {
        events: anti.clone(),
        precedences: vec![],
    };
    for i in 0..15 {
        for j in 0..15 {
            assert_eq!(s.is_incomparable(&anti[i], &anti[j]), i != j);
        }
    }
}

fn is_acyclic(n: usize, edges: &[(usize, usize)]) -> bool {
    let mut indeg = vec![0usize; n];
    let mut adj = vec![Vec::new(); n];
    for &(u, v) in edges {
        adj[u].push(v);
        indeg[v] += 1;
    }
    let mut queue: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut seen = 0;
    while let Some(c) = queue.pop() {
        seen += 1;
        for &nx in &adj[c] {
            indeg[nx] -= 1;
            if indeg[nx] == 0 {
                queue.push(nx);
            }
        }
    }
    seen == n
}

/// The Python used `random.Random(42)`; a fixed LCG replaces it, so the 50
/// DAGs differ from the Python ones but are reproducible.
#[test]
fn iter2_poset_acyclicity_invariant_under_swaps() {
    let mut state: u64 = 42;
    let mut next = || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        state >> 33
    };
    for _trial in 0..50 {
        let n = 5 + (next() % 8) as usize;
        let names: Vec<String> = (0..n).map(|i| format!("v{i}")).collect();
        let mut edges = Vec::new();
        for i in 0..n {
            for j in i + 1..n {
                if next() % 100 < 35 {
                    edges.push((i, j));
                }
            }
        }
        let s = CausalSwapSystem {
            events: names.clone(),
            precedences: edges
                .iter()
                .map(|&(u, v)| (names[u].clone(), names[v].clone()))
                .collect(),
        };
        for i in 0..n {
            for j in 0..n {
                if i == j {
                    continue;
                }
                let mut with = edges.clone();
                if s.is_incomparable(&names[i], &names[j]) {
                    with.push((i, j));
                    assert!(is_acyclic(n, &with));
                } else if s.can_reach(&names[i], &names[j]) {
                    with.push((j, i));
                    assert!(!is_acyclic(n, &with));
                }
            }
        }
    }
}

#[test]
fn iter2_poset_swap_diamond_price_curl() {
    let good = diamond(q(1, 2), q(1, 3), q(1, 3), q(1, 2));
    assert_eq!(verify_swap_diamond(&good), Ok(true));
    let bad = verify_swap_diamond(&diamond(qi(1), qi(0), qi(1), qi(1))).unwrap_err();
    assert_eq!(bad.code, RefusalCode::CertificateMismatch);
    assert!(bad.message.contains("Non-zero price curl"));
}

// ---------------------------------------------------------------------------
// mutation/test_adversarial_challenger_stress_m5.py, genesis firewall part
// (non-type assertions only)
// ---------------------------------------------------------------------------

#[test]
fn stress_m5_genesis_bridges_refusals() {
    assert!(scale_factor_difference(&qv(&[1, 2]), &[5], &[1]).is_err());
    assert!(verify_arity_cost_uniqueness(|k| qi(k as i64), 1).is_err());
    assert!(root_gauge_normalize(&table(&[&[1, 0], &[0]])).is_err());
    assert!(verify_marked_transport(&table(&[&[1, 0], &[0, 1]]), &[(0, 5, 0)]).is_err());
    assert!(evaluate_future_horizon_compression(&bv(&[-1, 2]), &bi(2)).is_err());
    assert!(evaluate_future_horizon_compression(&bv(&[1, 2]), &bi(-1)).is_err());
    assert_eq!(
        code(evaluate_future_horizon_compression(&bv(&[3, 2]), &bi(2))),
        RefusalCode::ScopeViolation
    );
    assert!(verify_horizon_collision_at_2h_plus_1(&bi(0)).is_err());
}

// ---------------------------------------------------------------------------
// mutation/test_tier5_adversarial_core_supplements.py (genesis part)
// ---------------------------------------------------------------------------

#[test]
fn tier5_core_retention_conditions_individual_failures() {
    let valid = packet([0, 1], [0, 1], [1, 0], [0, 1], ID);
    assert_eq!(evaluate_retention_conditions(&valid), (true, true, true, true));
    let with = |f: &dyn Fn(&mut RetentionPacket)| {
        let mut p = valid;
        f(&mut p);
        evaluate_retention_conditions(&p)
    };
    assert_eq!(with(&|p| p.u = bits(0, 0)), (false, true, true, true));
    assert_eq!(with(&|p| p.r_idle = bits(1, 0)), (true, false, true, true));
    assert_eq!(with(&|p| p.readout = bits(1, 1)), (true, true, false, true));
    assert_eq!(
        with(&|p| p.equiv = [bits(1, 1), bits(1, 1)]),
        (true, true, true, false)
    );
}

#[test]
fn tier5_core_policy_adapter_infimum_reindex_iff() {
    assert_eq!(code(infimum_reindex_iff(&[])), RefusalCode::InvalidInput);
    assert_eq!(
        infimum_reindex_iff(&[q(3, 2), q(1, 4), q(5, 4)]),
        Ok(q(1, 4))
    );
}

#[test]
fn tier5_core_adapter_completeness_image_count() {
    assert_eq!(unique_factorization_iff(&[0, 1, 2, 3], |x| x % 2), 2);
}

// ---------------------------------------------------------------------------
// mutation/test_tier5_adversarial_genesis_calculi_po.py, section 1
// ---------------------------------------------------------------------------

#[test]
fn tier5_vacuum_state_defaults() {
    let vac = VacuumState::default();
    assert_eq!(vac.mark, "<>");
    assert_eq!(vac.carrier_size, 0);
    assert!(vac.admitted_events.is_empty());
}

#[test]
fn tier5_proposal_guard_degenerate_and_whitespace_rules() {
    let guard = ProposalAdmissionGuard::new(Some(&["RULE_INSCRIBE", "RULE_EXTEND"]));
    for rule in [None, Some("RULE_INSCRIBE "), Some("rule_inscribe"), Some("")] {
        let p = Proposal {
            rule: rule.map(str::to_string),
            event: ReplayEvent::Idle,
        };
        assert_eq!(code(guard.evaluate_proposal(&p)), RefusalCode::NoRule);
    }
}

#[test]
fn tier5_replay_refusal_op_and_determinism() {
    let events = [ins("alpha"), ReplayEvent::Refuse, ins("gamma")];
    let err = deterministic_replay(&events).unwrap_err();
    assert_eq!(err.code, RefusalCode::NoRule);
    assert!(err
        .message
        .contains("Refusal encountered during replay at step 1"));

    let many: Vec<ReplayEvent> = (0..100).map(|i| ins(&format!("e_{i}"))).collect();
    let a = deterministic_replay(&many).unwrap();
    let b = deterministic_replay(&many).unwrap();
    assert_eq!(a, b);
    assert_eq!(a.event_count, 100);
}

#[test]
fn tier5_scale_factor_difference_out_of_bounds() {
    let f = qv(&[10, 20, 30]);
    assert_eq!(code(scale_factor_difference(&f, &[-1, 1], &[0, 1])), RefusalCode::InvalidInput);
    assert_eq!(code(scale_factor_difference(&f, &[0, 1], &[0, 3])), RefusalCode::InvalidInput);
    assert_eq!(code(scale_factor_difference(&f, &[0, 1, 2], &[0, 1])), RefusalCode::InvalidInput);
}

#[test]
fn tier5_arity_cost_monotonicity_violations() {
    assert_eq!(
        code(verify_arity_cost_uniqueness(|k| qi(10 - k as i64), 4)),
        RefusalCode::CertificateMismatch
    );
    assert_eq!(
        code(verify_arity_cost_uniqueness(|_| qi(5), 4)),
        RefusalCode::CertificateMismatch
    );
    let tie = [qi(1), qi(3), qi(3), qi(5)];
    assert_eq!(
        code(verify_arity_cost_uniqueness(|k| tie[k as usize - 1].clone(), 4)),
        RefusalCode::CertificateMismatch
    );
    assert_eq!(
        code(verify_arity_cost_uniqueness(|k| qi(k as i64), 1)),
        RefusalCode::InvalidInput
    );
}

#[test]
fn tier5_retention_conditions_decomposed_negatives() {
    let (c1, _, c3, c4) = evaluate_retention_conditions(&packet([1, 1], [0, 1], [1, 0], [0, 1], ID));
    assert!(!c1 && c3 && c4);
    assert_eq!(
        evaluate_retention_conditions(&packet([0, 1], [0, 0], [1, 0], [0, 1], ID)),
        (true, false, true, true)
    );
    assert_eq!(
        evaluate_retention_conditions(&packet([0, 1], [0, 1], [1, 0], [1, 1], ID)),
        (true, true, false, true)
    );
    assert_eq!(
        evaluate_retention_conditions(&packet([0, 1], [0, 1], [1, 0], [0, 1], ALL)),
        (true, true, true, false)
    );
}

#[test]
fn tier5_root_gauge_shape_refusals() {
    assert_eq!(code(root_gauge_normalize(&[])), RefusalCode::InvalidInput);
    assert_eq!(
        code(root_gauge_normalize(&table(&[&[1, 2, 3], &[4, 5, 6]]))),
        RefusalCode::InvalidInput
    );
}

#[test]
fn tier5_root_gauge_algebraic_invariants() {
    let t = table(&[
        &[0, 5, -2, 3],
        &[-5, 0, -7, -2],
        &[2, 7, 0, 5],
        &[-3, 2, -5, 0],
    ]);
    let n1 = root_gauge_normalize(&t).unwrap();
    assert_eq!(root_gauge_normalize(&n1).unwrap(), n1);
    assert!(n1[0].iter().all(|v| *v == bi(0)));
    let pot = [10, -4, 7, 1];
    let shifted: Vec<Vec<BigInt>> = (0..4)
        .map(|i| (0..4).map(|j| &t[i][j] + bi(pot[j] - pot[i])).collect())
        .collect();
    assert_eq!(root_gauge_normalize(&shifted).unwrap(), n1);
}

#[test]
fn tier5_marked_transport_curvature_and_bounds() {
    let t = table(&[&[0, 1, 2], &[-1, 0, 1], &[-2, -1, 0]]);
    assert_eq!(verify_marked_transport(&t, &[(0, 1, 2)]), Ok(true));
    let bad = table(&[&[0, 1, 2], &[-1, 0, 3], &[-2, -3, 0]]);
    let err = verify_marked_transport(&bad, &[(0, 1, 2)]).unwrap_err();
    assert_eq!(err.code, RefusalCode::CertificateMismatch);
    assert!(err
        .message
        .contains("Nonzero loop curvature at triangle (0, 1, 2): 2"));
    assert_eq!(code(verify_marked_transport(&t, &[(0, 1, 5)])), RefusalCode::InvalidInput);
}

#[test]
fn tier5_deep_branching_dag_incomparability() {
    let nodes: Vec<String> = (0..15).map(|i| format!("n_{i}")).collect();
    let mut precs = Vec::new();
    for i in 0..7 {
        precs.push((nodes[i].clone(), nodes[2 * i + 1].clone()));
        precs.push((nodes[i].clone(), nodes[2 * i + 2].clone()));
    }
    let s = CausalSwapSystem {
        events: nodes.clone(),
        precedences: precs,
    };
    for leaf in &nodes[7..15] {
        assert!(s.can_reach("n_0", leaf));
        assert!(!s.is_incomparable("n_0", leaf));
    }
    assert!(s.is_incomparable("n_7", "n_14") && s.is_incomparable("n_14", "n_7"));
    assert!(s.is_incomparable("n_1", "n_2") && s.is_incomparable("n_3", "n_4"));
}

#[test]
fn tier5_swap_diamond_tampered_curl() {
    let r = diamond(q(1, 2), q(1, 3), q(1, 2), q(1, 4));
    assert_eq!(code(verify_swap_diamond(&r)), RefusalCode::CertificateMismatch);
}

#[test]
fn tier5_sharp_dimensions() {
    let b = vec![qv(&[1, 0, 0]), qv(&[0, 1, 0])];
    let k = vec![qv(&[1, 0, 0]), qv(&[0, 1, 0]), qv(&[0, 0, 1])];
    assert_eq!(compute_sharp_completion_dimensions(&b, &k), Ok((2, 1, 3)));
}

#[test]
fn tier5_future_horizon_all_t_leq_2h() {
    let h = 2;
    for total in 0..=2 * h {
        for c0 in 0..=total {
            let counts = bv(&[c0, total - c0]);
            let rep = evaluate_future_horizon_compression(&counts, &bi(h)).unwrap();
            assert_eq!(rep.total, bi(total));
            assert!(rep.is_reconstructed);
            assert_eq!(rep.reconstructed_counts, counts);
        }
    }
}

#[test]
fn tier5_future_horizon_refusal_boundaries() {
    assert_eq!(
        code(evaluate_future_horizon_compression(&bv(&[-1, 2]), &bi(2))),
        RefusalCode::InvalidInput
    );
    assert_eq!(
        code(evaluate_future_horizon_compression(&bv(&[1, 2]), &bi(-1))),
        RefusalCode::InvalidInput
    );
    let err = evaluate_future_horizon_compression(&bv(&[3, 2]), &bi(2)).unwrap_err();
    assert_eq!(err.code, RefusalCode::ScopeViolation);
    assert!(err.message.contains("exceeds horizon retention boundary"));
}

// ---------------------------------------------------------------------------
// Added with the port: corrected or previously untested behaviour
// ---------------------------------------------------------------------------

/// The Python returned (1, 0, 1) here by counting rows.
#[test]
fn added_sharp_dimensions_use_ranks_not_row_counts() {
    assert_eq!(
        compute_sharp_completion_dimensions(&[qv(&[1, 0])], &[qv(&[0, 1])]),
        Ok((0, 1, 1))
    );
    let k = vec![qv(&[1, 2]), qv(&[2, 4])];
    assert_eq!(rational_rank(&k), 1);
    assert_eq!(compute_sharp_completion_dimensions(&[qv(&[3, 6])], &k), Ok((1, 0, 1)));
    assert_eq!(
        code(compute_sharp_completion_dimensions(&[qv(&[1, 0])], &[qv(&[1])])),
        RefusalCode::InvalidInput
    );
}

#[test]
fn added_horizon_recovery_three_coordinates_exhaustive() {
    for h in 0..=3i64 {
        for a in 0..=2 * h {
            for b in 0..=2 * h - a {
                for c in 0..=2 * h - a - b {
                    let counts = bv(&[a, b, c]);
                    let rep = evaluate_future_horizon_compression(&counts, &bi(h)).unwrap();
                    assert!(rep.is_reconstructed, "{counts:?} h={h}");
                }
            }
        }
    }
}

#[test]
fn added_guard_defaults_and_empty_list() {
    let p = Proposal {
        rule: Some("RULE_REPAIR".into()),
        event: ReplayEvent::Idle,
    };
    assert!(ProposalAdmissionGuard::new(None).evaluate_proposal(&p).is_ok());
    assert!(ProposalAdmissionGuard::new(Some(&[])).evaluate_proposal(&p).is_err());
}

#[test]
fn added_replay_default_value_and_idle() {
    let s = deterministic_replay(&[ReplayEvent::Idle, ReplayEvent::Inscribe(None), ins("x")]).unwrap();
    assert_eq!(s.final_mark, "<>:1:x");
    assert_eq!(s.event_count, 3);
}

#[test]
fn added_census_counts_by_condition() {
    let c = classify_all_1024_packets();
    // 2 writes x 1 idle step x 4 active steps x 2 readouts x 1 relation.
    assert_eq!(c.distinction_retaining_count, 2 * 4 * 2);
}

#[test]
fn added_double_annihilator_in_z12() {
    assert_eq!(annihilator_mod(12, &[4]).unwrap(), [0, 3, 6, 9].into_iter().collect());
    assert_eq!(double_annihilator_mod(12, &[4]).unwrap(), [0, 4, 8].into_iter().collect());
    // A non-subgroup set lies in the subgroup it generates.
    assert_eq!(double_annihilator_mod(12, &[6, 4]).unwrap(), [0, 2, 4, 6, 8, 10].into_iter().collect());
    for n in 1..=24u64 {
        for x in 0..n {
            assert_eq!(subgroup_le_double_annihilator(n, &[x]), Ok(true));
        }
    }
    assert_eq!(code(subgroup_le_double_annihilator(0, &[])), RefusalCode::InvalidInput);
    assert_eq!(code(subgroup_le_double_annihilator(5, &[5])), RefusalCode::InvalidInput);
}

#[test]
fn added_small_bridges() {
    assert_eq!(every_step_mass_monotone(&bv(&[0, 1, 1, 3])), Ok(true));
    assert_eq!(code(every_step_mass_monotone(&bv(&[2, 1]))), RefusalCode::CertificateMismatch);

    assert_eq!(mask_plugs_to_tuple(&[true, false, true], &["a", "b", "c"]), Ok(vec!["a", "c"]));
    assert_eq!(code(mask_plugs_to_tuple(&[true], &["a", "b"])), RefusalCode::InvalidInput);

    assert_eq!(inscription_distinct_marks_apart("a", "b"), Ok(true));
    assert!(inscription_distinct_marks_apart("a", "a").is_err());
    assert_eq!(endpoints_apart(&1, &2), Ok(true));
    assert!(endpoints_apart(&1, &1).is_err());

    assert_eq!(add_vec_sub_vec_cancel(&[q(1, 3), qi(2)], &[q(5, 7), qi(-9)]), Ok(vec![q(1, 3), qi(2)]));
    assert!(add_vec_sub_vec_cancel(&[qi(1)], &[]).is_err());

    assert!(repair_invariance_annihilation(&bv(&[3, -1, -2])));
    assert!(!repair_invariance_annihilation(&bv(&[1])));

    assert_eq!(blind_observer_collision(|x: &i32| x % 2, (&1, &3)), Ok(true));
    assert_eq!(code(blind_observer_collision(|x: &i32| x % 2, (&1, &1))), RefusalCode::InvalidInput);
    assert_eq!(code(blind_observer_collision(|x: &i32| x % 2, (&1, &2))), RefusalCode::NotRetained);

    assert_eq!(history_update_append(&["a"], &["b", "c"]), vec!["a", "b", "c"]);

    assert_eq!(relative_control_fiber_constant(|x: &i32| x / 10, &[1, 5, 9]), Ok(true));
    assert!(relative_control_fiber_constant(|x: &i32| x / 10, &[1, 15]).is_err());

    assert_eq!(character_lipschitz_bound(&qi(3), &qi(1), &qi(2), &qi(1)), Ok(true));
    let err = character_lipschitz_bound(&qi(3), &qi(0), &q(1, 2), &qi(4)).unwrap_err();
    assert_eq!(err.message, "Lipschitz bound violated: 3 > 2");

    let dom = [0, 1, 2, 3, 4, 5];
    assert_eq!(factorization_iff_fiber_constancy(|x: &i32| x % 2, |x: &i32| x % 4, &dom), Ok(true));
    assert!(factorization_iff_fiber_constancy(|x: &i32| x % 4, |x: &i32| x % 2, &dom).is_err());
    assert_eq!(factorization_requires_kernel(|x: &i32| x % 4, |x: &i32| x % 2, &dom), Ok(true));
    assert!(factorization_requires_kernel(|x: &i32| x % 2, |x: &i32| x % 4, &dom).is_err());

    assert_eq!(prefix_safe_schedule(&["a", "b"], &["a", "b", "c"]), Ok(true));
    assert_eq!(code(prefix_safe_schedule(&["d"], &["a"])), RefusalCode::NotRetained);

    assert_eq!(linked_report_available(&[1]), Ok(true));
    assert_eq!(code(linked_report_available::<i32>(&[])), RefusalCode::NotRetained);

    assert_eq!(verify_source25_transport(&[q(1, 2), q(1, 3)]), q(5, 6));
    assert_eq!(verify_source25_transport(&[]), qi(0));
}
