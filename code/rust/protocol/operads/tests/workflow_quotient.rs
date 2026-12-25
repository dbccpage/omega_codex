//! Integration tests for operational workflow quotienting (Feature 22).
//!
//! AuthorityEffect: None

use omega_operads::{
    CandidateWorkflowSpec, OperationalWorkflowQuotient, TreeCompositionWitness, WorkflowStageSpec,
};

#[test]
fn test_adjacent_idempotent_reduction() {
    let s1 = WorkflowStageSpec::new("n", "normalize", "Code", "Code", "c1", true, 10).unwrap();
    let s2 = WorkflowStageSpec::new("n", "normalize", "Code", "Code", "c1", true, 10).unwrap();
    let s3 = WorkflowStageSpec::new("n", "normalize", "Code", "Code", "c1", true, 10).unwrap();
    let s4 = WorkflowStageSpec::new("c", "check", "Code", "Receipt", "c2", false, 20).unwrap();

    let reduced = OperationalWorkflowQuotient::validate_and_reduce_stages(&[s1.clone(), s2, s3, s4.clone()])
        .unwrap();

    assert_eq!(reduced.len(), 2);
    assert_eq!(reduced[0], s1);
    assert_eq!(reduced[1], s4);
}

#[test]
fn test_non_idempotent_duplicates_preserved() {
    let s1 = WorkflowStageSpec::new("m", "mutate", "Code", "Code", "c1", false, 15).unwrap();
    let s2 = WorkflowStageSpec::new("m", "mutate", "Code", "Code", "c1", false, 15).unwrap();

    let reduced = OperationalWorkflowQuotient::validate_and_reduce_stages(&[s1.clone(), s2.clone()]).unwrap();
    assert_eq!(reduced.len(), 2);
    assert_eq!(reduced[0], s1);
    assert_eq!(reduced[1], s2);
}

#[test]
fn test_noncommuting_order_strictly_preserved() {
    let a = WorkflowStageSpec::new("a", "op_a", "Code", "Code", "c1", false, 10).unwrap();
    let b = WorkflowStageSpec::new("b", "op_b", "Code", "Code", "c2", false, 10).unwrap();

    let (_, digest_ab) =
        OperationalWorkflowQuotient::compute_canonical_trace(&[a.clone(), b.clone()]).unwrap();
    let (_, digest_ba) =
        OperationalWorkflowQuotient::compute_canonical_trace(&[b.clone(), a.clone()]).unwrap();

    assert_ne!(digest_ab, digest_ba);

    // Alternating identical stages [A, B, A, B] do not collapse across each other
    let alternating = [a.clone(), b.clone(), a.clone(), b.clone()];
    let reduced_alt = OperationalWorkflowQuotient::validate_and_reduce_stages(&alternating).unwrap();
    assert_eq!(reduced_alt.len(), 4);
}

#[test]
fn test_port_mismatch_refusal() {
    let s1 = WorkflowStageSpec::new("a", "op_a", "Code", "Receipt", "c1", false, 10).unwrap();
    let s2 = WorkflowStageSpec::new("b", "op_b", "State", "Proof", "c2", false, 10).unwrap();

    let err = OperationalWorkflowQuotient::validate_and_reduce_stages(&[s1, s2]).unwrap_err();
    assert_eq!(err.code, "PORT_MISMATCH");
    assert!(err.message.contains("PORT_MISMATCH"));
}

#[test]
fn test_empty_stages_refusal() {
    let err = OperationalWorkflowQuotient::validate_and_reduce_stages(&[]).unwrap_err();
    assert_eq!(err.code, "EMPTY_WORKFLOW_STAGES");
}

#[test]
fn test_duplicate_workflow_id_refusal() {
    let s = WorkflowStageSpec::new("a", "op_a", "Code", "Code", "c1", false, 10).unwrap();
    let wf1 = CandidateWorkflowSpec {
        workflow_id: "wf_dup".into(),
        stages: vec![s.clone()],
        cost_tokens: 10,
        is_baseline: true,
    };
    let wf2 = CandidateWorkflowSpec {
        workflow_id: "wf_dup".into(),
        stages: vec![s],
        cost_tokens: 10,
        is_baseline: false,
    };

    let err = OperationalWorkflowQuotient::quotient(&[wf1, wf2]).unwrap_err();
    assert_eq!(err.code, "DUPLICATE_WORKFLOW_ID");
}

#[test]
fn test_quotient_class_grouping() {
    let norm1 = WorkflowStageSpec::new("n", "norm", "Code", "Code", "c1", true, 10).unwrap();
    let norm2 = WorkflowStageSpec::new("n", "norm", "Code", "Code", "c1", true, 10).unwrap();
    let check = WorkflowStageSpec::new("c", "check", "Code", "Receipt", "c2", false, 20).unwrap();

    // wf1 has redundant norm: [n, n, c] -> reduced to [n, c]
    let wf1 = CandidateWorkflowSpec {
        workflow_id: "wf1".into(),
        stages: vec![norm1.clone(), norm2, check.clone()],
        cost_tokens: 40,
        is_baseline: false,
    };
    // wf2 has already reduced [n, c] and is baseline
    let wf2 = CandidateWorkflowSpec {
        workflow_id: "wf2".into(),
        stages: vec![norm1.clone(), check.clone()],
        cost_tokens: 30,
        is_baseline: true,
    };
    // wf3 has different order [c is not Code->Receipt first]: single stage [n]
    let wf3 = CandidateWorkflowSpec {
        workflow_id: "wf3".into(),
        stages: vec![norm1],
        cost_tokens: 10,
        is_baseline: false,
    };

    let report = OperationalWorkflowQuotient::quotient(&[wf1, wf2, wf3]).unwrap();
    assert_eq!(report.raw_workflow_count, 3);
    assert_eq!(report.equivalence_class_count, 2);
    assert_eq!(report.collapsed_count, 1);
    assert_eq!(report.collapsed_duplicates[0].workflow_id, "wf1");

    // The representative for the [n, c] class should be wf2 (baseline preferred)
    let rep_nc = report
        .representatives
        .iter()
        .find(|r| r.collapsed_member_ids.contains(&"wf2".to_string()))
        .unwrap();
    assert_eq!(rep_nc.workflow.workflow_id, "wf2");
    assert_eq!(rep_nc.collapsed_member_ids.len(), 2);
}

#[test]
fn test_tree_composition_witness_verification() {
    let f = WorkflowStageSpec::new("f", "step_f", "Code", "Receipt", "c1", false, 10).unwrap();
    let g = WorkflowStageSpec::new("g", "step_g", "Receipt", "Audit", "c2", false, 10).unwrap();
    let h = WorkflowStageSpec::new("h", "step_h", "Audit", "State", "c3", false, 10).unwrap();

    let witness = TreeCompositionWitness::verify_sequential(&f, &g, &h).unwrap();
    assert!(witness.is_associative);
    assert_eq!(witness.left_path, "((h o_0 g) o_0 f)");
    assert_eq!(witness.right_path, "(h o_0 (g o_0 f))");
    assert_eq!(witness.left_composite, Some("(Code) -> State".into()));
    assert_eq!(witness.right_composite, Some("(Code) -> State".into()));
}

#[test]
fn test_tree_composition_witness_refusal() {
    let f = WorkflowStageSpec::new("f", "step_f", "Code", "Receipt", "c1", false, 10).unwrap();
    let g = WorkflowStageSpec::new("g", "step_g", "Paper", "Audit", "c2", false, 10).unwrap();
    let h = WorkflowStageSpec::new("h", "step_h", "Audit", "State", "c3", false, 10).unwrap();

    let err = TreeCompositionWitness::verify_sequential(&f, &g, &h).unwrap_err();
    assert_eq!(err.code, "ASSOCIATIVITY_REFUSED");
}

#[test]
fn test_bad_stage_field_refusals() {
    assert!(WorkflowStageSpec::new("", "kind", "in", "out", "inst", false, 0).is_err());
    assert!(WorkflowStageSpec::new("id", "", "in", "out", "inst", false, 0).is_err());
    assert!(WorkflowStageSpec::new("id", "kind", "", "out", "inst", false, 0).is_err());
    assert!(WorkflowStageSpec::new("id", "kind", "in", "", "inst", false, 0).is_err());
    assert!(WorkflowStageSpec::new("id", "kind", "in", "out", "", false, 0).is_err());
}

#[test]
fn test_adversarial_reordering_permutations_strictly_preserved() {
    let s1 = WorkflowStageSpec::new("n", "norm", "Code", "Code", "c1", true, 10).unwrap();
    let s2 = WorkflowStageSpec::new("c", "check", "Code", "Code", "c2", true, 15).unwrap();
    let s3 = WorkflowStageSpec::new("a", "audit", "Code", "Code", "c3", true, 20).unwrap();

    let perms = vec![
        vec![s1.clone(), s2.clone(), s3.clone()],
        vec![s1.clone(), s3.clone(), s2.clone()],
        vec![s2.clone(), s1.clone(), s3.clone()],
        vec![s2.clone(), s3.clone(), s1.clone()],
        vec![s3.clone(), s1.clone(), s2.clone()],
        vec![s3.clone(), s2.clone(), s1.clone()],
    ];

    let mut digests = std::collections::BTreeSet::new();
    let mut candidate_wfs = Vec::new();

    for (i, p) in perms.into_iter().enumerate() {
        let (reduced, digest) = OperationalWorkflowQuotient::compute_canonical_trace(&p).unwrap();
        assert_eq!(reduced.len(), 3);
        digests.insert(digest);

        candidate_wfs.push(CandidateWorkflowSpec {
            workflow_id: format!("wf_perm_{i}"),
            stages: p,
            cost_tokens: 45,
            is_baseline: i == 0,
        });
    }

    assert_eq!(digests.len(), 6);

    let report = OperationalWorkflowQuotient::quotient(&candidate_wfs).unwrap();
    assert_eq!(report.raw_workflow_count, 6);
    assert_eq!(report.equivalence_class_count, 6);
    assert_eq!(report.collapsed_count, 0);
}

#[test]
fn test_adversarial_non_adjacent_duplicate_collapse_prevention() {
    let a = WorkflowStageSpec::new("a", "op_a", "Code", "Code", "c1", true, 10).unwrap();
    let b = WorkflowStageSpec::new("b", "op_b", "Code", "Code", "c2", true, 15).unwrap();
    let c = WorkflowStageSpec::new("c", "op_c", "Code", "Code", "c3", true, 20).unwrap();

    let r1 = OperationalWorkflowQuotient::validate_and_reduce_stages(&[a.clone(), b.clone(), a.clone()]).unwrap();
    assert_eq!(r1.len(), 3);
    assert_eq!(r1[0], a);
    assert_eq!(r1[1], b);
    assert_eq!(r1[2], a);

    let r2 = OperationalWorkflowQuotient::validate_and_reduce_stages(&[a.clone(), b.clone(), b.clone(), a.clone()]).unwrap();
    assert_eq!(r2.len(), 3);
    assert_eq!(r2[0], a);
    assert_eq!(r2[1], b);
    assert_eq!(r2[2], a);

    let r3 = OperationalWorkflowQuotient::validate_and_reduce_stages(&[a.clone(), a.clone(), b.clone(), a.clone(), a.clone()]).unwrap();
    assert_eq!(r3.len(), 3);
    assert_eq!(r3[0], a);
    assert_eq!(r3[1], b);
    assert_eq!(r3[2], a);

    let r4 = OperationalWorkflowQuotient::validate_and_reduce_stages(&[a.clone(), b.clone(), c.clone(), b.clone(), a.clone()]).unwrap();
    assert_eq!(r4.len(), 5);

    let mut alt = Vec::with_capacity(100);
    for _ in 0..50 {
        alt.push(a.clone());
        alt.push(b.clone());
    }
    let r5 = OperationalWorkflowQuotient::validate_and_reduce_stages(&alt).unwrap();
    assert_eq!(r5.len(), 100);
}

#[test]
fn test_adversarial_non_idempotent_duplicate_preservation() {
    let non_idem = WorkflowStageSpec::new("apply", "exec", "Code", "Code", "c1", false, 10).unwrap();
    let idem = WorkflowStageSpec::new("norm", "clean", "Code", "Code", "c2", true, 10).unwrap();

    let r1 = OperationalWorkflowQuotient::validate_and_reduce_stages(&[non_idem.clone(), non_idem.clone()]).unwrap();
    assert_eq!(r1.len(), 2);

    let stages = vec![non_idem.clone(); 6];
    let r2 = OperationalWorkflowQuotient::validate_and_reduce_stages(&stages).unwrap();
    assert_eq!(r2.len(), 6);

    let mixed = vec![
        idem.clone(),
        idem.clone(),
        non_idem.clone(),
        non_idem.clone(),
        idem.clone(),
        idem.clone(),
    ];
    let r3 = OperationalWorkflowQuotient::validate_and_reduce_stages(&mixed).unwrap();
    assert_eq!(r3.len(), 4);
    assert_eq!(r3[0], idem);
    assert_eq!(r3[1], non_idem);
    assert_eq!(r3[2], non_idem);
    assert_eq!(r3[3], idem);
}

#[test]
fn test_adversarial_boundary_port_mismatches_fail_closed() {
    let s1 = WorkflowStageSpec::new("s1", "op", "Code", "Receipt", "c1", true, 10).unwrap();
    let s2 = WorkflowStageSpec::new("s2", "op", "State", "Proof", "c2", true, 10).unwrap();
    let err1 = OperationalWorkflowQuotient::validate_and_reduce_stages(&[s1.clone(), s2.clone()]).unwrap_err();
    assert_eq!(err1.code, "PORT_MISMATCH");

    let s_mid = WorkflowStageSpec::new("mid", "op", "Receipt", "Receipt", "c3", true, 10).unwrap();
    let err2 = OperationalWorkflowQuotient::validate_and_reduce_stages(&[s1, s_mid, s2]).unwrap_err();
    assert_eq!(err2.code, "PORT_MISMATCH");

    let c1 = WorkflowStageSpec::new("c1", "op", "A", "Code", "c1", true, 10).unwrap();
    let c2 = WorkflowStageSpec::new("c2", "op", "code", "B", "c2", true, 10).unwrap();
    let err3 = OperationalWorkflowQuotient::validate_and_reduce_stages(&[c1, c2]).unwrap_err();
    assert_eq!(err3.code, "PORT_MISMATCH");

    let err4 = OperationalWorkflowQuotient::quotient(&[]).unwrap_err();
    assert_eq!(err4.code, "EMPTY_WORKFLOW_POPULATION");
}

#[test]
fn test_adversarial_deep_pipeline_performance() {
    let stage = WorkflowStageSpec::new("step", "op", "State", "State", "c1", false, 1).unwrap();
    let deep_stages = vec![stage.clone(); 10_000];

    let reduced = OperationalWorkflowQuotient::validate_and_reduce_stages(&deep_stages).unwrap();
    assert_eq!(reduced.len(), 10_000);

    let mut deep_mismatch = deep_stages;
    deep_mismatch[9_999] = WorkflowStageSpec::new("bad", "op", "Wrong", "State", "c2", false, 1).unwrap();
    let err = OperationalWorkflowQuotient::validate_and_reduce_stages(&deep_mismatch).unwrap_err();
    assert_eq!(err.code, "PORT_MISMATCH");
}

#[test]
fn test_verify_chain_covers_all_windows_and_refuses_late_mismatch() {
    let s0 = WorkflowStageSpec::new("s0", "op0", "Code", "Receipt", "c0", false, 1).unwrap();
    let s1 = WorkflowStageSpec::new("s1", "op1", "Receipt", "Audit", "c1", false, 1).unwrap();
    let s2 = WorkflowStageSpec::new("s2", "op2", "Audit", "State", "c2", false, 1).unwrap();
    let s3 = WorkflowStageSpec::new("s3", "op3", "State", "Paper", "c3", false, 1).unwrap();
    let s4 = WorkflowStageSpec::new("s4", "op4", "Paper", "Proof", "c4", false, 1).unwrap();

    let wf4 = CandidateWorkflowSpec {
        workflow_id: "wf4".into(),
        stages: vec![s0.clone(), s1.clone(), s2.clone(), s3.clone()],
        cost_tokens: 4,
        is_baseline: true,
    };
    let rep4 = &OperationalWorkflowQuotient::quotient(&[wf4]).unwrap().representatives[0];
    assert_eq!(rep4.composition_witnesses.len(), 2);
    assert_eq!(
        rep4.composition_witness.as_ref(),
        Some(&rep4.composition_witnesses[0])
    );
    assert_eq!(
        rep4.composition_witnesses[1].left_composite,
        Some("(Receipt) -> Paper".into())
    );

    let wf5 = CandidateWorkflowSpec {
        workflow_id: "wf5".into(),
        stages: vec![s0.clone(), s1.clone(), s2.clone(), s3.clone(), s4],
        cost_tokens: 5,
        is_baseline: true,
    };
    let rep5 = &OperationalWorkflowQuotient::quotient(&[wf5]).unwrap().representatives[0];
    assert_eq!(rep5.composition_witnesses.len(), 3);

    let bad_s3 = WorkflowStageSpec::new("bad3", "op3", "Wrong", "Paper", "c3", false, 1).unwrap();
    let err = TreeCompositionWitness::verify_chain(&[s0, s1, s2, bad_s3]).unwrap_err();
    assert_eq!(err.code, "ASSOCIATIVITY_REFUSED");
}
