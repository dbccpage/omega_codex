use pfp_operads::colours::{Colour, Polarity, RefusalCode, ResidualEffect, Terms};
use pfp_operads::json::parse_json;
use pfp_operads::planar::{
    compose_at, eval_tree, eval_tree_with_residual, validate_tree, OperadOp, PlanarTree,
    MAX_OP_COST,
};
use pfp_operads::polarized::{somatic_decay, AntiOp, AntiOpVerdict, GraftSite, PolarizedOperad};
use pfp_operads::ratio::{Ratio, RatioError};
use pfp_operads::receipt::{sha256_hex, DeliberationReceipt};
use pfp_operads::resolver::OpResolver;
use pfp_operads::slices::{AgentSlice, SwarmWing};
use pfp_operads::treg::{
    AuthorityLevel, CheckedFalsePositive, ContractivityStatus, ResidualObservation,
    ResidualTracker, SuppressionEvent, TregSupervisor,
};

fn mk_op(id: &str, inputs: Vec<Colour>, output: Colour, wing: SwarmWing) -> OperadOp {
    OperadOp::new(
        id,
        inputs,
        output,
        Polarity::Plus,
        ResidualEffect::Unknown,
        wing,
        Terms::default(),
    )
    .unwrap()
}

fn hex64(ch: char) -> String {
    std::iter::repeat_n(ch, 64).collect()
}

#[test]
fn colour_and_structural_refusals() {
    // Closed C_10 rejects Spec, Claim, Witness, empty.
    assert_eq!(Colour::parse("Spec").unwrap_err().code, RefusalCode::InvalidColour);
    assert_eq!(Colour::parse("Claim").unwrap_err().code, RefusalCode::InvalidColour);
    assert_eq!(Colour::parse("Witness").unwrap_err().code, RefusalCode::InvalidColour);
    assert_eq!(Colour::ALL.len(), 10);

    // Empty op_id refused.
    let empty_err = OperadOp::new(
        "   ",
        vec![Colour::Code],
        Colour::Audit,
        Polarity::Plus,
        ResidualEffect::Neutral,
        SwarmWing::Techne,
        Terms::default(),
    )
    .unwrap_err();
    assert_eq!(empty_err.code, RefusalCode::EmptyOpId);

    // Invalid structural identity op (mismatched colours) refused.
    let bad_id = OperadOp {
        op_id: "id_broken".to_string(),
        inputs: vec![Colour::Code],
        output: Colour::Audit,
        polarity: Polarity::Plus,
        residual_effect: ResidualEffect::Neutral,
        capability_slice: SwarmWing::Techne,
        terms: Terms::default(),
        is_identity: true,
        cost: 0,
    };
    assert_eq!(bad_id.validate().unwrap_err().code, RefusalCode::InvalidIdentity);

    // Arity mismatch on tree node.
    let bin_op = mk_op(
        "bin",
        vec![Colour::Code, Colour::Proof],
        Colour::Audit,
        SwarmWing::Techne,
    );
    let arity_err =
        PlanarTree::node(bin_op.clone(), vec![PlanarTree::Leaf(Colour::Code)]).unwrap_err();
    assert_eq!(arity_err.code, RefusalCode::ArityMismatch);

    // Colour mismatch on tree node.
    let colour_err = PlanarTree::node(
        bin_op.clone(),
        vec![PlanarTree::Leaf(Colour::Code), PlanarTree::Leaf(Colour::Paper)],
    )
    .unwrap_err();
    assert_eq!(colour_err.code, RefusalCode::ColourMismatch);

    // Out-of-bounds graft index and mismatched subtree output on compose_at.
    let tree = PlanarTree::corolla(bin_op).unwrap();
    let sub_code =
        PlanarTree::corolla(mk_op("u", vec![Colour::State], Colour::Code, SwarmWing::Techne))
            .unwrap();
    assert_eq!(
        compose_at(&tree, 2, &sub_code).unwrap_err().code,
        RefusalCode::SlotOutOfRange
    );
    assert_eq!(
        compose_at(&tree, 1, &sub_code).unwrap_err().code,
        RefusalCode::ColourMismatch
    );
    validate_tree(&tree).unwrap();
}

#[test]
fn polarized_anti_op_gating_and_resolver_refusals() {
    let mut operad = PolarizedOperad::new();
    let plus_op = mk_op("lint_code", vec![Colour::Code], Colour::Audit, SwarmWing::Techne);
    operad.register_positive(plus_op.clone()).unwrap();

    // Registering a Minus op into O^+ is refused.
    let minus_op = OperadOp::new(
        "anti_lint",
        vec![Colour::Code],
        Colour::Audit,
        Polarity::Minus,
        ResidualEffect::Neutral,
        SwarmWing::Thanatos,
        Terms::default(),
    )
    .unwrap();
    assert_eq!(
        operad.register_positive(minus_op.clone()).unwrap_err().code,
        RefusalCode::PolarityBlocked
    );

    // Invalid guard slot (>= arity) fails closed instead of panicking.
    let bad_slot = AntiOp::new(
        "bad_slot_guard",
        Some("lint_code".to_string()),
        Some(3),
        GraftSite::Vertex,
        Ratio::ONE,
        Ratio::new(1, 2).unwrap(),
        false,
    )
    .unwrap();
    assert_eq!(
        operad.register_anti_op(bad_slot).unwrap_err().code,
        RefusalCode::GuardSlotInvalid
    );

    // Valid anti-op firing blocks tree fail-closed.
    let guard = AntiOp::new(
        "no_silent_fail",
        Some("lint_code".to_string()),
        Some(0),
        GraftSite::Vertex,
        Ratio::ONE,
        Ratio::new(1, 2).unwrap(),
        false,
    )
    .unwrap();
    operad.register_anti_op(guard).unwrap();

    let tree = PlanarTree::corolla(plus_op).unwrap();
    let fired = operad
        .gate_tree(&tree, &mut |_, _| AntiOpVerdict::Fired {
            reason: "bare except detected".to_string(),
        })
        .unwrap_err();
    assert_eq!(fired.code, RefusalCode::PolarityBlocked);

    // Unavailable detector NEVER counts as cleared.
    let unavail = operad
        .gate_tree(&tree, &mut |_, _| AntiOpVerdict::Unavailable {
            reason: "scanner offline".to_string(),
        })
        .unwrap_err();
    assert_eq!(unavail.code, RefusalCode::DetectorUnavailable);

    // Exact rational somatic decay: 1 * (1/2)^3 = 1/8; invalid ratio refused.
    assert_eq!(
        somatic_decay(Ratio::ONE, Ratio::new(1, 2).unwrap(), 3).unwrap(),
        Ratio::new(1, 8).unwrap()
    );
    assert_eq!(
        somatic_decay(Ratio::new(3, 2).unwrap(), Ratio::new(1, 2).unwrap(), 1)
            .unwrap_err()
            .code,
        RefusalCode::InvalidRational
    );

    // Resolver: PolarityBlocked when only Minus op reaches goal, NoAdmissiblePath otherwise.
    let resolver = OpResolver::new(vec![minus_op]).unwrap();
    assert_eq!(
        resolver
            .resolve(&[Colour::Code], Colour::Audit, 4)
            .unwrap_err()
            .code,
        RefusalCode::PolarityBlocked
    );
    assert_eq!(
        resolver
            .resolve(&[Colour::Code], Colour::Paper, 4)
            .unwrap_err()
            .code,
        RefusalCode::NoAdmissiblePath
    );
    assert_eq!(
        resolver
            .resolve(&[Colour::Code], Colour::Paper, 99)
            .unwrap_err()
            .code,
        RefusalCode::CompositionLimit
    );
}

#[test]
fn slice_escape_refusals() {
    let slice = AgentSlice::new(
        "limited-techne",
        SwarmWing::Techne,
        ["allowed_op".to_string()],
        [Colour::Code],
        [Colour::Audit],
    );

    let wrong_wing = PlanarTree::corolla(mk_op(
        "allowed_op",
        vec![Colour::Code],
        Colour::Audit,
        SwarmWing::Thanatos,
    ))
    .unwrap();
    assert_eq!(
        slice.check_tree(&wrong_wing).unwrap_err().code,
        RefusalCode::SliceViolation
    );

    let unlicensed = PlanarTree::corolla(mk_op(
        "secret_op",
        vec![Colour::Code],
        Colour::Audit,
        SwarmWing::Techne,
    ))
    .unwrap();
    assert_eq!(
        slice.check_tree(&unlicensed).unwrap_err().code,
        RefusalCode::SliceViolation
    );

    let bad_output = PlanarTree::corolla(mk_op(
        "allowed_op",
        vec![Colour::Code],
        Colour::Paper,
        SwarmWing::Techne,
    ))
    .unwrap();
    assert_eq!(
        slice.check_tree(&bad_output).unwrap_err().code,
        RefusalCode::SliceViolation
    );
}

#[test]
fn treg_exact_rational_boundaries_and_residual_contractivity() {
    let treg = TregSupervisor::default();

    // N=2 with 2/2 = 100% FP: below sample floor N >= 3 -> stays BLOCKING_GATE!
    let v_n2 = treg.evaluate_counts("det_a", 2, 2, true, false).unwrap();
    assert_eq!(v_n2.authority_level, AuthorityLevel::BlockingGate);
    assert!(!v_n2.downgraded);
    assert_eq!(v_n2.toxicity, Ratio::ONE);

    // N=3 with 1/3 = 33.3% FP: <= 2/5 -> stays BLOCKING_GATE!
    let v_n3_low = treg.evaluate_counts("det_a", 1, 3, true, false).unwrap();
    assert_eq!(v_n3_low.authority_level, AuthorityLevel::BlockingGate);
    assert!(!v_n3_low.downgraded);
    assert_eq!(v_n3_low.toxicity, Ratio::new(1, 3).unwrap());

    // N=5 with 2/5 = 40% EXACT boundary: strict '>' means NOT downgraded!
    let v_boundary = treg.evaluate_counts("det_a", 2, 5, true, false).unwrap();
    assert_eq!(v_boundary.authority_level, AuthorityLevel::BlockingGate);
    assert!(!v_boundary.downgraded);
    assert_eq!(v_boundary.toxicity, Ratio::new(2, 5).unwrap());

    // N=5 with 3/5 = 60% > 2/5 -> DOWNGRADED to DIAGNOSTIC_ONLY!
    let v_over = treg.evaluate_counts("det_a", 3, 5, true, false).unwrap();
    assert_eq!(v_over.authority_level, AuthorityLevel::DiagnosticOnly);
    assert!(v_over.downgraded);
    assert_eq!(v_over.toxicity, Ratio::new(3, 5).unwrap());
    assert!(v_over.receipt.is_some());

    // N=3 with 2/3 > 2/5 -> DOWNGRADED!
    let v_two_thirds = treg.evaluate_counts("det_a", 2, 3, true, false).unwrap();
    assert_eq!(v_two_thirds.authority_level, AuthorityLevel::DiagnosticOnly);
    assert!(v_two_thirds.downgraded);

    // Protected gate refuses regulation.
    assert_eq!(
        treg.evaluate_counts("core_gate", 3, 3, true, true)
            .unwrap_err()
            .code,
        RefusalCode::ProtectedGate
    );

    // Self-checking false-positive witness refused; invalid hex refused.
    assert_eq!(
        CheckedFalsePositive::new("det_a", hex64('a'), "det_a", hex64('b'))
            .unwrap_err()
            .code,
        RefusalCode::InvalidFalsePositive
    );
    assert_eq!(
        CheckedFalsePositive::new("det_a", "not_hex", "checker_1", hex64('b'))
            .unwrap_err()
            .code,
        RefusalCode::InvalidFalsePositive
    );

    // Deduplication & uncorroborated suppression filtering via record_event.
    let mut live_treg = TregSupervisor::default();
    let fp1 = CheckedFalsePositive::new("det_b", hex64('1'), "checker_x", hex64('e')).unwrap();
    for _ in 0..3 {
        live_treg
            .record_event(SuppressionEvent {
                target_operation: "det_b".to_string(),
                suppressed: true,
                danger_confirmed: false,
                false_positive: Some(fp1.clone()),
                learned_detector: true,
                protected: false,
            })
            .unwrap();
    }
    for _ in 0..5 {
        live_treg
            .record_event(SuppressionEvent {
                target_operation: "det_b".to_string(),
                suppressed: true,
                danger_confirmed: false,
                false_positive: None,
                learned_detector: true,
                protected: false,
            })
            .unwrap();
    }
    let live_verdict = live_treg.evaluate("det_b").unwrap();
    assert_eq!(live_verdict.total_suppressed, 1);
    assert_eq!(live_verdict.false_positives, 1);
    assert_eq!(live_verdict.authority_level, AuthorityLevel::BlockingGate);

    // ResidualTracker 3-run window and exact zero-denominator / JSON float guards.
    assert_eq!(Ratio::new(1, 0), Err(RatioError::ZeroDenominator));
    assert!(parse_json("{\"x\": 0.4}").is_err());

    let mut tracker = ResidualTracker::new();
    tracker
        .record(ResidualObservation::new("op1", Ratio::from_int(5), Ratio::from_int(4)).unwrap())
        .unwrap();
    tracker
        .record(ResidualObservation::new("op1", Ratio::from_int(4), Ratio::from_int(4)).unwrap())
        .unwrap();
    assert_eq!(
        tracker.classify("op1").unwrap(),
        ContractivityStatus::Provisional
    );
    tracker
        .record(ResidualObservation::new("op1", Ratio::from_int(4), Ratio::from_int(3)).unwrap())
        .unwrap();
    assert_eq!(
        tracker.classify("op1").unwrap(),
        ContractivityStatus::ContractiveObserved
    );
    tracker
        .record(ResidualObservation::new("op1", Ratio::from_int(3), Ratio::from_int(4)).unwrap())
        .unwrap();
    assert_eq!(
        tracker.classify("op1").unwrap(),
        ContractivityStatus::NonContractive
    );

    assert_eq!(
        ResidualTracker::verify_composed_contractive(&[
            Ratio::new(-1, 2).unwrap(),
            Ratio::new(3, 4).unwrap()
        ])
        .unwrap_err()
        .code,
        RefusalCode::NonContractive
    );
}

#[test]
fn invalid_authority_effect_and_tampered_receipt_refused() {
    for bad in ["Promote", "ADMIT", "", "none"] {
        let err = DeliberationReceipt::new(
            "rec-1",
            vec!["op1".to_string()],
            vec![Colour::Code],
            Colour::Audit,
            hex64('b'),
            hex64('c'),
            hex64('a'),
            "OK",
            None,
            Terms::default(),
            bad,
        )
        .unwrap_err();
        assert_eq!(err.code, RefusalCode::AuthorityViolation);
    }

    let mut receipt = DeliberationReceipt::new(
        "rec-ok",
        vec!["op1".to_string()],
        vec![Colour::Code],
        Colour::Audit,
        hex64('b'),
        hex64('c'),
        hex64('a'),
        "OK",
        None,
        Terms::holds_only(["t1"]),
        "None",
    )
    .unwrap();
    receipt.verify().unwrap();

    // Tampering breaks independent replay verification.
    receipt.outcome = "REFUSED".to_string();
    assert_eq!(
        receipt.verify().unwrap_err().code,
        RefusalCode::ReceiptTampered
    );

    // Consistently-hashed malformed receipts MUST still fail schema validation on verify().
    let malformed_cases = [
        ("r-1", vec!["op1".to_string()], "REFUSED", None),
        (
            "r-2",
            vec!["op1".to_string()],
            "OK",
            Some(RefusalCode::PolarityBlocked),
        ),
        ("r-3", vec!["op1".to_string()], "UNKNOWN", None),
        ("   ", vec!["op1".to_string()], "OK", None),
        ("r-4", vec!["  ".to_string()], "OK", None),
    ];
    for (rid, ops, outcome, refusal) in malformed_cases {
        let mut forged = receipt.clone();
        forged.receipt_id = rid.to_string();
        forged.op_ids = ops;
        forged.outcome = outcome.to_string();
        forged.refusal_code = refusal;
        forged.canonical_payload = forged.canonical_payload_json();
        forged.digest_sha256 = sha256_hex(forged.canonical_payload.as_bytes());
        assert_eq!(
            forged.verify().unwrap_err().code,
            RefusalCode::ReceiptTampered,
            "malformed consistently-hashed receipt '{rid}' must fail verify()"
        );
    }
}

#[test]
fn unknown_guard_target_duplicate_op_and_op_local_monotonicity() {
    let mut operad = PolarizedOperad::new();
    let f = mk_op("f", vec![Colour::Code], Colour::Audit, SwarmWing::Techne);
    let g = mk_op("g", vec![Colour::Audit], Colour::Paper, SwarmWing::Techne);
    operad.register_positive(f.clone()).unwrap();
    operad.register_positive(g.clone()).unwrap();

    // Finding 5: duplicate operation ID in PolarizedOperad & OpResolver must refuse.
    let f_dup = OperadOp::with_cost(
        "f",
        vec![Colour::Code],
        Colour::Audit,
        Polarity::Plus,
        ResidualEffect::Unknown,
        SwarmWing::Techne,
        Terms::default(),
        42,
    )
    .unwrap();
    assert_eq!(
        operad.register_positive(f_dup.clone()).unwrap_err().code,
        RefusalCode::DuplicateOperation
    );
    assert_eq!(
        operad
            .positive_ops()
            .into_iter()
            .find(|o| o.op_id == "f")
            .unwrap()
            .cost,
        1
    );
    assert_eq!(
        OpResolver::new(vec![f.clone(), f_dup]).unwrap_err().code,
        RefusalCode::DuplicateOperation
    );

    // Finding 2: nonexistent named guard target refused (no silent bypass).
    let typo_guard = AntiOp::new(
        "typo_guard",
        Some("ff".to_string()),
        Some(0),
        GraftSite::Vertex,
        Ratio::ONE,
        Ratio::new(1, 2).unwrap(),
        false,
    )
    .unwrap();
    assert_eq!(
        operad.register_anti_op(typo_guard).unwrap_err().code,
        RefusalCode::GuardSlotInvalid
    );

    // Explicit global guard (None, None) cannot carry a slot, and when valid IS invoked.
    assert_eq!(
        AntiOp::new(
            "bad_global",
            None,
            Some(0),
            GraftSite::Tree,
            Ratio::ONE,
            Ratio::new(1, 2).unwrap(),
            false,
        )
        .unwrap_err()
        .code,
        RefusalCode::GuardSlotInvalid
    );

    let mut global_operad = PolarizedOperad::new();
    global_operad.register_positive(f.clone()).unwrap();
    global_operad
        .register_anti_op(
            AntiOp::new(
                "global_tree_guard",
                None,
                None,
                GraftSite::Tree,
                Ratio::ONE,
                Ratio::new(1, 2).unwrap(),
                false,
            )
            .unwrap(),
        )
        .unwrap();
    let tf = PlanarTree::corolla(f.clone()).unwrap();
    assert_eq!(
        global_operad
            .gate_tree(&tf, &mut |_, _| AntiOpVerdict::Unavailable {
                reason: "global check unavailable".to_string()
            })
            .unwrap_err()
            .code,
        RefusalCode::DetectorUnavailable
    );

    // Duplicate anti-op ID or collision with constructive op ID refused.
    assert_eq!(
        operad
            .register_anti_op(
                AntiOp::new(
                    "f",
                    Some("g".to_string()),
                    Some(0),
                    GraftSite::Vertex,
                    Ratio::ONE,
                    Ratio::new(1, 2).unwrap(),
                    false,
                )
                .unwrap()
            )
            .unwrap_err()
            .code,
        RefusalCode::DuplicateOperation
    );

    // Finding 3: op-local gate_tree_ops preserves refusal monotonically under grafting.
    operad
        .register_anti_op(
            AntiOp::new(
                "guard_f",
                Some("f".to_string()),
                Some(0),
                GraftSite::Vertex,
                Ratio::ONE,
                Ratio::new(1, 2).unwrap(),
                false,
            )
            .unwrap(),
        )
        .unwrap();
    let tg = PlanarTree::corolla(g).unwrap();
    let t_gf = compose_at(&tg, 0, &tf).unwrap();
    let mut op_local_det = |_: &AntiOp, op: &OperadOp| {
        if op.op_id == "f" {
            AntiOpVerdict::Fired {
                reason: "op f refused".to_string(),
            }
        } else {
            AntiOpVerdict::Cleared
        }
    };
    assert_eq!(
        operad.gate_tree_ops(&tf, &mut op_local_det).unwrap_err().code,
        RefusalCode::PolarityBlocked
    );
    assert_eq!(
        operad
            .gate_tree_ops(&t_gf, &mut op_local_det)
            .unwrap_err()
            .code,
        RefusalCode::PolarityBlocked
    );

    // Contrast whole-tree gate_tree with a root-inspecting predicate.
    let mut root_only = |_: &AntiOp, t: &PlanarTree| match t {
        PlanarTree::Node { op, .. } if op.op_id == "f" => AntiOpVerdict::Fired {
            reason: "root is f".to_string(),
        },
        _ => AntiOpVerdict::Cleared,
    };
    assert_eq!(
        operad.gate_tree(&tf, &mut root_only).unwrap_err().code,
        RefusalCode::PolarityBlocked
    );
    assert!(operad.gate_tree(&t_gf, &mut root_only).is_ok());
}

#[test]
fn treg_inconsistent_learned_status_and_identity_and_cost_bounds() {
    // Finding 7: inconsistent learned_detector transition refused without downgrading.
    let mut sup = TregSupervisor::default();
    let fp_a = CheckedFalsePositive::new("det_seq", hex64('1'), "chk", hex64('2')).unwrap();
    let fp_b = CheckedFalsePositive::new("det_seq", hex64('3'), "chk", hex64('4')).unwrap();
    sup.record_event(SuppressionEvent {
        target_operation: "det_seq".to_string(),
        suppressed: true,
        danger_confirmed: false,
        false_positive: Some(fp_a),
        learned_detector: true,
        protected: false,
    })
    .unwrap();
    sup.record_event(SuppressionEvent {
        target_operation: "det_seq".to_string(),
        suppressed: true,
        danger_confirmed: false,
        false_positive: Some(fp_b),
        learned_detector: true,
        protected: false,
    })
    .unwrap();
    let inc_err = sup
        .record_event(SuppressionEvent {
            target_operation: "det_seq".to_string(),
            suppressed: true,
            danger_confirmed: true,
            false_positive: None,
            learned_detector: false,
            protected: false,
        })
        .unwrap_err();
    assert_eq!(inc_err.code, RefusalCode::InvalidFalsePositive);
    let post = sup.evaluate("det_seq").unwrap();
    assert_eq!(post.authority_level, AuthorityLevel::BlockingGate);
    assert_eq!(post.total_suppressed, 2);
    assert_eq!(post.false_positives, 2);
    assert!(!post.downgraded);

    // Finding 8: non-neutral residual on identity op refused in validate() and validate_tree().
    let bad_neutral_id = OperadOp {
        op_id: "id_dil".to_string(),
        inputs: vec![Colour::Code],
        output: Colour::Code,
        polarity: Polarity::Plus,
        residual_effect: ResidualEffect::Dilative,
        capability_slice: SwarmWing::Techne,
        terms: Terms::default(),
        is_identity: true,
        cost: 0,
    };
    assert_eq!(
        bad_neutral_id.validate().unwrap_err().code,
        RefusalCode::InvalidIdentity
    );
    let bad_tree = PlanarTree::Node {
        op: bad_neutral_id,
        children: vec![PlanarTree::Leaf(Colour::Code)],
    };
    assert_eq!(
        validate_tree(&bad_tree).unwrap_err().code,
        RefusalCode::InvalidIdentity
    );

    // Boundary Defect B: u64::MAX cost refused without negative i64 serialization or panic.
    assert_eq!(
        OperadOp::with_cost(
            "too_big",
            vec![Colour::Code],
            Colour::Audit,
            Polarity::Plus,
            ResidualEffect::Unknown,
            SwarmWing::Techne,
            Terms::default(),
            u64::MAX,
        )
        .unwrap_err()
        .code,
        RefusalCode::InvalidRational
    );
    let forged_max = OperadOp {
        op_id: "forged_max".to_string(),
        inputs: vec![Colour::Code],
        output: Colour::Audit,
        polarity: Polarity::Plus,
        residual_effect: ResidualEffect::Unknown,
        capability_slice: SwarmWing::Techne,
        terms: Terms::default(),
        is_identity: false,
        cost: u64::MAX,
    };
    assert_eq!(forged_max.validate().unwrap_err().code, RefusalCode::InvalidRational);
    assert_eq!(forged_max.to_json().unwrap_err().code, RefusalCode::InvalidRational);

    // Two valid MAX_OP_COST nodes composed MUST return Err(InvalidRational), never panic.
    let c_max_1 = OperadOp::with_cost(
        "cmax1",
        vec![Colour::Code],
        Colour::Audit,
        Polarity::Plus,
        ResidualEffect::Neutral,
        SwarmWing::Techne,
        Terms::default(),
        MAX_OP_COST,
    )
    .unwrap();
    let c_max_2 = OperadOp::with_cost(
        "cmax2",
        vec![Colour::Audit],
        Colour::Paper,
        Polarity::Plus,
        ResidualEffect::Neutral,
        SwarmWing::Techne,
        Terms::default(),
        1,
    )
    .unwrap();
    let t_overflow = compose_at(
        &PlanarTree::corolla(c_max_2).unwrap(),
        0,
        &PlanarTree::corolla(c_max_1).unwrap(),
    )
    .unwrap();
    assert_eq!(
        t_overflow.total_cost().unwrap_err().code,
        RefusalCode::InvalidRational
    );
}

#[test]
fn trailing_newline_stale_guard_and_aggregate_cost_refused() {
    // 1. Trailing newline rejected in CheckedFalsePositive.
    let nl_subj = format!("{}\n", hex64('a'));
    assert_eq!(
        CheckedFalsePositive::new("gate", nl_subj, "chk", hex64('b'))
            .unwrap_err()
            .code,
        RefusalCode::InvalidFalsePositive
    );
    let nl_ev = format!("{}\n", hex64('b'));
    assert_eq!(
        CheckedFalsePositive::new("gate", hex64('a'), "chk", nl_ev)
            .unwrap_err()
            .code,
        RefusalCode::InvalidFalsePositive
    );

    // 2. Stale tree with mismatched arity on guarded op ID refuses before running detector.
    let mut operad = PolarizedOperad::new();
    let reg_f = mk_op("f", vec![Colour::Code], Colour::Code, SwarmWing::Techne);
    operad.register_positive(reg_f.clone()).unwrap();
    operad
        .register_anti_op(
            AntiOp::new(
                "guard",
                Some("f".to_string()),
                Some(0),
                GraftSite::Vertex,
                Ratio::ONE,
                Ratio::new(1, 2).unwrap(),
                false,
            )
            .unwrap(),
        )
        .unwrap();
    let stale_nullary = PlanarTree::corolla(mk_op("f", vec![], Colour::Code, SwarmWing::Techne)).unwrap();
    let stale_wrong_col = PlanarTree::corolla(mk_op(
        "f",
        vec![Colour::State],
        Colour::Code,
        SwarmWing::Techne,
    ))
    .unwrap();
    let nested_wrong_col =
        compose_at(&PlanarTree::corolla(reg_f).unwrap(), 0, &stale_wrong_col).unwrap();

    for stale_tree in [&stale_nullary, &stale_wrong_col, &nested_wrong_col] {
        let mut calls = 0usize;
        assert_eq!(
            operad
                .gate_tree(stale_tree, &mut |_, _| {
                    calls += 1;
                    AntiOpVerdict::Cleared
                })
                .unwrap_err()
                .code,
            RefusalCode::GuardSlotInvalid
        );
        assert_eq!(calls, 0);
        assert_eq!(
            operad
                .gate_tree_ops(stale_tree, &mut |_, _| {
                    calls += 1;
                    AntiOpVerdict::Cleared
                })
                .unwrap_err()
                .code,
            RefusalCode::GuardSlotInvalid
        );
        assert_eq!(calls, 0);
    }

    // 3. Aggregate cost > MAX_OP_COST fails preflight in eval_tree, eval_tree_with_residual, and OpResolver.
    let f_max = OperadOp::with_cost(
        "f_max",
        vec![Colour::State],
        Colour::Code,
        Polarity::Plus,
        ResidualEffect::Neutral,
        SwarmWing::Techne,
        Terms::default(),
        MAX_OP_COST,
    )
    .unwrap();
    let g_one = OperadOp::with_cost(
        "g_one",
        vec![Colour::Code],
        Colour::Proof,
        Polarity::Plus,
        ResidualEffect::Neutral,
        SwarmWing::Techne,
        Terms::default(),
        1,
    )
    .unwrap();
    let overflow_tree = compose_at(
        &PlanarTree::corolla(g_one.clone()).unwrap(),
        0,
        &PlanarTree::corolla(f_max.clone()).unwrap(),
    )
    .unwrap();
    assert_eq!(
        overflow_tree.total_cost().unwrap_err().code,
        RefusalCode::InvalidRational
    );

    let mut eval_calls = 0usize;
    assert_eq!(
        eval_tree(&overflow_tree, &["s".to_string()], &mut |_, _| {
            eval_calls += 1;
            Ok("ok".to_string())
        })
        .unwrap_err()
        .code,
        RefusalCode::InvalidRational
    );
    assert_eq!(eval_calls, 0);

    assert_eq!(
        eval_tree_with_residual(&overflow_tree, &["s".to_string()], &mut |_, _| {
            eval_calls += 1;
            Ok(("ok".to_string(), Ratio::ZERO))
        })
        .unwrap_err()
        .code,
        RefusalCode::InvalidRational
    );
    assert_eq!(eval_calls, 0);

    let resolver = OpResolver::new(vec![f_max, g_one]).unwrap();
    assert_eq!(
        resolver
            .resolve(&[Colour::State], Colour::Proof, 4)
            .unwrap_err()
            .code,
        RefusalCode::InvalidRational
    );
}
