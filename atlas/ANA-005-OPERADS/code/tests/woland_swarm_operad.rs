use omega_moscow_operads::engine_symbol_host_runtime::operand::{OperandStatus, SkillOperandV1};
use omega_moscow_operads::omega_operad_canon::OperadColour;
use omega_moscow_operads::pfp_operads::families::immune_port::{
    Danger, ImmuneScreenRequestV1, LocalImmuneScreenPort, Match,
};
use omega_moscow_operads::woland_swarm_operad::{
    screen_with_immune_port, select_bounded_skill_operands, validate_blind_handoff,
    validate_ddc_motif, validate_ddc_trace, validate_stage_sequence, BudgetLedgerState,
    ImmuneScreenAdapterVerdict, SeatId, SeatOutcome, SwarmSpecialization, SwarmStage, SwarmWing,
    WolandOperadReceipt, WolandSwarmOperad, AUTHORITY_EFFECT_NONE, SWARM_SEATS, SWARM_STAGES,
};
use sha2::{Digest, Sha256};

fn sample_operand(
    id: &str,
    status: OperandStatus,
    target_colour: &str,
    ddc_motif: &str,
    tokens: u64,
    text: &str,
) -> SkillOperandV1 {
    SkillOperandV1 {
        operand_id: id.to_owned(),
        title: id.to_owned(),
        description: "sample".to_owned(),
        source_colour: "Code".to_owned(),
        target_colour: target_colour.to_owned(),
        ddc_motif: ddc_motif.to_owned(),
        content_bytes_len: text.len() as u64,
        token_estimate: tokens,
        status,
        prompt_injection_text: text.to_owned(),
        replay_evidence_hash: "0".repeat(64),
        authority_effect: AUTHORITY_EFFECT_NONE.to_owned(),
    }
}

fn immune_request(
    bytes: &[u8],
    signal1_matches: Vec<Match>,
    danger: Option<Danger>,
) -> ImmuneScreenRequestV1 {
    ImmuneScreenRequestV1 {
        candidate_sha256: Sha256::digest(bytes).into(),
        canonical_bytes: bytes.to_vec(),
        lineage_depth: 1,
        terms_id: "terms.woland_swarm.v1".to_owned(),
        signal1_matches,
        danger,
    }
}

#[test]
fn blind_handoff_requires_discriminate_isolation_and_ordered_seats() {
    let ok_outcomes = [
        SeatOutcome::new(SeatId::Construct, "sha256:aaa", false).unwrap(),
        SeatOutcome::new(SeatId::Discriminate, "sha256:bbb", false).unwrap(),
        SeatOutcome::new(SeatId::Check, "sha256:ccc", true).unwrap(),
        SeatOutcome::new(SeatId::Critique, "sha256:ddd", true).unwrap(),
        SeatOutcome::new(SeatId::Integrate, "sha256:eee", true).unwrap(),
    ];
    assert!(validate_blind_handoff(&ok_outcomes).is_ok());
    assert_eq!(SWARM_SEATS.len(), 5);

    let leaked_discriminate = [
        SeatOutcome::new(SeatId::Construct, "sha256:aaa", false).unwrap(),
        SeatOutcome::new(SeatId::Discriminate, "sha256:bbb", true).unwrap(),
    ];
    assert_eq!(
        validate_blind_handoff(&leaked_discriminate).unwrap_err().code,
        "BLIND_HANDOFF_VIOLATION"
    );

    let premature_integrate = [
        SeatOutcome::new(SeatId::Construct, "sha256:aaa", false).unwrap(),
        SeatOutcome::new(SeatId::Discriminate, "sha256:bbb", false).unwrap(),
        SeatOutcome::new(SeatId::Integrate, "sha256:eee", true).unwrap(),
    ];
    assert_eq!(
        validate_blind_handoff(&premature_integrate).unwrap_err().code,
        "BLIND_HANDOFF_VIOLATION"
    );
}

#[test]
fn stages_and_ddc_trace_reject_cp_and_out_of_order_stages() {
    assert_eq!(SWARM_STAGES.len(), 7);
    assert!(validate_stage_sequence(&SWARM_STAGES).is_ok());
    assert_eq!(
        validate_stage_sequence(&[SwarmStage::Close, SwarmStage::Intake])
            .unwrap_err()
            .code,
        "STAGE_ORDER_VIOLATION"
    );

    assert!(validate_ddc_trace(&["C", "R", "E", "I", "Λ", "D", "M", "T"]).is_ok());
    assert!(validate_ddc_motif("CM").is_ok());
    assert_eq!(validate_ddc_motif("CP").unwrap_err().code, "INVALID_DDC_MOTIF");
    assert_eq!(
        validate_ddc_trace(&["C", "P"]).unwrap_err().code,
        "INVALID_DDC_LETTER"
    );
}

#[test]
fn specialization_narrowing_refuses_widening() {
    let parent = SwarmSpecialization::new(
        [SwarmWing::Techne, SwarmWing::Thanatos],
        ["SeatTransport".to_owned(), "ImmuneAntibodies".to_owned()],
        [OperadColour::Code, OperadColour::Audit, OperadColour::Receipt],
    );
    let valid_child = SwarmSpecialization::new(
        [SwarmWing::Techne],
        ["SeatTransport".to_owned()],
        [OperadColour::Code, OperadColour::Audit],
    );
    assert!(parent.narrow_to(&valid_child).is_ok());

    let widened_wing = SwarmSpecialization::new(
        [SwarmWing::Ooutwire],
        ["SeatTransport".to_owned()],
        [OperadColour::Code],
    );
    assert_eq!(
        parent.narrow_to(&widened_wing).unwrap_err().code,
        "SPECIALIZATION_WIDENING_REFUSED"
    );

    let widened_colour = SwarmSpecialization::new(
        [SwarmWing::Techne],
        ["SeatTransport".to_owned()],
        [OperadColour::Paper],
    );
    assert_eq!(
        parent.narrow_to(&widened_colour).unwrap_err().code,
        "SPECIALIZATION_WIDENING_REFUSED"
    );
}

#[test]
fn skill_operand_bounded_injection_refuses_unpromoted_oversize_and_cp_motif() {
    let promoted = sample_operand("op1", OperandStatus::Promoted, "Audit", "CM", 200, "check");
    assert_eq!(
        select_bounded_skill_operands(std::slice::from_ref(&promoted), Some("Audit"))
            .unwrap()
            .len(),
        1
    );

    let candidate = sample_operand("op_cand", OperandStatus::Candidate, "Audit", "CM", 100, "x");
    assert_eq!(
        select_bounded_skill_operands(&[candidate], Some("Audit"))
            .unwrap_err()
            .code,
        "UNPROMOTED_OPERAND_REFUSED"
    );

    let oversize = sample_operand("op_big", OperandStatus::Promoted, "Audit", "CM", 401, "x");
    assert_eq!(
        select_bounded_skill_operands(&[oversize], Some("Audit"))
            .unwrap_err()
            .code,
        "OPERAND_SIZE_BOUND_EXCEEDED"
    );

    let cp_motif = sample_operand("op_cp", OperandStatus::Promoted, "Audit", "CP", 100, "x");
    assert_eq!(
        select_bounded_skill_operands(&[cp_motif], Some("Audit"))
            .unwrap_err()
            .code,
        "INVALID_DDC_MOTIF"
    );
}

#[test]
fn immune_screen_port_adapter_enforces_two_signals() {
    let port = LocalImmuneScreenPort;
    let clean = immune_request(b"{\"ok\":true}", vec![], None);
    assert_eq!(
        screen_with_immune_port(&port, &clean).unwrap(),
        ImmuneScreenAdapterVerdict::AllowDiagnostic
    );

    let signal2_only = immune_request(
        b"bad",
        vec![],
        Some(Danger::observed(
            "MALFORMED_PAYLOAD",
            "host.contract_check",
            "evidence",
        )),
    );
    assert_eq!(
        screen_with_immune_port(&port, &signal2_only)
            .unwrap_err()
            .code,
        "TWO_SIGNAL_COLLAPSE"
    );

    let hit = Match {
        detector: "r1".to_owned(),
        epitope: "RATIONAL_NONCANONICAL".to_owned(),
        text: "/1".to_owned(),
        offset: 1,
    };
    let both = immune_request(
        b"bad",
        vec![hit],
        Some(Danger::observed(
            "MALFORMED_PAYLOAD",
            "host.contract_check",
            "evidence",
        )),
    );
    assert_eq!(
        screen_with_immune_port(&port, &both).unwrap(),
        ImmuneScreenAdapterVerdict::Quarantine {
            rule_id: "r1".to_owned(),
            reason_code: "MALFORMED_PAYLOAD".to_owned(),
        }
    );
}

#[test]
fn budget_ledger_and_receipt_preserve_terms_and_reject_tampering() {
    let preflight = BudgetLedgerState::PreflightRefused {
        reserved_micro_usd: 500,
    };
    assert_eq!(preflight.spend_micro_usd(), 0);
    assert!(preflight.reservation_released());
    assert_eq!(preflight.settle(100).unwrap_err().code, "INVALID_BUDGET_TRANSITION");

    let inflight = BudgetLedgerState::DispatchedInFlight {
        reserved_micro_usd: 1_000,
    };
    assert!(!inflight.reservation_released());
    let unknown = inflight.mark_outcome_unknown().unwrap();
    assert!(!unknown.reservation_released());
    assert_eq!(unknown.spend_micro_usd(), 1_000);
    let settled = unknown.settle(750).unwrap();
    assert!(settled.reservation_released());
    assert_eq!(settled.spend_micro_usd(), 750);

    let root_spec = SwarmSpecialization::new(
        [SwarmWing::Techne, SwarmWing::Thanatos],
        ["SeatTransport".to_owned()],
        [OperadColour::Code, OperadColour::Audit, OperadColour::Receipt],
    );
    let child_spec = SwarmSpecialization::new(
        [SwarmWing::Techne],
        ["SeatTransport".to_owned()],
        [OperadColour::Code, OperadColour::Audit],
    );
    let operad = WolandSwarmOperad::new(root_spec);
    let operands = [sample_operand(
        "op1",
        OperandStatus::Promoted,
        "Audit",
        "CM",
        100,
        "check",
    )];
    let seats = [
        SeatOutcome::new(SeatId::Construct, "sha256:aaa", false).unwrap(),
        SeatOutcome::new(SeatId::Discriminate, "sha256:bbb", false).unwrap(),
        SeatOutcome::new(SeatId::Check, "sha256:ccc", true).unwrap(),
    ];
    let stages = [
        SwarmStage::Intake,
        SwarmStage::LocalDeclarations,
        SwarmStage::ProposedChange,
        SwarmStage::IndependentCheck,
    ];
    let (mut receipt, picked, verdict) = operad
        .validate_and_issue_receipt(
            "rcpt-woland-001",
            &child_spec,
            &seats,
            &stages,
            &["C", "M", "T"],
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"{\"clean\":1}", vec![], None),
            settled,
            vec!["closed_c10".to_owned(), "blind_discriminate".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap();

    assert_eq!(picked.len(), 1);
    assert_eq!(verdict, ImmuneScreenAdapterVerdict::AllowDiagnostic);
    assert_eq!(receipt.authority_effect, AUTHORITY_EFFECT_NONE);
    assert_eq!(receipt.authorized_by, None);
    receipt.verify().unwrap();

    receipt.authorized_by = Some("human".to_owned());
    assert_eq!(receipt.verify().unwrap_err().code, "AUTHORITY_VIOLATION");
    receipt.authorized_by = None;

    receipt.digest_sha256 = "0".repeat(64);
    assert_eq!(receipt.verify().unwrap_err().code, "RECEIPT_TAMPERED");

    let empty_terms = WolandOperadReceipt::issue(
        "rcpt-bad",
        SeatId::Construct,
        SwarmStage::Intake,
        &validate_ddc_trace(&["C"]).unwrap(),
        vec![],
        vec![],
    );
    assert_eq!(empty_terms.unwrap_err().code, "MISSING_TERMS");
}

#[test]
fn empty_seat_outcomes_and_empty_stages_are_refused() {
    let empty_seats_err = validate_blind_handoff(&[]).unwrap_err();
    assert_eq!(empty_seats_err.code, "EMPTY_SEAT_OUTCOMES");

    let empty_stages_err = validate_stage_sequence(&[]).unwrap_err();
    assert_eq!(empty_stages_err.code, "EMPTY_STAGE_SEQUENCE");

    let root_spec = SwarmSpecialization::new(
        [SwarmWing::Techne],
        ["SeatTransport".to_owned()],
        [OperadColour::Code, OperadColour::Audit],
    );
    let child_spec = SwarmSpecialization::new(
        [SwarmWing::Techne],
        ["SeatTransport".to_owned()],
        [OperadColour::Audit],
    );
    let operad = WolandSwarmOperad::new(root_spec);
    let operands = [sample_operand(
        "op1",
        OperandStatus::Promoted,
        "Audit",
        "CM",
        100,
        "check",
    )];
    let settled = BudgetLedgerState::Settled {
        reserved_micro_usd: 1_000,
        spent_micro_usd: 750,
    };

    let err_empty_seats = operad
        .validate_and_issue_receipt(
            "rcpt-empty-seats",
            &child_spec,
            &[],
            &[SwarmStage::Intake],
            &["C"],
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"{\"clean\":1}", vec![], None),
            settled,
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err_empty_seats.code, "EMPTY_SEAT_OUTCOMES");

    let seats = [SeatOutcome::new(SeatId::Construct, "sha256:aaa", false).unwrap()];
    let err_empty_stages = operad
        .validate_and_issue_receipt(
            "rcpt-empty-stages",
            &child_spec,
            &seats,
            &[],
            &["C"],
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"{\"clean\":1}", vec![], None),
            settled,
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err_empty_stages.code, "EMPTY_STAGE_SEQUENCE");
}
