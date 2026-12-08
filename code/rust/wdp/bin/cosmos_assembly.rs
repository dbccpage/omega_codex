//! First working Anomalon Cosmos assembly route.
//!
//! One driver calls existing owners. Each call is an implementation join.
//! It is not a mathematical derivation, and it does not close OWE-05.
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};
use std::process::ExitCode;

use engine_wdp::coda::layer8_fda::Layer8Fda;
use engine_wdp::coda::pipeline::evaluate_coda_pipeline_with_grant;
use engine_wdp::coda::q::finite_qm_types::{FiniteQmContractV1, SMOKE_FIXTURE_SHA256};
use engine_wdp::coda::types::{ExternalAuthorityGrant, FirewallDecision, ProblemInstance};
use engine_wdp::ddc::swarm_kernel::{self, SwarmPurityRefusal};
use engine_wdp::ddc::DdcTapeParser;
use engine_wdp::genesis_primitive_execution::PrimitiveEvent;
use engine_wdp::genesis_questions::{Answer, ProtectedQuestion, Question};
use engine_wdp::genesis_report_runtime::{
    evaluate, source_sha256, Decision, NamedHistory, RepairAllowance, Request, REQUEST_SCHEMA,
};
use engine_wdp::institution::{Carrier, Institution, Presentation};
use engine_wdp::presheaf::{solve_observer_descent, CoveringSieve, LocalReportSection};
use engine_wdp::prime_algos::PrimeDescentCoordinator;
use engine_wdp::question_preserving_encoding::{check, encode_cochain, Task};
use engine_wdp::solver_of_solvers::{CarrierEdge, FiniteCarrier2};
use lggr_derivations::finite_cases::composition_case;
use num_bigint::BigInt;
use num_rational::BigRational;

fn rat(value: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(value))
}

fn history_x(id: &str) -> NamedHistory {
    NamedHistory {
        id: id.into(),
        events: vec![PrimitiveEvent::Supply { token: "<>".into() }],
    }
}

fn history_y(id: &str) -> NamedHistory {
    NamedHistory {
        id: id.into(),
        events: vec![
            PrimitiveEvent::Supply { token: "<>".into() },
            PrimitiveEvent::AdmitDatum {
                token: "datum_y".into(),
            },
        ],
    }
}

fn forgotten_request(continuation_id: &str) -> Request {
    Request {
        schema_version: REQUEST_SCHEMA.into(),
        source_sha256: source_sha256(),
        histories: vec![history_x("hist_x"), history_y("hist_y")],
        questions: vec![ProtectedQuestion {
            id: "has_datum_y".into(),
            question: Question::HasDatum("datum_y".into()),
        }],
        continuations: vec![NamedHistory {
            id: continuation_id.into(),
            events: vec![],
        }],
        report: vec!["forgotten".into(), "forgotten".into()],
        global: None,
        repair: Some(RepairAllowance {
            max_steps: 16,
            max_pair_checks: 10_000,
        }),
    }
}

fn decision_line(decision: &Decision<String, Vec<Answer>>) -> String {
    match decision {
        Decision::Collision {
            first,
            second,
            report,
            first_answer,
            second_answer,
        } => format!(
            "Decision::Collision first={first} second={second} report={report} first_answer={first_answer:?} second_answer={second_answer:?}"
        ),
        Decision::Decoder { entries } => format!("Decision::Decoder entries={entries:?}"),
    }
}

fn firewall_name(decision: FirewallDecision) -> &'static str {
    match decision {
        FirewallDecision::PermitAuthorized => "PermitAuthorized",
        FirewallDecision::RouteClosedResidual => "RouteClosedResidual",
        FirewallDecision::RouteRefused => "RouteRefused",
    }
}

fn triangle_d0() -> Vec<Vec<BigRational>> {
    vec![
        vec![rat(-1), rat(1), rat(0)],
        vec![rat(0), rat(-1), rat(1)],
        vec![rat(1), rat(0), rat(-1)],
    ]
}

fn anchored_problem(problem_id: &str) -> ProblemInstance {
    let mut problem = ProblemInstance::new(problem_id);
    problem.raw_data = "running_pair_anchored".into();
    problem.candidate_sieve = vec!["anchored_x_y".into()];
    problem.coarse_profile = vec![0, 1];
    problem.fine_profile = vec![0, 1];
    problem.projection_map = BTreeMap::from([(0, 0), (1, 1)]);
    problem.local_sections = BTreeMap::from([
        ("hist_x".to_string(), vec![rat(0), rat(0), rat(0)]),
        ("hist_y".to_string(), vec![rat(1), rat(1), rat(1)]),
    ]);
    problem.d0 = triangle_d0();
    problem.d1 = vec![vec![rat(1), rat(1), rat(1)]];
    problem.defect_cochain = vec![rat(0), rat(0), rat(0)];
    problem
}

fn three_window() -> (CoveringSieve, Vec<LocalReportSection>) {
    let carrier = BTreeSet::from(["x0".to_string(), "x1".to_string(), "x2".to_string()]);
    let contexts = BTreeMap::from([
        (
            "W01".to_string(),
            BTreeSet::from(["x0".to_string(), "x1".to_string()]),
        ),
        (
            "W12".to_string(),
            BTreeSet::from(["x1".to_string(), "x2".to_string()]),
        ),
        (
            "W20".to_string(),
            BTreeSet::from(["x2".to_string(), "x0".to_string()]),
        ),
    ]);
    let sieve = CoveringSieve::new(carrier, contexts).expect("three-window cover");
    let sections = vec![
        LocalReportSection::new(
            "W01".into(),
            BTreeMap::from([("x0".into(), "0".into()), ("x1".into(), "0".into())]),
        ),
        LocalReportSection::new(
            "W12".into(),
            BTreeMap::from([("x1".into(), "0".into()), ("x2".into(), "0".into())]),
        ),
        LocalReportSection::new(
            "W20".into(),
            BTreeMap::from([("x2".into(), "0".into()), ("x0".into(), "1".into())]),
        ),
    ];
    (sieve, sections)
}

fn work_packet(operations: &[&str]) -> Vec<u8> {
    let value = serde_json::json!({
        "schema_version": "omega.agent_work.v1",
        "item_id": "dda:cosmos-assembly",
        "carrier": {"id": "hist_x_hist_y", "coefficient_ring": "F2"},
        "c0": ["v0"],
        "c1": ["e0", "e1"],
        "c2": ["f0"],
        "d0": [[true], [true]],
        "d1": [[true, true]],
        "zero_rel": "d1*d0=0",
        "defects": [{"defect_id": "q1", "residual": [true, false]}],
        "allowed_operations": operations,
        "oracle_policy": "route",
        "evidence_ceiling": "AuthorityEffect::None",
        "packet_refs": ["dda.md", "symbol.md"],
        "write_surface": ["code/rust/wdp/bin/cosmos_assembly.rs"],
        "budgets": {
            "max_wall_seconds": 10,
            "max_changed_files": 1,
            "max_diff_bytes": 1000,
            "max_repairs": 2
        },
        "nonclaims": [
            "GTOC-1..8 are not globally proved",
            "No CertifiedAuthority is minted",
            "Agent artifacts have AuthorityEffect::None"
        ],
        "terminal_policy": {"allow_survivor": false, "require_terminal_op": true},
        "adequate": true
    });
    serde_json::to_vec(&value).expect("work packet json")
}

fn main() -> ExitCode {
    println!("route=engine_wdp four-step (hist_x, hist_y)");
    println!("join_label=implementation");
    println!("mathematical_derivation=not_recorded_for_this_driver");
    println!("canonical_vocabulary=Terms,holds_on,supplies_terms");
    println!("before_admission_and_demand=NOT_RENAMED");
    println!("OWE-05=OPEN");
    println!("GEN-WDP-O01_through_O05=OPEN");
    println!("diag(1,-1)=recorded_contradiction_not_executed");
    println!("ledger_scope=stops_at_ANA-004 readme_spine=extends_ANA-005_ANA-006 recorded_not_reconciled");
    println!("dag_nodes=4802 spine_assignments=3401 recorded_not_recomputed");

    let task = Task {
        derivative: [0, 0],
        value_at_zero: 0,
    };
    let report_x = encode_cochain(task, [0, 0, 0]).expect("encode x");
    let report_y = encode_cochain(task, [1, 1, 1]).expect("encode y");
    let check_x = check(task, [0, 0, 0]);
    let check_y = check(task, [1, 1, 1]);
    let foundation_ok = report_x.edges == [0, 0, 0]
        && report_x.anchor == 0
        && report_y.edges == [0, 0, 0]
        && report_y.anchor == 1
        && check_x == Ok(true)
        && check_y == Ok(false);
    println!(
        "foundation edges_x={:?} anchor_x={} edges_y={:?} anchor_y={} check_x={:?} check_y={:?}",
        report_x.edges,
        report_x.anchor,
        report_y.edges,
        report_y.anchor,
        check_x,
        check_y
    );

    let (sieve, sections) = three_window();
    let descent = solve_observer_descent(&sieve, &sections).expect("descent");
    let obstruction_ok = !descent.is_compatible
        && descent.global_section.is_none()
        && descent.obstruction.as_ref().is_some_and(|item| {
            item.point == "x0" && item.value_i == "0" && item.value_j == "1"
        });
    let obstruction = descent
        .obstruction
        .as_ref()
        .map(|item| {
            format!(
                "SheafGluingObstruction point={} value_i={} value_j={}",
                item.point, item.value_i, item.value_j
            )
        })
        .unwrap_or_else(|| "none".into());
    println!(
        "obstruction is_compatible={} global_section={} {obstruction}",
        descent.is_compatible,
        descent.global_section.is_some()
    );

    let zero = rat(0);
    let bare = ProblemInstance::new("hist_x_hist_y_zero_defect");
    let (record, decision, token) =
        Layer8Fda::evaluate_with_grant(&bare, &zero, &zero, false, None);
    println!(
        "layer8_zero decision={} token_none={} message={}",
        firewall_name(decision),
        token.is_none(),
        record.diagnostic_message
    );
    let grant = ExternalAuthorityGrant {
        grant_id: "unverified".into(),
        signature_hex: "00".into(),
        grantee: "assembly".into(),
    };
    let (grant_record, grant_decision, grant_token) =
        Layer8Fda::evaluate_with_grant(&bare, &zero, &zero, false, Some(&grant));
    println!(
        "layer8_grant decision={} token_none={} message={}",
        firewall_name(grant_decision),
        grant_token.is_none(),
        grant_record.diagnostic_message
    );

    let coda = evaluate_coda_pipeline_with_grant(
        &anchored_problem("cosmos_assembly_anchored"),
        None,
    );
    let coda_ok = coda.firewall_decision == FirewallDecision::RouteClosedResidual
        && coda.authority_token.is_none();
    println!(
        "coda terminal={:?} firewall={} token_none={}",
        coda.terminal_kind,
        firewall_name(coda.firewall_decision),
        coda.authority_token.is_none()
    );

    let tape = r#"{"sequence":0,"parent_sha256":null,"payload":{"letter":"T","phi_1":"0.1","gamma_2":"0"}}"#;
    let ddc_ok = match DdcTapeParser::parse_jsonl(tape) {
        Ok(receipt) => {
            let ok = receipt.tape_str == "T"
                && receipt.initial_phi1.as_deref() == Some("1/10")
                && receipt.authority_effect == "None";
            println!(
                "ddc letter_tape={} initial_phi1={} authority_effect={} laws_not_a_discharge",
                receipt.tape_str,
                receipt.initial_phi1.as_deref().unwrap_or("none"),
                receipt.authority_effect
            );
            ok
        }
        Err(refusal) => {
            println!("ddc refusal={} {}", refusal.code, refusal.message);
            false
        }
    };

    let carrier = FiniteCarrier2 {
        num_vertices: 3,
        edges: vec![
            CarrierEdge {
                tail: 0,
                head: 1,
                weight: 1,
            },
            CarrierEdge {
                tail: 1,
                head: 2,
                weight: 1,
            },
            CarrierEdge {
                tail: 2,
                head: 0,
                weight: 1,
            },
        ],
        faces: vec![(0, 1, 2)],
    };
    let mut prime = PrimeDescentCoordinator::new("cosmos-assembly", 2);
    let prime_ok = match prime.execute_descent(&carrier, &[1, 1, 1]) {
        Ok(receipt) => {
            let ok = receipt.terminal_status == "DIAGNOSTIC_ONLY"
                && !receipt.laws_passed
                && receipt.authority_effect == "None";
            println!(
                "prime status={} laws_passed={} authority_effect={} phi1={} gamma2={}",
                receipt.terminal_status,
                receipt.laws_passed,
                receipt.authority_effect,
                receipt.phi1,
                receipt.gamma2
            );
            ok
        }
        Err(error) => {
            println!("prime refusal={error}");
            false
        }
    };
    let mut prime_grant = PrimeDescentCoordinator::new("cosmos-assembly-grant", 2);
    let prime_grant_refused = match prime_grant.execute_descent_with_grant(&carrier, &[1, 1, 1], Some(&grant)) {
        Ok(receipt) => {
            println!(
                "prime_grant unexpected_ok status={} laws_passed={}",
                receipt.terminal_status, receipt.laws_passed
            );
            false
        }
        Err(error) => {
            let msg = error.to_string();
            println!("prime_grant refusal={msg}");
            msg.contains("EXTERNAL_GRANT_VERIFIER_UNAVAILABLE")
        }
    };

    let (singles, global, defect) = composition_case();
    let lggr_ok = singles == [true, true] && !global && defect == -1;
    println!(
        "lggr_composition singles={singles:?} global={global} evaluator_defect={defect} label=implementation"
    );

    let actor_f2_ok = match engine_wdp::ddc::agent_contract::parse_work_packet(&work_packet(&["E", "I", "M", "T"])) {
        Ok((packet, _)) => {
            let ok = packet.evidence_ceiling == "AuthorityEffect::None";
            println!(
                "actor_f2_packet=accepted item={} ceiling={}",
                packet.item_id, packet.evidence_ceiling
            );
            ok
        }
        Err(error) => {
            println!("actor_f2_packet=refused {error}");
            false
        }
    };
    let actor_non_f2_refused = match engine_wdp::ddc::agent_contract::parse_work_packet(&work_packet(&["E", "C", "T"])) {
        Ok(_) => {
            println!("actor_non_f2=unexpected_accept");
            false
        }
        Err(error) => {
            println!("actor_non_f2=refused {error}");
            true
        }
    };
    let swarm_claim_ok = match swarm_kernel::CoordinatorDdcStep::try_new(
        "E",
        "obstructed",
        "held",
        "hist_x_hist_y",
        None,
        "cosmos-assembly",
        "None",
    ) {
        Ok(step) => {
            let ok = step.letter.letter() == "E" && step.authority_effect == "None";
            println!(
                "swarm_claim letter={} authority_effect={}",
                step.letter.letter(),
                step.authority_effect
            );
            ok
        }
        Err(error) => {
            println!("swarm_claim refusal={error:?}");
            false
        }
    };
    let swarm_unknown_refused = match swarm_kernel::CoordinatorDdcStep::try_new(
        "Z",
        "obstructed",
        "held",
        "hist_x_hist_y",
        None,
        "cosmos-assembly",
        "None",
    ) {
        Ok(_) => {
            println!("swarm_unknown_letter=unexpected_accept");
            false
        }
        Err(SwarmPurityRefusal::UnknownLetter(letter)) => {
            println!("swarm_unknown_letter=refused {letter}");
            letter == "Z"
        }
        Err(error) => {
            println!("swarm_unknown_letter=refused {error:?}");
            false
        }
    };

    let institution = Institution::new(
        Carrier::new(vec![0, 1]).expect("carrier"),
        vec![
            Presentation::new(vec![0, 1]),
            Presentation::new(vec![1, 0]),
        ],
    )
    .expect("institution");
    let sig_same = institution.sig_eq(0, 0).expect("sig");
    let sig_diff = institution.sig_eq(0, 1).expect("sig");
    let institution_ok = sig_same && !sig_diff;
    println!(
        "institution sig_eq(0,0)={sig_same} sig_eq(0,1)={sig_diff} entry=code/rust/wdp/institution.rs"
    );

    let finite_qm = FiniteQmContractV1::smoke_fixture();
    let finite_hash = finite_qm.canonical_hash_sha256().expect("finite qm hash");
    let finite_qm_ok = finite_hash == SMOKE_FIXTURE_SHA256;
    println!(
        "finite_qm schema={} hash_matches_pin={finite_qm_ok} entry=code/rust/wdp/coda/q/finite_qm_types.rs",
        finite_qm.schema_version
    );
    println!(
        "mub_interface=source_reference atlas/papers/006_quantum_mechanics_and_gravity/006_mub classification_not_minted"
    );
    println!(
        "lean_interface=source_reference fm/lean/AnomalonCosmos/WitnessedDifference/SwarmClaimLedgerContract.lean fm/lean/AnomalonCosmos/WitnessedDifference/SelfUpdateAdoptionGate.lean not_executed"
    );
    println!(
        "swarm_interface=source_reference experiments/anomalon/swarm/README.md claim_handling=existing"
    );

    let pinned = forgotten_request("now");
    let pinned_result = evaluate(&pinned).expect("pinned genesis evaluate");
    println!(
        "replay continuation=now source_sha256={} {}",
        pinned_result.source_sha256,
        decision_line(&pinned_result.report)
    );
    let regenerated = forgotten_request("regen-wrapper");
    let regenerated_result = evaluate(&regenerated).expect("regenerated genesis evaluate");
    println!(
        "replay continuation=regen-wrapper {}",
        decision_line(&regenerated_result.report)
    );
    let repair_steps = pinned_result
        .repair
        .as_ref()
        .map(|repair| repair.steps.len())
        .unwrap_or(0);
    println!("repair_steps={repair_steps}");

    let collision = matches!(
        pinned_result.report,
        Decision::Collision { ref report, .. } if report == "forgotten"
    ) && matches!(
        regenerated_result.report,
        Decision::Collision { ref report, .. } if report == "forgotten"
    );
    println!(
        "PRIMARY joins=question_preserving_encoding,solve_observer_descent,Layer8Fda,evaluate_coda_pipeline_with_grant,DdcTapeParser,PrimeDescentCoordinator,lggr_composition_case,actor_f2_packet,swarm_kernel,institution,finite_qm_smoke"
    );
    println!(
        "PRIMARY obstruction={} replay_collision={collision} OWE-05=OPEN layer8_zero={} layer8_grant={} grant_message={}",
        decision_line(&pinned_result.report),
        firewall_name(decision),
        firewall_name(grant_decision),
        grant_record.diagnostic_message
    );
    if foundation_ok
        && obstruction_ok
        && coda_ok
        && ddc_ok
        && prime_ok
        && prime_grant_refused
        && lggr_ok
        && actor_f2_ok
        && actor_non_f2_refused
        && swarm_claim_ok
        && swarm_unknown_refused
        && institution_ok
        && finite_qm_ok
        && repair_steps == 1
        && collision
        && decision == FirewallDecision::RouteClosedResidual
        && grant_decision == FirewallDecision::RouteRefused
        && grant_record.diagnostic_message == "EXTERNAL_GRANT_VERIFIER_UNAVAILABLE"
        && token.is_none()
        && grant_token.is_none()
    {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(3)
    }
}
