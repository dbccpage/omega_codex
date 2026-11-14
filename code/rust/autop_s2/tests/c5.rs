use omega_autop_s1 as s1;
use omega_autop_s2::{
    self as s2, BoardSnapshot, FixtureCapability, Invocation, Receipt, RunOutcome, Verification,
};
use serde_json::{json, Value};
const SRC: &str = include_str!("../examples/resolve.autop");
fn input(board: &BoardSnapshot, prices: [u64; 3], budget: u64) -> String {
    json!({"b":board,"offers":[{"board":board.id,"instrument":"chord","price":prices[0]},{"board":board.id,"instrument":"left_face","price":prices[1]},{"board":board.id,"instrument":"right_face","price":prices[2]},{"board":board.id,"instrument":"outer_parity","price":0}],"budget":budget}).to_string()
}
fn direct(outer: u8, chord: bool, editable: u8) -> Option<(u32, u8)> {
    // Independent label enumeration, not the parity planner or S2 evaluator.
    (0u8..16)
        .map(|labels| {
            let actual = outer | (u8::from(chord) << 4);
            [(0, 1), (1, 3), (3, 2), (2, 0), (0, 3)]
                .iter()
                .enumerate()
                .fold(0u8, |mask, (i, (a, b))| {
                    mask | ((((labels >> a) ^ (labels >> b) ^ (actual >> i)) & 1) << i)
                })
        })
        .filter(|mask| mask & !editable == 0)
        .map(|mask| (mask.count_ones(), mask))
        .min()
}
fn record(r: &Receipt) -> &s1::Record {
    let RunOutcome::C5 { record, .. } = &r.body.outcome else {
        panic!("C5 required")
    };
    record
}

#[test]
fn full_c5_lowering_corpus_and_typed_residuals() {
    let module = s2::compile(SRC).unwrap();
    let (mut executions, mut outside, mut feasible) = (0, 0, 0);
    let mut census = [0usize; 5];
    for outer in 0..16 {
        for editable in 0..32 {
            let board = BoardSnapshot {
                id: 7,
                version: 3,
                outer,
                editable,
            };
            let minima = [
                direct(outer, false, editable),
                direct(outer, true, editable),
            ];
            for minimum in minima {
                census[minimum.map(|m| m.0 as usize).unwrap_or(4)] += 1;
            }
            if minima.iter().any(Option::is_none) {
                let input = input(&board, [3, 1, 2], 100);
                let inv = Invocation::new("resolve", &input, 0);
                let mut cap = FixtureCapability::new(board, true).unwrap();
                let r = s2::invoke(&module, inv, Some(&mut cap)).unwrap();
                assert_eq!(
                    s2::verify(&module, inv, &r, Some(&cap)).unwrap(),
                    Verification::ResidualChecked
                );
                assert_eq!(cap.issued_count(), 0);
                assert!(matches!(
                    record(&r).payload.outcome,
                    s1::Outcome::Unresolved {
                        reason: s1::UnresolvedReason::UnrepairableCompletions { .. }
                    }
                ));
                outside += 1;
                continue;
            }
            feasible += 1;
            for p0 in 0..4 {
                for p1 in 0..4 {
                    for p2 in 0..4 {
                        let prices = [p0, p1, p2];
                        let selected = (0..3).min_by_key(|i| (prices[*i], *i)).unwrap();
                        for chord in [false, true] {
                            let input = input(&board, prices, 100);
                            let inv = Invocation::new("resolve", &input, executions);
                            let mut cap = FixtureCapability::new(board.clone(), chord).unwrap();
                            let r = s2::invoke(&module, inv, Some(&mut cap)).unwrap();
                            assert_eq!(
                                s2::verify(&module, inv, &r, Some(&cap)).unwrap(),
                                Verification::AnswerChecked
                            );
                            let payload = &record(&r).payload;
                            let s1::Outcome::Checked { certificate } = &payload.outcome else {
                                panic!("not checked")
                            };
                            let minimum = minima[usize::from(chord)].unwrap();
                            assert_eq!((certificate.minimum_flips, certificate.edit_mask), minimum);
                            assert_eq!(
                                payload.selected.unwrap(),
                                s1::Offer {
                                    instrument: [
                                        s1::Instrument::Chord,
                                        s1::Instrument::LeftFace,
                                        s1::Instrument::RightFace
                                    ][selected],
                                    price: prices[selected]
                                }
                            );
                            assert_eq!(payload.work.read_price_spent, prices[selected]);
                            assert_eq!(payload.work.edit_price_reserved, u64::from(minimum.0));
                            assert_eq!(payload.work.read_count, 1);
                            assert_eq!(cap.issued_count(), 1);
                            executions += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(census, [256, 512, 120, 0, 136]);
    assert_eq!((feasible, outside, executions), (392, 120, 50_176));
    println!("S2 C5 corpus: 1024 carrier cases; {feasible} both-feasible public cases; {outside} typed residuals; {executions} checked executions");
}

#[test]
fn two_repairs_budget_separation_subset_optimum_and_replay() {
    let module = s2::compile(SRC).unwrap();
    let board = BoardSnapshot {
        id: 7,
        version: 3,
        outer: 8,
        editable: 5,
    };
    let input = input(&board, [3, 1, 2], 2);
    for (chord, edit) in [(false, 4), (true, 1)] {
        let inv = Invocation::new("resolve", &input, 27);
        let mut cap = FixtureCapability::new(board.clone(), chord).unwrap();
        let r = s2::invoke(&module, inv, Some(&mut cap)).unwrap();
        assert!(
            matches!(&record(&r).payload.outcome,s1::Outcome::Checked{certificate} if certificate.edit_mask==edit)
        );
        assert_eq!(
            (
                record(&r).payload.work.read_price_spent,
                record(&r).payload.work.edit_price_reserved
            ),
            (1, 1)
        );
        assert_eq!(
            s2::verify(&module, inv, &r, Some(&cap)).unwrap(),
            Verification::AnswerChecked
        );
        let again = s2::invoke(&module, inv, Some(&mut cap)).unwrap();
        assert!(matches!(
            record(&again).payload.outcome,
            s1::Outcome::Refused {
                reason: s1::ObservationError::ReplayedRequest
            }
        ));
        assert_eq!(cap.issued_count(), 1);
    }
    let mut cap = FixtureCapability::new(board.clone(), false).unwrap();
    let inv = Invocation::new("chord_only", &input, 1);
    let r = s2::invoke(&module, inv, Some(&mut cap)).unwrap();
    assert!(matches!(
        record(&r).payload.outcome,
        s1::Outcome::Stopped {
            reason: s1::StopReason::ReadBudget
        }
    ));
    assert_eq!(cap.issued_count(), 0);
    let input = input.replace("\"budget\":2", "\"budget\":4");
    let inv = Invocation::new("chord_only", &input, 2);
    let r = s2::invoke(&module, inv, Some(&mut cap)).unwrap();
    assert_eq!(record(&r).payload.selected.unwrap().price, 3);
    assert_eq!(
        s2::verify(&module, inv, &r, Some(&cap)).unwrap(),
        Verification::AnswerChecked
    );
}

#[test]
fn capability_forgery_stale_state_and_query_failure_issue_no_read() {
    let module = s2::compile(SRC).unwrap();
    let board = BoardSnapshot {
        id: 7,
        version: 3,
        outer: 8,
        editable: 5,
    };
    let input = input(&board, [3, 1, 2], 2);
    let inv = Invocation::new("resolve", &input, 0);
    assert!(s2::invoke(&module, inv, None).is_err());
    for board in [
        BoardSnapshot {
            id: 8,
            ..board.clone()
        },
        BoardSnapshot {
            version: 4,
            ..board.clone()
        },
        BoardSnapshot {
            outer: 0,
            ..board.clone()
        },
        BoardSnapshot {
            editable: 31,
            ..board.clone()
        },
    ] {
        let mut cap = FixtureCapability::new(board, false).unwrap();
        assert!(s2::invoke(&module, inv, Some(&mut cap))
            .unwrap_err()
            .reason
            .contains("mismatch"));
        assert_eq!(cap.issued_count(), 0);
    }
    let mut cap = FixtureCapability::new(board.clone(), false).unwrap();
    let mut forged: Value = serde_json::from_str(&input).unwrap();
    forged["cap"] = json!({"board":7,"version":3});
    let forged = forged.to_string();
    assert!(s2::invoke(
        &module,
        Invocation::new("resolve", &forged, 0),
        Some(&mut cap)
    )
    .is_err());
    assert_eq!(cap.issued_count(), 0);
    let mut conflict: Value = serde_json::from_str(&input).unwrap();
    conflict["offers"]
        .as_array_mut()
        .unwrap()
        .push(json!({"board":7,"instrument":"chord","price":4}));
    let conflict = conflict.to_string();
    assert!(s2::invoke(
        &module,
        Invocation::new("resolve", &conflict, 1),
        Some(&mut cap)
    )
    .unwrap_err()
    .reason
    .contains("key"));
    assert_eq!(cap.issued_count(), 0);
    let failing = SRC.replace("where b.accepts(o)", "where (o.price - 10) == 0");
    let module = s2::compile(&failing).unwrap();
    assert_eq!(
        s2::invoke(&module, inv, Some(&mut cap)).unwrap_err().kind,
        s2::ProblemKind::Stopped
    );
    assert_eq!(cap.issued_count(), 0);
    let module = s2::compile(SRC).unwrap();
    let mut inv = inv;
    inv.fuel = 10;
    let e = s2::invoke(&module, inv, Some(&mut cap)).unwrap_err();
    assert_eq!(e.kind, s2::ProblemKind::Stopped);
    assert_eq!(cap.issued_count(), 0);
}

#[test]
fn resealed_source_input_lowering_request_and_evidence_mutations_fail() {
    let module = s2::compile(SRC).unwrap();
    let board = BoardSnapshot {
        id: 7,
        version: 3,
        outer: 8,
        editable: 5,
    };
    let input = input(&board, [3, 1, 2], 2);
    let inv = Invocation::new("resolve", &input, 12);
    let mut cap = FixtureCapability::new(board.clone(), false).unwrap();
    let receipt = s2::invoke(&module, inv, Some(&mut cap)).unwrap();
    assert_eq!(
        s2::verify(
            &module,
            inv,
            &Receipt::parse(&receipt.to_json().unwrap()).unwrap(),
            Some(&cap)
        )
        .unwrap(),
        Verification::AnswerChecked
    );
    for mutation in 0..12 {
        let mut body = receipt.body.clone();
        match mutation {
            0 => body.source_sha256.push('0'),
            1 => body.input_sha256.push('0'),
            2 => body.request_id += 1,
            3 => body.contract_sha256.push('0'),
            4 => body.entry = "chord_only".into(),
            5 => body.work.steps += 1,
            6 => body.fuel -= 1,
            _ => {
                let RunOutcome::C5 {
                    lowered_source,
                    record,
                } = &mut body.outcome
                else {
                    unreachable!()
                };
                match mutation {
                    7 => lowered_source.push_str("# changed\n"),
                    8 => record.payload.binding.version += 1,
                    9 => record.payload.reading.as_mut().unwrap().value ^= true,
                    10 => {
                        let s1::Outcome::Checked { certificate } = &mut record.payload.outcome
                        else {
                            unreachable!()
                        };
                        certificate.edit_mask ^= 1;
                    }
                    11 => record.payload.work.read_price_spent += 1,
                    _ => unreachable!(),
                };
                *record = s1::Record::seal(record.payload.clone());
            }
        }
        let altered = Receipt::seal(body).unwrap();
        assert!(
            s2::verify(&module, inv, &altered, Some(&cap)).is_err(),
            "accepted mutation {mutation}"
        );
    }
    // Copying all outer hashes is still not enough: S1 source must be regenerated.
    let changed_source = format!("{SRC}\n# source revision\n");
    let changed = s2::compile(&changed_source).unwrap();
    let mut body = receipt.body.clone();
    body.source_sha256 = changed.source_sha256().into();
    let altered = Receipt::seal(body).unwrap();
    assert!(s2::verify(&changed, inv, &altered, Some(&cap)).is_err());
    let changed_input = input.replace("\"price\":3", "\"price\":4");
    let mut body = receipt.body.clone();
    body.input_sha256 = s1::digest(changed_input.as_bytes());
    let altered = Receipt::seal(body).unwrap();
    assert!(s2::verify(
        &module,
        Invocation::new("resolve", &changed_input, 12),
        &altered,
        Some(&cap)
    )
    .is_err());
    let unissued = FixtureCapability::new(board, false).unwrap();
    assert!(s2::verify(&module, inv, &receipt, Some(&unissued)).is_err());
    assert_eq!(cap.issued_count(), 1);
}

#[test]
fn rebinding_all_public_headers_cannot_transplant_an_issued_reading() {
    let module = s2::compile(SRC).unwrap();
    let board = BoardSnapshot {
        id: 7,
        version: 3,
        outer: 8,
        editable: 5,
    };
    let old_input = input(&board, [3, 1, 2], 2);
    let old_inv = Invocation::new("resolve", &old_input, 12);
    let mut original_cap = FixtureCapability::new(board.clone(), false).unwrap();
    let old = s2::invoke(&module, old_inv, Some(&mut original_cap)).unwrap();
    let changed_input = input(&board, [4, 1, 2], 2);
    let changed_inv = Invocation::new("resolve", &changed_input, 12);
    let mut new_cap = FixtureCapability::new(board, false).unwrap();
    let new = s2::invoke(&module, changed_inv, Some(&mut new_cap)).unwrap();
    // Copy every public header, exact recomputed work, and generated S1 source.
    // Reseal both envelopes and rewrite both reading/payload source bindings.
    // The original host ledger still did not issue this context's reading.
    let mut forged = new.body.clone();
    let RunOutcome::C5 {
        record: old_record, ..
    } = old.body.outcome
    else {
        unreachable!()
    };
    let RunOutcome::C5 { record, .. } = &mut forged.outcome else {
        unreachable!()
    };
    let binding = record.payload.binding.clone();
    let mut payload = old_record.payload;
    payload.binding = binding.clone();
    payload.reading.as_mut().unwrap().request.binding = binding;
    *record = s1::Record::seal(payload);
    let forged = Receipt::seal(forged).unwrap();
    assert!(
        s2::verify(&module, changed_inv, &forged, Some(&original_cap))
            .unwrap_err()
            .reason
            .contains("evidence")
    );
    assert_eq!(
        s2::verify(&module, changed_inv, &new, Some(&new_cap)).unwrap(),
        Verification::AnswerChecked
    );
    assert_eq!(original_cap.issued_count(), 1);
}

#[test]
fn effect_calls_cannot_hide_in_functions_methods_or_predicates() {
    for extra in [
        "fn f(b:Board,offers:Offers,budget:Nat64)->C5Outcome = resolve(b,offers,0,budget);",
        "fn Board.bad()->Bool = c5.resolve(self,0,0,0);",
        "fn bad(b:Board,offers:Offers)->Offers = from o in offers where c5.resolve(b,offers,0,0) select o;",
        "action bad(b:Board,offers:Offers,cap:ObserveCap,budget:Nat64)->C5Outcome effects {observe(cap),spend(budget)} = if true then c5.resolve(b,offers,cap,budget) else c5.resolve(b,offers,cap,budget);",
        "action bad(b:Board,offers:Offers,cap:ObserveCap,budget:Nat64)->C5Outcome effects {observe(cap),spend(budget)} = c5.resolve(b,offers,0,budget);",
        "action bad(b:Board,offers:Offers,cap:ObserveCap,budget:Nat64)->C5Outcome effects {observe(cap),spend(budget)} = c5.resolve(let x=cap in b,offers,cap,budget);",
        "action bad(b:Board,offers:Offers,cap:ObserveCap,budget:Nat64)->C5Outcome effects {observe(cap),spend(budget)} = c5.resolve(let x={token:cap} in b,offers,cap,budget);",
    ]{assert!(s2::compile(&format!("{SRC}\n{extra}")).is_err(),"accepted {extra}");}
}

#[test]
fn post_read_budget_stop_retains_spend_and_missing_offers_are_residuals() {
    let module = s2::compile(SRC).unwrap();
    let board = BoardSnapshot {
        id: 7,
        version: 3,
        outer: 8,
        editable: 5,
    };
    for (prices, budget, reason) in [
        ([3, 1, 2], 1, s1::StopReason::EditBudget),
        ([u64::MAX; 3], u64::MAX, s1::StopReason::CostOverflow),
    ] {
        let input = input(&board, prices, budget);
        let inv = Invocation::new("resolve", &input, 0);
        let mut cap = FixtureCapability::new(board.clone(), false).unwrap();
        let r = s2::invoke(&module, inv, Some(&mut cap)).unwrap();
        assert_eq!(record(&r).payload.outcome, s1::Outcome::Stopped { reason });
        assert_eq!(cap.issued_count(), 1);
        assert_eq!(record(&r).payload.work.read_price_spent, budget);
        assert_eq!(record(&r).payload.work.edit_price_reserved, 0);
        assert_eq!(
            s2::verify(&module, inv, &r, Some(&cap)).unwrap(),
            Verification::NoAcceptedEvidence
        );
    }
    for offers in [
        json!([]),
        json!([{"board":7,"instrument":"outer_parity","price":0}]),
    ] {
        let input = json!({"b":board,"offers":offers,"budget":100}).to_string();
        let inv = Invocation::new("resolve", &input, 0);
        let mut cap = FixtureCapability::new(board.clone(), false).unwrap();
        let r = s2::invoke(&module, inv, Some(&mut cap)).unwrap();
        assert_eq!(
            record(&r).payload.outcome,
            s1::Outcome::Unresolved {
                reason: s1::UnresolvedReason::MissingSeparatingInstrument
            }
        );
        assert_eq!(cap.issued_count(), 0);
        assert_eq!(
            s2::verify(&module, inv, &r, Some(&cap)).unwrap(),
            Verification::ResidualChecked
        );
    }
}
