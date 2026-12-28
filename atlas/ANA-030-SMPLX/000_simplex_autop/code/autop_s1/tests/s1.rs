use omega_autop_s1::*;

const EXAMPLE: &str = include_str!("../examples/hidden_chord.atp");

#[test]
fn serialized_contract_matches_the_executable_carrier_and_instruments() {
    let contract: serde_json::Value =
        serde_json::from_str(include_str!("../contract.json")).unwrap();
    assert_eq!(contract["profile"], PROFILE);
    assert_eq!(contract["receipt_schema"], RECEIPT_SCHEMA);
    assert_eq!(contract["edges"], serde_json::to_value(EDGES).unwrap());
    assert_eq!(
        contract["edge_names"],
        serde_json::to_value(EDGE_NAMES).unwrap()
    );
    assert_eq!(contract["limits"]["source_bytes"], MAX_SOURCE_BYTES);
    assert_eq!(contract["limits"]["receipt_bytes"], MAX_RECEIPT_BYTES);
    let instruments = [
        Instrument::Chord,
        Instrument::LeftFace,
        Instrument::RightFace,
        Instrument::OuterParity,
    ];
    assert_eq!(
        contract["instrument_order"],
        serde_json::to_value(instruments.map(Instrument::name)).unwrap()
    );
    for word in 0u8..32 {
        let outer = std::array::from_fn(|e| word & (1 << e) != 0);
        for instrument in instruments {
            let xor = contract["read_xor_bits"][instrument.name()]
                .as_array()
                .unwrap()
                .iter()
                .fold(0, |value, e| value ^ ((word >> e.as_u64().unwrap()) & 1));
            assert_eq!(instrument.read(outer, word & 16 != 0), xor == 1);
        }
        let defects = contract["face_xor_masks"]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
            .fold(0, |bits, (i, mask)| {
                bits | ((((word & mask.as_u64().unwrap() as u8).count_ones() % 2) as u8) << i)
            });
        assert_eq!(face_defects(word), defects);
    }
}

fn source(outer: u8, editable: u8, prices: [u64; 3], budget: u64) -> String {
    let edges = EDGE_NAMES
        .iter()
        .enumerate()
        .filter(|(e, _)| editable & (1 << e) != 0)
        .map(|(_, name)| *name)
        .collect::<Vec<_>>()
        .join(" ");
    format!("profile omega.c5.v1\ncase census\nversion 1\nouter {} {} {} {}\neditable {edges}\nrelation offers {{\nright_face {}\nleft_face {}\nchord {}\nouter_parity 0\n}}\nbudget {budget}\nresolve cheapest\n",
        outer & 1, (outer >> 1) & 1, (outer >> 2) & 1, (outer >> 3) & 1, prices[2], prices[1], prices[0])
}

// Independent test oracle: enumerate all labelings, then all minimum edit masks.
fn oracle(word: u8, editable: u8) -> (Option<u32>, u32) {
    let mut best = None;
    let mut edits = 0u32;
    for labels in 0u8..16 {
        let mut edit = 0u8;
        for (e, (a, b)) in [(0, 1), (1, 3), (3, 2), (2, 0), (0, 3)]
            .into_iter()
            .enumerate()
        {
            if ((word >> e) & 1) != (((labels >> a) ^ (labels >> b)) & 1) {
                edit |= 1 << e;
            }
        }
        if edit & !editable != 0 {
            continue;
        }
        let cost = edit.count_ones();
        if best.is_none_or(|old| cost < old) {
            best = Some(cost);
            edits = 0;
        }
        if best == Some(cost) {
            edits |= 1u32 << edit;
        }
    }
    (best, edits)
}

#[test]
fn all_1024_carriers_match_vertex_oracle() {
    let mut counts = [0; 4];
    for word in 0..32 {
        for mask in 0..32 {
            let (cost, edits) = oracle(word, mask);
            let got = minimum_edit(word, mask);
            assert_eq!(got.as_ref().map(|c| c.minimum_flips), cost);
            if let Some(c) = got {
                assert_eq!(u32::from(c.edit_mask), edits.trailing_zeros());
                for (e, (a, b)) in EDGES.into_iter().enumerate() {
                    assert_eq!(
                        ((word ^ c.edit_mask) >> e) & 1,
                        ((c.vertex_labels >> a) ^ (c.vertex_labels >> b)) & 1
                    );
                }
            }
            counts[cost.map_or(3, |n| n as usize)] += 1;
        }
    }
    assert_eq!(counts, [256, 512, 120, 136]);
    assert!(minimum_edit(32, 31).is_none());
    assert!(minimum_edit(0, 32).is_none());
    println!("1024 word/mask cases; costs 0,1,2,infeasible: {counts:?}");
}

#[test]
fn all_feasible_pairs_and_zero_through_three_prices_execute_and_verify() {
    let mut pairs = 0;
    let mut policy_cases = 0;
    let mut executions = 0;
    let mut positive = 0;
    for outer in 0..16 {
        for mask in 0..32 {
            if oracle(outer, mask).0.is_none() || oracle(outer | 16, mask).0.is_none() {
                continue;
            }
            pairs += 1;
            for a in 0..4 {
                for b in 0..4 {
                    for c in 0..4 {
                        policy_cases += 1;
                        if a > 0 && b > 0 && c > 0 {
                            positive += 1;
                        }
                        let program = compile(&source(outer, mask, [a, b, c], 5)).unwrap();
                        let expected = [
                            (a, Instrument::Chord),
                            (b, Instrument::LeftFace),
                            (c, Instrument::RightFace),
                        ]
                        .into_iter()
                        .min()
                        .unwrap();
                        let mut chosen = None;
                        for chord in [false, true] {
                            let mut authority = FixtureAuthority::new(&program, chord);
                            let record = execute(&program, 7, &mut authority);
                            assert_eq!(
                                verify(&program, 7, &record, &authority),
                                Ok(Verification::AnswerChecked)
                            );
                            assert_eq!(authority.issued_count(), 1);
                            let offer = record.payload.selected.unwrap();
                            assert_eq!((offer.price, offer.instrument), expected);
                            if let Some(previous) = chosen {
                                assert_eq!(offer, previous);
                            }
                            chosen = Some(offer);
                            let Outcome::Checked { certificate } = &record.payload.outcome else {
                                panic!("expected certificate")
                            };
                            let (cost, edits) = oracle(outer | (u8::from(chord) << 4), mask);
                            assert_eq!(Some(certificate.minimum_flips), cost);
                            assert_eq!(u32::from(certificate.edit_mask), edits.trailing_zeros());
                            let decoded: Record =
                                serde_json::from_slice(&serde_json::to_vec(&record).unwrap())
                                    .unwrap();
                            assert_eq!(decoded, record);
                            executions += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(
        (pairs, policy_cases, positive, executions),
        (392, 25_088, 10_584, 50_176)
    );
    println!("{pairs} feasible pairs; {policy_cases} price cases including {positive} positive cases; {executions} checked executions");
}

#[test]
fn unresolved_pairs_do_not_observe_or_leak_actual_chord() {
    let mut count = 0;
    for outer in 0..16 {
        for mask in 0..32 {
            let missing = u8::from(oracle(outer, mask).0.is_none())
                | (u8::from(oracle(outer | 16, mask).0.is_none()) << 1);
            if missing == 0 {
                continue;
            }
            let program = compile(&source(outer, mask, [1; 3], 5)).unwrap();
            let mut first = None;
            for chord in [false, true] {
                let mut authority = FixtureAuthority::new(&program, chord);
                let record = execute(&program, 0, &mut authority);
                assert_eq!(
                    record.payload.outcome,
                    Outcome::Unresolved {
                        reason: UnresolvedReason::UnrepairableCompletions {
                            completion_mask: missing
                        }
                    }
                );
                assert_eq!(
                    verify(&program, 0, &record, &authority),
                    Ok(Verification::ResidualChecked)
                );
                assert_eq!(authority.issued_count(), 0);
                if let Some(previous) = &first {
                    assert_eq!(&record, previous);
                }
                first = Some(record);
            }
            count += 1;
        }
    }
    assert_eq!(count, 120);
}

#[test]
fn missing_instruments_read_stops_and_edit_stops() {
    for offers in ["", "outer_parity 0\n"] {
        let src = source(1, 5, [1; 3], 2);
        let begin = src.find("right_face").unwrap();
        let end = src.find('}').unwrap();
        let src = format!("{}{offers}{}", &src[..begin], &src[end..]);
        let p = compile(&src).unwrap();
        let mut a = FixtureAuthority::new(&p, false);
        let r = execute(&p, 1, &mut a);
        assert_eq!(
            r.payload.outcome,
            Outcome::Unresolved {
                reason: UnresolvedReason::MissingSeparatingInstrument
            }
        );
        assert_eq!(verify(&p, 1, &r, &a), Ok(Verification::ResidualChecked));
        assert_eq!(a.issued_count(), 0);
    }
    for (budget, reason, reads) in [
        (0, StopReason::ReadBudget, 0),
        (1, StopReason::EditBudget, 1),
    ] {
        let p = compile(&source(1, 5, [1; 3], budget)).unwrap();
        let mut a = FixtureAuthority::new(&p, false);
        let r = execute(&p, 1, &mut a);
        assert_eq!(r.payload.outcome, Outcome::Stopped { reason });
        assert_eq!(r.payload.work.read_count, reads);
        assert_eq!(r.payload.work.edit_price_reserved, 0);
        assert_eq!(a.issued_count(), reads as usize);
        assert_eq!(verify(&p, 1, &r, &a), Ok(Verification::NoAcceptedEvidence));
    }
}

#[test]
fn zero_price_zero_budget_and_u64_boundaries() {
    for (outer, price, budget, expected) in [
        (0, 0, 0, None),
        (1, 0, 0, Some(StopReason::EditBudget)),
        (0, u64::MAX, u64::MAX, None),
        (1, u64::MAX, u64::MAX, Some(StopReason::CostOverflow)),
    ] {
        let p = compile(&source(outer, 31, [price; 3], budget)).unwrap();
        let mut a = FixtureAuthority::new(&p, false);
        let r = execute(&p, 1, &mut a);
        match expected {
            Some(reason) => {
                assert_eq!(r.payload.outcome, Outcome::Stopped { reason });
                assert_eq!(verify(&p, 1, &r, &a), Ok(Verification::NoAcceptedEvidence));
            }
            None => {
                assert!(matches!(r.payload.outcome, Outcome::Checked { .. }));
                assert_eq!(verify(&p, 1, &r, &a), Ok(Verification::AnswerChecked));
            }
        }
    }
}

#[test]
fn grammar_rejects_unsupported_and_ambiguous_input() {
    compile(EXAMPLE).unwrap();
    let bad = [
        EXAMPLE.replace("omega.c5.v1", "omega.c5.v2"),
        EXAMPLE.replace("version 1", "version -1"),
        EXAMPLE.replace("version 1", "version 18446744073709551616"),
        EXAMPLE.replace("case hidden_chord_demo", "case 1bad"),
        EXAMPLE.replace("outer 0 0 0 1", "outer 0 0 0 2"),
        EXAMPLE.replace("outer 0 0 0 1", "outer 0 0 0 1 0"),
        EXAMPLE.replace("editable e01 e32", "editable e01 e01"),
        EXAMPLE.replace("editable e01 e32", "editable e02"),
        EXAMPLE.replace("chord 3", "chord -1"),
        EXAMPLE.replace("chord 3", "chord 1.5"),
        EXAMPLE.replace("chord 3", "chord 1\nchord 2"),
        EXAMPLE.replace("chord 3", "mystery 3"),
        EXAMPLE.replace("chord 3", "chord 3 extra"),
        EXAMPLE.replace("}", ""),
        EXAMPLE.replace("budget 2", "budget +2"),
        EXAMPLE.replace("resolve cheapest", "resolve all"),
        EXAMPLE.replace("relation offers", "relation private"),
        format!("{EXAMPLE}\nhidden 1"),
        format!("{EXAMPLE}\nentity Agent {{}}"),
        format!("{EXAMPLE}λ"),
        " ".repeat(MAX_SOURCE_BYTES + 1),
        format!("{EXAMPLE}{}", "\n".repeat(65)),
        String::new(),
    ];
    for src in bad {
        assert!(compile(&src).is_err(), "accepted malformed source: {src}");
    }
    let a = compile(EXAMPLE).unwrap();
    let b = compile(&(EXAMPLE.to_owned() + "# different source bytes\n")).unwrap();
    assert_ne!(a.binding(1), b.binding(1));
}

#[test]
fn forged_and_stale_records_fail_even_after_resealing() {
    let p = compile(EXAMPLE).unwrap();
    let mut a = FixtureAuthority::new(&p, false);
    let original = execute(&p, 99, &mut a);
    let mut cases = Vec::new();
    macro_rules! altered {
        ($r:ident, $change:block) => {{
            let mut $r = original.payload.clone();
            $change;
            cases.push(Record::seal($r));
        }};
    }
    altered!(r, {
        r.schema.push('x');
    });
    altered!(r, {
        r.binding.contract_sha256.push('x');
    });
    altered!(r, {
        r.binding.source_sha256.push('x');
    });
    altered!(r, {
        r.binding.version += 1;
    });
    altered!(r, {
        r.binding.request_id += 1;
    });
    altered!(r, {
        r.binding.case_id.push('x');
    });
    altered!(r, {
        r.selected.as_mut().unwrap().price = 0;
    });
    altered!(r, {
        r.selected.as_mut().unwrap().instrument = Instrument::OuterParity;
    });
    altered!(r, {
        r.reading.as_mut().unwrap().value ^= true;
    });
    altered!(r, {
        r.reading.as_mut().unwrap().request.binding.request_id += 1;
    });
    altered!(r, {
        r.reading = None;
    });
    altered!(r, {
        r.work.read_count = 0;
    });
    altered!(r, {
        r.work.planner_candidates = 1;
    });
    altered!(r, {
        r.work.edit_price_reserved = 0;
    });
    altered!(r, {
        r.work.read_price_spent = 0;
    });
    altered!(r, {
        if let Outcome::Checked { certificate } = &mut r.outcome {
            certificate.edit_mask = 16;
        }
    });
    altered!(r, {
        if let Outcome::Checked { certificate } = &mut r.outcome {
            certificate.minimum_flips = 0;
        }
    });
    altered!(r, {
        if let Outcome::Checked { certificate } = &mut r.outcome {
            certificate.vertex_labels ^= 1;
        }
    });
    altered!(r, {
        r.outcome = Outcome::Stopped {
            reason: StopReason::EditBudget,
        };
    });
    altered!(r, {
        r.outcome = Outcome::Unresolved {
            reason: UnresolvedReason::MissingSeparatingInstrument,
        };
    });
    for r in &cases {
        assert!(verify(&p, 99, r, &a).is_err(), "accepted mutation: {r:?}");
    }
    assert_eq!(cases.len(), 20);
    let mut corrupt = original.clone();
    corrupt.sha256.push('x');
    assert!(verify(&p, 99, &corrupt, &a).is_err());
    assert!(verify(&p, 100, &original, &a).is_err());
    let changed = compile(&EXAMPLE.replace("version 1", "version 2")).unwrap();
    assert!(verify(&changed, 99, &original, &a).is_err());
    let empty_ledger = FixtureAuthority::new(&p, false);
    assert!(verify(&p, 99, &original, &empty_ledger).is_err());
    assert_eq!(
        verify(&p, 99, &original, &a),
        Ok(Verification::AnswerChecked)
    );
    assert_eq!(
        verify(&p, 99, &original, &a),
        Ok(Verification::AnswerChecked)
    );
}

#[test]
fn wire_schema_rejects_unknown_duplicate_and_out_of_range_fields() {
    let p = compile(EXAMPLE).unwrap();
    let r = execute(&p, 1, &mut FixtureAuthority::new(&p, false));
    let json = serde_json::to_value(&r).unwrap();
    for path in [
        vec![],
        vec!["payload"],
        vec!["payload", "binding"],
        vec!["payload", "selected"],
        vec!["payload", "reading"],
        vec!["payload", "reading", "request"],
        vec!["payload", "outcome"],
        vec!["payload", "outcome", "certificate"],
        vec!["payload", "work"],
    ] {
        let mut bad = json.clone();
        let mut item = &mut bad;
        for part in path {
            item = &mut item[part];
        }
        item.as_object_mut()
            .unwrap()
            .insert("hidden".into(), true.into());
        assert!(serde_json::from_value::<Record>(bad).is_err());
    }
    let text = serde_json::to_string(&r).unwrap();
    assert!(serde_json::from_str::<Record>(&text.replacen(
        "\"schema\":",
        "\"schema\":\"duplicate\",\"schema\":",
        1
    ))
    .is_err());
    let mut bad = json;
    bad["payload"]["outcome"]["certificate"]["edit_mask"] = 256.into();
    assert!(serde_json::from_value::<Record>(bad).is_err());
}

#[test]
fn authority_checks_context_offer_origin_and_single_issue() {
    let p = compile(EXAMPLE).unwrap();
    let mut a = FixtureAuthority::new(&p, false);
    let r = execute(&p, 1, &mut a);
    let req = r.payload.reading.unwrap().request;
    assert_eq!(a.observe(&req), Err(ObservationError::ReplayedRequest));
    let mut wrong = req.clone();
    wrong.binding.version += 1;
    assert_eq!(a.observe(&wrong), Err(ObservationError::ContextMismatch));
    wrong = req;
    wrong.binding.request_id += 1;
    wrong.offer.price += 1;
    assert_eq!(a.observe(&wrong), Err(ObservationError::OfferNotAdmitted));
    let repeated = execute(&p, 1, &mut a);
    assert_eq!(
        repeated.payload.outcome,
        Outcome::Refused {
            reason: ObservationError::ReplayedRequest
        }
    );
    assert_eq!(
        verify(&p, 1, &repeated, &a),
        Ok(Verification::NoAcceptedEvidence)
    );
    struct Unissued;
    impl ObservationAuthority for Unissued {
        fn observe(&mut self, request: &ReadRequest) -> Result<Reading, ObservationError> {
            Ok(Reading {
                request: request.clone(),
                value: false,
            })
        }
        fn evidence_is_issued(&self, _: &Reading) -> bool {
            false
        }
    }
    let forged = execute(&p, 2, &mut Unissued);
    assert_eq!(
        forged.payload.outcome,
        Outcome::Refused {
            reason: ObservationError::InvalidReading
        }
    );
}

#[test]
#[ignore = "requires pinned lake/Lean; the required autop_s1 gate enables this"]
fn lean_census_agrees_with_independent_oracle_and_reads_including_zero_prices() {
    let repo = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(4)
        .unwrap();
    let build = std::process::Command::new("lake")
        .args(["build", "AutoPHiddenChordCensus"])
        .current_dir(repo)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "scoped Lean build failed:\n{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let output = std::process::Command::new("lake")
        .args(["env", "lean", "--run", "fm/lean/ProofChecks/AutoP/AutoPHiddenChordCensus.lean"])
        .current_dir(repo)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    let mut lines = text.lines();
    for word in 0..32 {
        for mask in 0..32 {
            assert_eq!(
                lines.next(),
                Some(format!("C {word} {mask} {}", oracle(word, mask).1).as_str())
            );
        }
    }
    for outer in 0..16 {
        for (i, instrument) in [
            Instrument::Chord,
            Instrument::LeftFace,
            Instrument::RightFace,
        ]
        .into_iter()
        .enumerate()
        {
            for chord in 0..2 {
                let bits = std::array::from_fn(|e| outer & (1 << e) != 0);
                assert_eq!(
                    lines.next(),
                    Some(
                        format!(
                            "R {outer} {i} {chord} {}",
                            u8::from(instrument.read(bits, chord == 1))
                        )
                        .as_str()
                    )
                );
            }
        }
    }
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                assert_eq!(
                    lines.next(),
                    Some(format!("P {a} {b} {c} {}", a.min(b).min(c)).as_str())
                );
            }
        }
    }
    assert_eq!(lines.next(), None);
    println!("Lean agrees: 1024 minimum-edit sets, 96 readings, 64 price triples including zero");
}
