//! Seat cover: typed seat sections, gluing verdicts, receipts.
//! AuthorityEffect: None. These tests exercise a pure function. No provider is called.
use omega_woland::seat_cover::{
    glue_seat_replies, replay_seat_gluing, AmbiguityWitness, NoGlueCertificate, SeatCoverDeclaration,
    SeatGluing, SeatGluingReceipt, SeatReply, SeatValues, SectionKind, SEAT_REFUSAL_CODES,
};
use std::collections::BTreeMap;

trait RawEdit {
    fn replace_suffix_for_test(&self, suffix: &str) -> Vec<u8>;
    fn replace_all_for_test(&self, from: &str, to: &str) -> Vec<u8>;
}

impl RawEdit for Vec<u8> {
    fn replace_suffix_for_test(&self, suffix: &str) -> Vec<u8> {
        let mut out = self.clone();
        if out.last() == Some(&b'}') {
            out.pop();
        }
        out.extend_from_slice(suffix.as_bytes());
        out
    }

    fn replace_all_for_test(&self, from: &str, to: &str) -> Vec<u8> {
        String::from_utf8_lossy(self).replace(from, to).into_bytes()
    }
}

fn triangle() -> SeatCoverDeclaration {
    SeatCoverDeclaration::gauge(
        &["a", "b", "c"],
        &[("s1", &["a", "b"]), ("s2", &["b", "c"]), ("s3", &["a", "c"])],
    )
    .unwrap()
}

fn reply(seat: &str, kind: &str, values: &str) -> Vec<u8> {
    format!(
        r#"{{"schema_version":"omega.woland.seat-reply.v1","seat_id":"{seat}","kind":"{kind}","values":{values},"authority_effect":"None"}}"#
    )
    .into_bytes()
}

fn verdicts() -> SeatCoverDeclaration {
    SeatCoverDeclaration::function(
        &["x", "y", "z"],
        &[("s1", &["x", "y"]), ("s2", &["y", "z"]), ("s3", &["x", "z"])],
        &["ACCEPT", "REJECT", "OPEN"],
    )
    .unwrap()
}

fn table(rows: &[(&str, &str)]) -> String {
    let body: Vec<String> = rows
        .iter()
        .map(|(point, value)| format!(r#"{{"point":"{point}","value":"{value}"}}"#))
        .collect();
    format!("[{}]", body.join(","))
}

fn parse_all(decl: &SeatCoverDeclaration, kind: &str, rows: &[(&str, String)]) -> Vec<SeatReply> {
    rows.iter()
        .map(|(seat, values)| SeatReply::parse(&reply(seat, kind, values), decl).unwrap())
        .collect()
}

fn bits(rows: &[(&str, u8)]) -> String {
    let body: Vec<String> = rows
        .iter()
        .map(|(point, value)| format!(r#"{{"point":"{point}","value":{value}}}"#))
        .collect();
    format!("[{}]", body.join(","))
}

fn triangle_replies(s3_c: u8) -> Vec<SeatReply> {
    parse_all(
        &triangle(),
        "GAUGE_F2",
        &[
            ("s1", bits(&[("a", 0), ("b", 0)])),
            ("s2", bits(&[("b", 0), ("c", 0)])),
            ("s3", bits(&[("a", 0), ("c", s3_c)])),
        ],
    )
}

#[test]
fn gauge_values_are_exactly_the_integers_zero_and_one() {
    let decl = triangle();
    for bad in [
        r#"[{"point":"a","value":true},{"point":"b","value":0}]"#,
        r#"[{"point":"a","value":"1"},{"point":"b","value":0}]"#,
        r#"[{"point":"a","value":1.0},{"point":"b","value":0}]"#,
        r#"[{"point":"a","value":2},{"point":"b","value":0}]"#,
        r#"[{"point":"a","value":-0},{"point":"b","value":0}]"#,
    ] {
        let err = SeatReply::parse(&reply("s1", "GAUGE_F2", bad), &decl).unwrap_err();
        assert_eq!(
            (err.code.as_str(), err.locus.as_str()),
            ("SEAT_REPLY_VALUE_NOT_BIT", "omega_woland::seat_cover"),
            "{bad}"
        );
    }
}

#[test]
fn each_malformed_reply_gets_its_one_named_refusal() {
    let decl = triangle();
    let ok = r#"[{"point":"a","value":0},{"point":"b","value":1}]"#;
    let cases: Vec<(Vec<u8>, &str)> = vec![
        (b"not json".to_vec(), "SEAT_REPLY_NOT_JSON"),
        (br#"{"seat_id":"s1","seat_id":"s1"}"#.to_vec(), "SEAT_REPLY_NOT_JSON"),
        (
            reply("s1", "GAUGE_F2", ok).replace_suffix_for_test(r#","extra":1}"#),
            "SEAT_REPLY_SHAPE",
        ),
        (
            reply("s1", "GAUGE_F2", ok).replace_all_for_test("seat-reply.v1", "seat-reply.v2"),
            "SEAT_REPLY_SCHEMA_VERSION",
        ),
        (
            reply("s1", "GAUGE_F2", ok).replace_all_for_test(r#""None""#, r#""Grant""#),
            "SEAT_REPLY_AUTHORITY",
        ),
        (
            reply("s1", "FUNCTION", r#"[{"point":"a","value":"0"},{"point":"b","value":"1"}]"#),
            "SEAT_REPLY_KIND_MISMATCH",
        ),
        (reply("s9", "GAUGE_F2", ok), "SEAT_UNKNOWN"),
        (
            reply("s1", "GAUGE_F2", r#"[{"point":"a","value":0},{"point":"c","value":1}]"#),
            "SEAT_REPLY_POINT_OUTSIDE_CONTEXT",
        ),
        (
            reply("s1", "GAUGE_F2", r#"[{"point":"a","value":0}]"#),
            "SEAT_REPLY_POINT_MISSING",
        ),
        (
            reply(
                "s1",
                "GAUGE_F2",
                r#"[{"point":"a","value":0},{"point":"a","value":0},{"point":"b","value":1}]"#,
            ),
            "SEAT_REPLY_DUPLICATE_POINT",
        ),
        (vec![b' '; 65_537], "SEAT_REPLY_NOT_JSON"),
    ];
    let got: Vec<(String, &str)> = cases
        .iter()
        .map(|(raw, want)| (SeatReply::parse(raw, &decl).unwrap_err().code, *want))
        .collect();
    let wrong: Vec<_> = got.iter().filter(|(code, want)| code != want).collect();
    assert_eq!(wrong, Vec::<&(String, &str)>::new());
}

#[test]
fn a_function_value_outside_the_alphabet_is_refused_not_mapped() {
    let decl = SeatCoverDeclaration::function(
        &["x"],
        &[("s1", &["x"])],
        &["ACCEPT", "REJECT", "OPEN"],
    )
    .unwrap();
    for bad in [
        r#"[{"point":"x","value":"accept"}]"#,
        r#"[{"point":"x","value":"ACCEPTED"}]"#,
        r#"[{"point":"x","value":1}]"#,
    ] {
        let err = SeatReply::parse(&reply("s1", "FUNCTION", bad), &decl).unwrap_err();
        assert_eq!(err.code, "SEAT_REPLY_VALUE_OUTSIDE_ALPHABET", "{bad}");
    }
}

#[test]
fn declarations_are_checked_before_any_reply() {
    let empty = SeatCoverDeclaration::gauge(&["a"], &[("s1", &[])]).unwrap_err();
    let outside = SeatCoverDeclaration::gauge(&["a"], &[("s1", &["z"])]).unwrap_err();
    let twice = SeatCoverDeclaration::gauge(&["a"], &[("s1", &["a"]), ("s1", &["a"])]).unwrap_err();
    assert_eq!(
        [empty.code, outside.code, twice.code],
        [
            "SEAT_COVER_EMPTY_CONTEXT",
            "SEAT_COVER_DECLARATION_INVALID",
            "SEAT_COVER_DECLARATION_INVALID"
        ]
    );
}

#[test]
fn the_refusal_set_is_closed() {
    assert_eq!(
        SEAT_REFUSAL_CODES,
        [
            "SEAT_REPLY_NOT_JSON",
            "SEAT_REPLY_SHAPE",
            "SEAT_REPLY_SCHEMA_VERSION",
            "SEAT_REPLY_AUTHORITY",
            "SEAT_REPLY_KIND_MISMATCH",
            "SEAT_REPLY_VALUE_NOT_BIT",
            "SEAT_REPLY_VALUE_OUTSIDE_ALPHABET",
            "SEAT_REPLY_DUPLICATE_POINT",
            "SEAT_REPLY_POINT_OUTSIDE_CONTEXT",
            "SEAT_REPLY_POINT_MISSING",
            "SEAT_UNKNOWN",
            "SEAT_DUPLICATE_REPLY",
            "SEAT_REPLY_MISSING",
            "SEAT_COVER_EMPTY_CONTEXT",
            "SEAT_COVER_DECLARATION_INVALID",
            "SEAT_COVER_TOO_LARGE",
            "SEAT_COVER_KERNEL_INCONSISTENT",
            "SEAT_GLUING_REPLAY_MISMATCH",
        ]
    );
}

#[test]
fn pairwise_compatible_verdict_tables_glue_to_the_one_global_table() {
    let decl = verdicts();
    let rs = parse_all(
        &decl,
        "FUNCTION",
        &[
            ("s1", table(&[("x", "ACCEPT"), ("y", "OPEN")])),
            ("s2", table(&[("y", "OPEN"), ("z", "REJECT")])),
            ("s3", table(&[("x", "ACCEPT"), ("z", "REJECT")])),
        ],
    );
    let want: BTreeMap<String, String> = [("x", "ACCEPT"), ("y", "OPEN"), ("z", "REJECT")]
        .iter()
        .map(|(point, value)| (point.to_string(), value.to_string()))
        .collect();
    assert_eq!(
        glue_seat_replies(&decl, &rs).unwrap().verdict(),
        &SeatGluing::Glue {
            global: SeatValues::Function(want)
        }
    );
}

#[test]
fn one_disagreeing_overlap_point_is_the_whole_obstruction_for_tables() {
    let decl = verdicts();
    let rs = parse_all(
        &decl,
        "FUNCTION",
        &[
            ("s1", table(&[("x", "ACCEPT"), ("y", "OPEN")])),
            ("s2", table(&[("y", "REJECT"), ("z", "REJECT")])),
            ("s3", table(&[("x", "ACCEPT"), ("z", "REJECT")])),
        ],
    );
    assert_eq!(
        glue_seat_replies(&decl, &rs).unwrap().verdict(),
        &SeatGluing::NoGlue(NoGlueCertificate::ConflictingOverlap {
            left: "s1".into(),
            right: "s2".into(),
            point: "y".into(),
            left_value: "OPEN".into(),
            right_value: "REJECT".into(),
        })
    );
}

#[test]
fn a_target_point_no_seat_covers_is_ambiguous_not_glued() {
    let decl = SeatCoverDeclaration::function(
        &["x", "y", "w"],
        &[("s1", &["x", "y"])],
        &["ACCEPT", "REJECT"],
    )
    .unwrap();
    let rs = parse_all(
        &decl,
        "FUNCTION",
        &[("s1", table(&[("x", "ACCEPT"), ("y", "REJECT")]))],
    );
    let SeatGluing::Ambiguous { witness, .. } =
        glue_seat_replies(&decl, &rs).unwrap().verdict().clone()
    else {
        panic!("not Ambiguous")
    };
    assert_eq!(witness, AmbiguityWitness::UncoveredPoints(vec!["w".into()]));
}

#[test]
fn missing_and_repeated_seat_replies_are_refused() {
    let decl = verdicts();
    let one = parse_all(
        &decl,
        "FUNCTION",
        &[("s1", table(&[("x", "ACCEPT"), ("y", "OPEN")]))],
    );
    assert_eq!(
        glue_seat_replies(&decl, &one).unwrap_err().code,
        "SEAT_REPLY_MISSING"
    );
    let twice = [one.clone(), one].concat();
    assert_eq!(
        glue_seat_replies(&decl, &twice).unwrap_err().code,
        "SEAT_DUPLICATE_REPLY"
    );
}

#[test]
fn untwisted_triangle_glues() {
    let global: BTreeMap<String, bool> = [("a", false), ("b", false), ("c", false)]
        .iter()
        .map(|(point, value)| (point.to_string(), *value))
        .collect();
    assert_eq!(
        glue_seat_replies(&triangle(), &triangle_replies(0))
            .unwrap()
            .verdict(),
        &SeatGluing::Glue {
            global: SeatValues::GaugeF2(global)
        }
    );
}

#[test]
fn identical_rendered_maps_keep_their_kind() {
    let function = SeatCoverDeclaration::function(
        &["a", "b"],
        &[("s1", &["a", "b"])],
        &["0", "1"],
    )
    .unwrap();
    let gauge = SeatCoverDeclaration::gauge(&["a", "b"], &[("s1", &["a", "b"])]).unwrap();
    let function_receipt = glue_seat_replies(
        &function,
        &parse_all(
            &function,
            "FUNCTION",
            &[("s1", table(&[("a", "0"), ("b", "1")]))],
        ),
    )
    .unwrap();
    let gauge_receipt = glue_seat_replies(
        &gauge,
        &parse_all(&gauge, "GAUGE_F2", &[("s1", bits(&[("a", 0), ("b", 1)]))]) ,
    )
    .unwrap();
    let function_map: BTreeMap<String, String> = [("a", "0"), ("b", "1")]
        .iter()
        .map(|(point, value)| (point.to_string(), value.to_string()))
        .collect();
    let gauge_map: BTreeMap<String, bool> = [("a", false), ("b", true)]
        .iter()
        .map(|(point, value)| (point.to_string(), *value))
        .collect();
    assert_eq!(
        (function_receipt.verdict(), function_receipt.verdict().kind()),
        (
            &SeatGluing::Glue {
                global: SeatValues::Function(function_map)
            },
            SectionKind::Function
        )
    );
    assert_eq!(
        (gauge_receipt.verdict(), gauge_receipt.verdict().kind()),
        (
            &SeatGluing::Glue {
                global: SeatValues::GaugeF2(gauge_map)
            },
            SectionKind::GaugeF2
        )
    );
    let back = |receipt: &SeatGluingReceipt| {
        SeatGluingReceipt::from_json(receipt.to_json().unwrap().as_bytes())
            .unwrap()
            .verdict()
            .clone()
    };
    assert_eq!(
        (back(&function_receipt), back(&gauge_receipt)),
        (
            function_receipt.verdict().clone(),
            gauge_receipt.verdict().clone()
        )
    );
}

#[test]
fn twisted_triangle_is_pairwise_solvable_and_has_no_global_section() {
    let decl = triangle();
    let rs = triangle_replies(1);
    for (i, j) in [(0, 1), (1, 2), (0, 2)] {
        let ids = [rs[i].seat_id.as_str(), rs[j].seat_id.as_str()];
        let pair = SeatCoverDeclaration::gauge(&["a", "b", "c"], &decl.contexts_for_test(&ids)).unwrap();
        assert!(
            matches!(
                glue_seat_replies(&pair, &[rs[i].clone(), rs[j].clone()])
                    .unwrap()
                    .verdict(),
                SeatGluing::Glue { .. } | SeatGluing::Ambiguous { .. }
            ),
            "{ids:?}"
        );
    }
    assert_eq!(
        glue_seat_replies(&decl, &rs).unwrap().verdict(),
        &SeatGluing::NoGlue(NoGlueCertificate::OddCycle {
            nerve_edges: vec![
                ("s1".into(), "s2".into()),
                ("s1".into(), "s3".into()),
                ("s2".into(), "s3".into())
            ],
            overlap_difference: vec![0, 0, 1],
            even_subgraph: vec![1, 1, 1],
        })
    );
}

#[test]
fn a_non_constant_overlap_difference_is_a_conflict_no_gauge_repairs() {
    let decl = SeatCoverDeclaration::gauge(
        &["a", "b"],
        &[("s1", &["a", "b"]), ("s2", &["a", "b"])],
    )
    .unwrap();
    let rs = parse_all(
        &decl,
        "GAUGE_F2",
        &[
            ("s1", bits(&[("a", 0), ("b", 0)])),
            ("s2", bits(&[("a", 0), ("b", 1)])),
        ],
    );
    assert_eq!(
        glue_seat_replies(&decl, &rs).unwrap().verdict(),
        &SeatGluing::NoGlue(NoGlueCertificate::NonConstantGaugeOverlap {
            left: "s1".into(),
            right: "s2".into(),
            same_at: "a".into(),
            differs_at: "b".into(),
        })
    );
}

#[test]
fn a_disconnected_nerve_is_ambiguous_with_its_component_count() {
    let decl = SeatCoverDeclaration::gauge(
        &["a", "b", "c", "d"],
        &[("s1", &["a", "b"]), ("s2", &["c", "d"])],
    )
    .unwrap();
    let rs = parse_all(
        &decl,
        "GAUGE_F2",
        &[
            ("s1", bits(&[("a", 0), ("b", 1)])),
            ("s2", bits(&[("c", 1), ("d", 1)])),
        ],
    );
    let SeatGluing::Ambiguous { witness, .. } =
        glue_seat_replies(&decl, &rs).unwrap().verdict().clone()
    else {
        panic!("not Ambiguous")
    };
    assert_eq!(witness, AmbiguityWitness::DisconnectedNerve { components: 2 });
}

#[test]
fn every_triangle_cover_agrees_with_the_independent_gauge_board() {
    let mut disagreements = Vec::new();
    for mask in 0u8..64 {
        let bit = |k: u8| (mask >> k) & 1;
        let rs = parse_all(
            &triangle(),
            "GAUGE_F2",
            &[
                ("s1", bits(&[("a", bit(0)), ("b", bit(1))])),
                ("s2", bits(&[("b", bit(2)), ("c", bit(3))])),
                ("s3", bits(&[("a", bit(4)), ("c", bit(5))])),
            ],
        );
        let ours = glue_seat_replies(&triangle(), &rs).unwrap().verdict().clone();
        let board = omega_woland::seat_cover::independent_gauge_verdict_for_test(&triangle(), &rs).unwrap();
        let agree = matches!(
            (&ours, board.token()),
            (SeatGluing::Glue { .. }, "GAUGE_EXACT")
                | (SeatGluing::NoGlue(NoGlueCertificate::OddCycle { .. }), "GLOBAL_H1_OBSTRUCTION")
        );
        if !agree {
            disagreements.push((mask, format!("{ours:?}"), board.token()));
        }
    }
    assert_eq!(disagreements, Vec::<(u8, String, &str)>::new());
}

#[test]
fn every_odd_cycle_certificate_replays_as_an_even_subgraph_with_odd_pairing() {
    for mask in 0u8..64 {
        let bit = |k: u8| (mask >> k) & 1;
        let rs = parse_all(
            &triangle(),
            "GAUGE_F2",
            &[
                ("s1", bits(&[("a", bit(0)), ("b", bit(1))])),
                ("s2", bits(&[("b", bit(2)), ("c", bit(3))])),
                ("s3", bits(&[("a", bit(4)), ("c", bit(5))])),
            ],
        );
        if let SeatGluing::NoGlue(NoGlueCertificate::OddCycle {
            nerve_edges,
            overlap_difference,
            even_subgraph,
        }) = glue_seat_replies(&triangle(), &rs).unwrap().verdict()
        {
            let mut degree: BTreeMap<&str, u8> = BTreeMap::new();
            for ((left, right), z) in nerve_edges.iter().zip(even_subgraph) {
                if *z == 1 {
                    *degree.entry(left).or_default() ^= 1;
                    *degree.entry(right).or_default() ^= 1;
                }
            }
            let pairing = overlap_difference
                .iter()
                .zip(even_subgraph)
                .fold(0, |acc, (coefficient, z)| acc ^ (coefficient & z));
            assert_eq!(
                (degree.values().all(|d| *d == 0), pairing),
                (true, 1),
                "mask {mask}"
            );
        }
    }
}

#[test]
fn a_nerve_over_the_edge_budget_is_refused_before_any_solve() {
    let seats: Vec<String> = (0..92).map(|n| format!("s{n}")).collect();
    let point = ["p"];
    let contexts: Vec<(&str, &[&str])> = seats.iter().map(|seat| (seat.as_str(), point.as_slice())).collect();
    let err = SeatCoverDeclaration::gauge(&["p"], &contexts).unwrap_err();
    assert_eq!(err.code, "SEAT_COVER_TOO_LARGE");
}

#[test]
fn the_receipt_binds_inputs_and_states_no_authority() {
    let receipt = glue_seat_replies(&triangle(), &triangle_replies(1)).unwrap();
    let json: serde_json::Value = serde_json::from_str(&receipt.to_json().unwrap()).unwrap();
    assert_eq!(json["schema_version"], "omega.woland.seat-cover-gluing.v1");
    assert_eq!(json["authority_effect"], "None");
    assert_eq!(json["verdict"]["kind"], "NO_GLUE");
    assert_eq!(
        json["reply_sha256"].as_object().unwrap().keys().collect::<Vec<_>>(),
        ["s1", "s2", "s3"]
    );
    assert!(json["declaration_sha256"].as_str().unwrap().starts_with("sha256:"));
    fn non_integers(value: &serde_json::Value, out: &mut Vec<String>) {
        match value {
            serde_json::Value::Number(number) if !number.is_u64() => out.push(number.to_string()),
            serde_json::Value::Array(items) => items.iter().for_each(|item| non_integers(item, out)),
            serde_json::Value::Object(map) => map.values().for_each(|item| non_integers(item, out)),
            _ => {}
        }
    }
    let mut bad = Vec::new();
    non_integers(&json, &mut bad);
    assert_eq!(bad, Vec::<String>::new(), "every number in the receipt is a non-negative integer");
}

#[test]
fn replay_accepts_the_receipt_it_was_given() {
    for twist in [0, 1] {
        let rs = triangle_replies(twist);
        let receipt = glue_seat_replies(&triangle(), &rs).unwrap();
        assert_eq!(replay_seat_gluing(&triangle(), &rs, &receipt), Ok(()));
    }
}

#[test]
fn replay_rejects_each_tampered_receipt() {
    let rs = triangle_replies(1);
    let good = glue_seat_replies(&triangle(), &rs).unwrap().to_json().unwrap();
    let tampered = [
        good.replace(r#""even_subgraph":[1,1,1]"#, r#""even_subgraph":[1,1,0]"#),
        good.replace(r#""overlap_difference":[0,0,1]"#, r#""overlap_difference":[0,0,0]"#),
        good.replace(r#""kind":"NO_GLUE""#, r#""kind":"GLUE""#),
        good.replacen("sha256:", "sha256:0", 1),
    ];
    let codes: Vec<String> = tampered
        .iter()
        .map(|tamper| {
            assert_ne!(tamper, &good, "the tamper did not apply");
            match omega_woland::seat_cover::SeatGluingReceipt::from_json(tamper.as_bytes()) {
                Ok(receipt) => replay_seat_gluing(&triangle(), &rs, &receipt).unwrap_err().code,
                Err(error) => error.code,
            }
        })
        .collect();
    assert_eq!(codes, vec!["SEAT_GLUING_REPLAY_MISMATCH"; 4]);
}

#[test]
fn the_bench_bridge_constructor_matches_the_parser() {
    let decl = triangle();
    let from_bytes = SeatReply::parse(&reply("s1", "GAUGE_F2", &bits(&[("a", 0), ("b", 1)])), &decl).unwrap();
    let map: BTreeMap<String, u8> = [("a".to_string(), 0u8), ("b".to_string(), 1u8)].into();
    assert_eq!(SeatReply::gauge("s1", &map, &decl).unwrap(), from_bytes);
    let bad: BTreeMap<String, u8> = [("a".to_string(), 0u8), ("b".to_string(), 2u8)].into();
    assert_eq!(
        SeatReply::gauge("s1", &bad, &decl).unwrap_err().code,
        "SEAT_REPLY_VALUE_NOT_BIT"
    );
}
