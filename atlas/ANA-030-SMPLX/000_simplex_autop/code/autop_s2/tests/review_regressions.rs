use omega_autop_s2::{self as s2, Invocation, Receipt, Verification};

#[test]
fn ordinary_receipts_round_trip_through_the_public_parser() {
    let source = "profile omega.finite.v1 record R {n:Nat64} fn f()->Option<Relation<R>> = some(set<R>[R{n:2},R{n:1}]);";
    let module = s2::compile(source).unwrap();
    let inv = Invocation::new("f", "{}", 7);
    let receipt = s2::invoke(&module, inv, None).unwrap();
    let saved = receipt.to_json().unwrap();
    let decoded = Receipt::parse(&saved).unwrap();
    assert_eq!(
        s2::verify(&module, inv, &decoded, None).unwrap(),
        Verification::EvaluationReplayed
    );
}

#[test]
fn outcome_decoder_preserves_raw_bytes_and_rejects_mixed_or_duplicate_fields() {
    let source = "profile omega.finite.v1 fn f()->Nat64 = 2;";
    let module = s2::compile(source).unwrap();
    let inv = Invocation::new("f", "{}", 7);
    let receipt = s2::invoke(&module, inv, None).unwrap();
    let wire = receipt.to_json().unwrap();
    let fields = "\"kind\":\"Evaluated\",\"value\":2";
    assert!(wire.contains(fields));
    let reordered = wire.replace(fields, "\"value\":2,\"kind\":\"Evaluated\"");
    assert_eq!(
        s2::verify(&module, inv, &Receipt::parse(&reordered).unwrap(), None).unwrap(),
        Verification::EvaluationReplayed
    );
    for replacement in [
        "\"kind\":\"Evaluated\",\"kind\":\"Evaluated\",\"value\":2",
        "\"kind\":\"Evaluated\",\"value\":2,\"value\":2",
        "\"kind\":\"Evaluated\",\"value\":2,\"extra\":null",
        "\"kind\":\"Evaluated\",\"value\":2,\"lowered_source\":\"\"",
        "\"kind\":\"C5\",\"value\":null,\"lowered_source\":\"\"",
        "\"value\":2",
        "\"kind\":\"Evaluated\"",
    ] {
        assert!(
            Receipt::parse(&wire.replace(fields, replacement)).is_err(),
            "accepted {replacement}"
        );
    }
    let mut body = receipt.body.clone();
    body.outcome = s2::RunOutcome::Evaluated {
        value: serde_json::value::RawValue::from_string("3".into()).unwrap(),
    };
    let forged = Receipt::seal(body).unwrap();
    assert!(s2::verify(
        &module,
        inv,
        &Receipt::parse(&forged.to_json().unwrap()).unwrap(),
        None
    )
    .is_err());
    let decoded: s2::RunOutcome =
        serde_json::from_str("{\"value\":{\"y\": 2, \"x\":1},\"kind\":\"Evaluated\"}").unwrap();
    let s2::RunOutcome::Evaluated { value } = decoded else {
        unreachable!()
    };
    assert_eq!(value.get(), "{\"y\": 2, \"x\":1}");
}

#[test]
fn inferred_shared_record_types_cannot_bypass_schema_limits() {
    // Eight-way sharing grows an inferred schema from 9 to 299,593 nodes in
    // six short bindings. It fits the syntax/token limits and is never returned.
    for (width, depth) in [(8, 6), (16, 12)] {
        let mut source = "profile omega.finite.v1 fn f()->Nat64 = ".to_string();
        let mut previous = "0".to_string();
        for i in 0..depth {
            let fields = (0..width)
                .map(|j| format!("f{j}:{previous}"))
                .collect::<Vec<_>>()
                .join(",");
            source.push_str(&format!("let v{i} = {{{fields}}} in "));
            previous = format!("v{i}");
        }
        source.push_str("0;");
        let error = match s2::compile(&source) {
            Ok(_) => panic!("accepted an oversized inferred schema"),
            Err(error) => error,
        };
        assert!(
            error.reason.contains("schema limit") || error.reason.contains("fuel exhausted"),
            "{error:?}"
        );
        assert!(error.work.steps > 0 && error.work.steps <= s2::MAX_STEPS);
    }
}
