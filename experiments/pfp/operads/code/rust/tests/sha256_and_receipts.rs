use pfp_operads::colours::{Colour, Terms};
use pfp_operads::json::parse_json;
use pfp_operads::receipt::{sha256_hex, DeliberationReceipt, AUTHORITY_EFFECT_NONE};

#[test]
fn nist_fips_180_4_sha256_test_vectors() {
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    let thousand_a = "a".repeat(1000);
    assert_eq!(
        sha256_hex(thousand_a.as_bytes()),
        "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"
    );
}

#[test]
fn canonical_json_is_sorted_compact_and_roundtrips() {
    let parsed = parse_json(r#" { "z": [1, -2, true, null, "hi\n"], "a": { "b": 2, "a": 1 } } "#)
        .unwrap();
    let canonical = parsed.to_canonical_json_ascii();
    assert_eq!(
        canonical,
        r#"{"a":{"a":1,"b":2},"z":[1,-2,true,null,"hi\n"]}"#
    );
    assert_eq!(parse_json(&canonical).unwrap(), parsed);

    // U+007F must escape as \u007f to match Python json.dumps(..., ensure_ascii=True).
    let del_val = pfp_operads::json::JsonValue::Str("\x7f".to_string());
    let del_json = del_val.to_canonical_json_ascii();
    assert_eq!(del_json, r#""\u007f""#);
    assert_eq!(parse_json(&del_json).unwrap(), del_val);
}

#[test]
fn deliberation_receipt_is_deterministic_and_non_authoritative() {
    let r1 = DeliberationReceipt::new(
        "rcpt-001",
        vec!["op_a".to_string(), "op_b".to_string()],
        vec![Colour::Code, Colour::State],
        Colour::Receipt,
        sha256_hex(b"input"),
        sha256_hex(b"inventory"),
        sha256_hex(b"tree"),
        "OK",
        None,
        Terms::holds_only(["term_b", "term_a"]),
        AUTHORITY_EFFECT_NONE,
    )
    .unwrap();
    let r2 = DeliberationReceipt::new(
        "rcpt-001",
        vec!["op_a".to_string(), "op_b".to_string()],
        vec![Colour::Code, Colour::State],
        Colour::Receipt,
        sha256_hex(b"input"),
        sha256_hex(b"inventory"),
        sha256_hex(b"tree"),
        "OK",
        None,
        Terms::holds_only(["term_a", "term_b"]),
        AUTHORITY_EFFECT_NONE,
    )
    .unwrap();

    assert_eq!(r1.authority_effect, "None");
    assert_eq!(r1.digest_sha256, r2.digest_sha256);
    assert_eq!(r1.canonical_payload, r2.canonical_payload);
    assert_eq!(r1.to_canonical_json(), r2.to_canonical_json());
    r1.verify().unwrap();
}
