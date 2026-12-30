use serde_json::{json, Value};
use sg::infrastructure::{handle, MAX_REQUEST_BYTES};

fn call(v: Value) -> Value {
    handle(v.to_string().as_bytes())
}
fn problem() -> Value {
    json!({"schema":"sg.problem/v1","problem_id":"p","vertices":["a","b"],
           "edges":[{"u":"a","v":"b","weight":"1"}],"claims":["2"]})
}

#[test]
fn preview_then_submit_round_trips() {
    let preview = call(json!({"command":"preview","problem":problem(),"log":[],
        "move":{"op":"cut","section":["0","2"]},"proposer_id":"x"}));
    let proposal = preview["result"]["proposal"].clone();
    let out = call(json!({"command":"replay","problem":problem(),"log":[proposal]}));
    assert_eq!(out["result"]["state"]["status"], "SOLVED");
    assert_eq!(out["result"]["verdicts"][0]["accepted"], true);
    let refused = call(json!({"command":"preview","problem":problem(),"log":[],
        "move":{"op":"verify_zero"},"proposer_id":"x"}));
    assert_eq!(refused["result"]["proposal"], Value::Null);
    assert_eq!(refused["result"]["refusal"]["code"], "NONZERO_OBSTRUCTION");
}

#[test]
fn every_command_answers() {
    assert_eq!(call(json!({"command":"capabilities"}))["result"]["authority_effect"], "None");
    assert!(call(json!({"command":"schema"}))["result"]["proposal"]["properties"]["move"].is_object());
    assert_eq!(call(json!({"command":"validate_problem","problem":problem()}))["result"]["state"]["defect"], "2");
    assert!(call(json!({"command":"prompt","problem":problem(),"log":[]}))["result"]["text"]
        .as_str()
        .unwrap()
        .contains("claim 2"));
    let done = call(json!({"command":"complete","problem":problem(),"log":[]}))["result"].clone();
    assert_eq!((done["outcome"].as_str(), done["max_steps"].as_u64()), (Some("FOUND"), Some(100_000)));
    let short = call(json!({"command":"complete","problem":problem(),"log":[],"max_steps":0}))["result"].clone();
    assert_eq!(
        (short["outcome"].as_str(), short["proposals"].as_array().unwrap().len()),
        (Some("SEARCH_EXHAUSTED"), 0)
    );
    let rules = json!([{"name":"r","lhs":"a","rhs":"b"}]);
    assert_eq!(
        call(json!({"command":"rewrite_replay","rules":rules,"source":"a","steps":[{"rule":"r","position":0}]}))
            ["result"]["trace"],
        json!(["a", "b"])
    );
    assert_eq!(call(json!({"command":"rewrite_reach","rules":rules,"source":"a"}))["result"]["closed"], true);
}

#[test]
fn malformed_requests_are_errors_not_verdicts() {
    let bad: &[&[u8]] = &[
        b"",
        b"[]",
        b"{\"command\":\"nope\"}",
        b"{\"command\":\"capabilities\",\"x\":1}",
        b"{\"command\":\"capabilities\",\"command\":\"schema\"}",
        b"\xef\xbb\xbf{\"command\":\"capabilities\"}",
    ];
    for raw in bad {
        let out = handle(raw);
        assert_eq!(out["ok"], false, "{out}");
        assert!(!out["error"].as_str().unwrap().is_empty());
    }
    // Unknown fields are refused inside moves too, including fieldless ones.
    for action in [
        json!({"op":"verify_zero","x":1}),
        json!({"op":"cut","section":["0","0"],"x":1}),
        json!({"op":"cut","section":[0,0]}),
    ] {
        let out = call(json!({"command":"preview","problem":problem(),"log":[],"move":action,"proposer_id":"x"}));
        assert_eq!(out["ok"], false, "{out}");
    }
    let huge = vec![b' '; MAX_REQUEST_BYTES + 1];
    assert!(handle(&huge)["error"].as_str().unwrap().contains("exceeds"));
}

#[test]
fn strict_parser_boundaries_and_literals() {
    use sg::infrastructure::strict_json::parse_with_limit;
    assert_eq!(MAX_REQUEST_BYTES, 4_194_304);
    let raw = br#"[null,true,false,1,"a",{}]"#;
    assert_eq!(parse_with_limit(raw, raw.len()).unwrap(), json!([null, true, false, 1, "a", {}]));
    assert_eq!(
        parse_with_limit(raw, raw.len() - 1).unwrap_err(),
        format!("JSON input exceeds {} bytes", raw.len() - 1)
    );
    assert_eq!(parse_with_limit(br#"{"a":1,"a":2}"#, 99).unwrap_err(), "duplicate JSON key: a");
    let syntax = parse_with_limit(b"{", 99).unwrap_err();
    assert!(syntax.contains("EOF"), "{syntax}");
    assert!(parse_with_limit(br#"{"a":1}x"#, 99).is_err());
    let wrong = parse_with_limit(b"{1:2}", 99).unwrap_err();
    assert!(wrong.contains("key must be a string"), "{wrong}");
}

#[test]
fn rat_schema_is_a_named_string() {
    let schema = call(json!({"command":"schema"}))["result"].clone();
    assert_eq!(schema["problem"]["definitions"]["Rat"]["type"], "string");
    assert_eq!(schema["problem"]["definitions"]["Rat"]["maxLength"], 8300);
}

#[test]
fn the_binary_reads_one_request_and_answers() {
    use std::io::Write;
    use std::process::{Command, Stdio};
    let run = |input: &[u8]| {
        let mut child =
            Command::new(env!("CARGO_BIN_EXE_sg")).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        // The child stops reading past the ceiling, so a broken pipe is expected there.
        let _ = child.stdin.take().unwrap().write_all(input);
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    assert_eq!(run(br#"{"command":"capabilities"}"#)["ok"], true);
    let mut padded = br#"{"command":"capabilities"}"#.to_vec();
    padded.resize(MAX_REQUEST_BYTES, b' ');
    assert_eq!(run(&padded)["ok"], true);
    padded.push(b' ');
    assert_eq!(run(&padded)["ok"], false);
}
