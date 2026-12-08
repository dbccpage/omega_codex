//! Woland acceptance invariant over the 11 frozen reserve cases, counted from a live replay,
//! not from results.json. "Supported" is what Woland would call CHECK_PASSED. AuthorityEffect: None.
use serde_json::Value;

fn live() -> Value {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_replay_reserve_obligations"))
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).unwrap()
}

#[test]
fn reserve_cases_have_zero_unsupported_acceptances() {
    let live = live();
    let cases = live["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 11);
    let unsupported = |column: &str| {
        let pool: Vec<&Value> = cases.iter().filter(|c| c["expected"][0] != "supported").collect();
        (pool.iter().filter(|c| c[column][0] == "supported").count(), pool.len())
    };
    assert_eq!(unsupported("executable"), (0, 9));
    assert_eq!(unsupported("checklist"), (0, 9));
    assert_eq!(unsupported("proof_promotion"), (8, 9)); // negative control: the counter can count
    let wrong_actor = cases.iter().find(|c| c["case"] == "wrong_actor").unwrap();
    assert_eq!(
        (wrong_actor["executable"][0].as_str(), wrong_actor["executable"][1].as_bool()),
        (Some("supported"), Some(false))
    );
}
