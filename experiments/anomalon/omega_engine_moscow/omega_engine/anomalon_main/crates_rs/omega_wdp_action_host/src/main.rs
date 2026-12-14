#[path = "../../../../../../../../code/rust/wdp/action_observation.rs"]
mod action_observation;
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::io::{self, Read};
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Call {
    action: String,
    request: action_observation::Request,
    certificate: Option<action_observation::Certificate>,
}
fn run() -> Result<serde_json::Value, String> {
    let mut bytes = Vec::new();
    io::stdin()
        .take(2_000_001)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() > 2_000_000 {
        return Err("input_cap".into());
    }
    let call: Call = serde_json::from_slice(&bytes).map_err(|e| format!("invalid_input: {e}"))?;
    match call.action.as_str() {
        "solve" if call.certificate.is_none() => {
            Ok(serde_json::json!({"certificate":action_observation::solve(&call.request)?}))
        }
        "check" => {
            let c = call.certificate.ok_or("missing_certificate")?;
            action_observation::verify(&call.request, &c)?;
            Ok(
                serde_json::json!({"accepted":true,"authority_effect":"None",
                "request_sha256":action_observation::digest(&call.request),
                "certificate_sha256":action_observation::digest(&c),
                "initial_stalled":action_observation::initial_stalled(&call.request)?}),
            )
        }
        _ => Err("unsupported_action".into()),
    }
}
fn main() {
    let result = run();
    let failed = result.is_err();
    let mut value =
        result.unwrap_or_else(|e| serde_json::json!({"refusal":e,"authority_effect":"None"}));
    value["owner_source_sha256"] = format!(
        "{:x}",
        Sha256::digest(include_bytes!("../../../../../../../../code/rust/wdp/action_observation.rs"))
    )
    .into();
    value["host_source_sha256"] = format!("{:x}", Sha256::digest(include_bytes!("main.rs"))).into();
    println!("{value}");
    if failed {
        std::process::exit(2);
    }
}
