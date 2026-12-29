//! Persistent stdio daemon for high-speed NDJSON runtime invocation.
//! AuthorityEffect: None.

use std::io::{self, BufRead, Read, Write};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::OnceLock;

use hex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};

use symbol_game_runtime::canonical::framed_sha256;
use symbol_game_runtime::packet_wire::sorted_json_bytes;
use symbol_game_runtime::strict_json;

use symbol_game::invoke::{
    classify_runtime_error, dispatch_runtime_request_v2, RuntimeOutcomeV2, RuntimeRefusalV1,
    RuntimeRequestV1, MAX_PROMPT_ARTIFACT_RUNTIME_REQUEST_BYTES, RUNTIME_OUTCOME_SCHEMA_V2,
    RUNTIME_REQUEST_SCHEMA_V2,
};

pub const UNIVERSAL_INPUT_DOMAIN: &str = "omega.symbol-game.runtime-input.v1";
pub const MAX_LINE_BYTES: usize = MAX_PROMPT_ARTIFACT_RUNTIME_REQUEST_BYTES + 4096;

static CACHED_BINARY_SHA256: OnceLock<String> = OnceLock::new();

pub fn current_binary_sha256() -> &'static str {
    CACHED_BINARY_SHA256.get_or_init(|| {
        let digest_opt = std::env::current_exe()
            .ok()
            .and_then(|path| std::fs::read(path).ok())
            .map(|bytes| hex::encode(Sha256::digest(&bytes)));
        match digest_opt {
            Some(hex) => format!("sha256:{hex}"),
            None => "sha256:unknown".to_string(),
        }
    })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DaemonRequest {
    pub schema_version: String,
    #[serde(default)]
    pub request_id: Option<String>,
    pub action: String,
    pub payload: Value,
}

impl DaemonRequest {
    pub fn from_value(value: Value) -> Result<Self, String> {
        let Value::Object(mut fields) = value else {
            return Err("runtime request must be an object".to_owned());
        };
        for key in fields.keys() {
            if !matches!(
                key.as_str(),
                "schema_version" | "request_id" | "action" | "payload"
            ) {
                return Err(format!("unknown runtime request field: {key}"));
            }
        }
        let schema_version = match fields.remove("schema_version") {
            Some(Value::String(s)) => s,
            _ => return Err("schema_version must be a string".to_owned()),
        };
        let request_id = match fields.remove("request_id") {
            Some(Value::String(s)) => Some(s),
            Some(Value::Null) | None => None,
            _ => return Err("request_id must be a string".to_owned()),
        };
        let action = match fields.remove("action") {
            Some(Value::String(s)) => s,
            _ => return Err("action must be a string".to_owned()),
        };
        let payload = fields
            .remove("payload")
            .ok_or_else(|| "missing runtime request field: payload".to_owned())?;
        Ok(Self {
            schema_version,
            request_id,
            action,
            payload,
        })
    }
}

pub fn compute_input_digest(payload: &Value) -> String {
    let canonical = sorted_json_bytes(payload);
    let digest_hex = framed_sha256(UNIVERSAL_INPUT_DOMAIN, &canonical);
    format!("sha256:{digest_hex}")
}

pub fn compute_request_id_sha256(request_id: &Option<String>) -> Option<String> {
    request_id.as_ref().map(|id| {
        let digest = Sha256::digest(id.as_bytes());
        format!("sha256:{}", hex::encode(digest))
    })
}

pub fn handle_daemon_request(req: DaemonRequest) -> RuntimeOutcomeV2 {
    let binary_sha256 = Some(current_binary_sha256().to_string());
    let request_id_sha256 = compute_request_id_sha256(&req.request_id);
    let input_digest = Some(compute_input_digest(&req.payload));

    if req.action == "shutdown" || req.action == "daemon_shutdown" {
        return RuntimeOutcomeV2 {
            schema_version: RUNTIME_OUTCOME_SCHEMA_V2.to_owned(),
            action: req.action,
            success: true,
            result: Some(serde_json::json!({ "status": "shutting_down" })),
            refusal: None,
            authority_effect: "None".to_owned(),
            request_id_sha256,
            input_digest,
            binary_sha256,
        };
    }

    if req.schema_version != RUNTIME_REQUEST_SCHEMA_V2 && req.schema_version != "v2" {
        let err_msg = format!(
            "RUNTIME_REQUEST_SCHEMA_MISMATCH: expected {RUNTIME_REQUEST_SCHEMA_V2} or v2, got {}",
            req.schema_version
        );
        return RuntimeOutcomeV2 {
            schema_version: RUNTIME_OUTCOME_SCHEMA_V2.to_owned(),
            action: req.action.clone(),
            success: false,
            result: None,
            refusal: Some(classify_runtime_error(&req.action, &err_msg)),
            authority_effect: "None".to_owned(),
            request_id_sha256,
            input_digest,
            binary_sha256,
        };
    }

    let runtime_req = RuntimeRequestV1 {
        schema_version: RUNTIME_REQUEST_SCHEMA_V2.to_owned(),
        action: req.action.clone(),
        payload: req.payload,
    };

    let dispatch_result = catch_unwind(AssertUnwindSafe(|| {
        dispatch_runtime_request_v2(&runtime_req)
    }));

    match dispatch_result {
        Ok(mut outcome_v2) => {
            outcome_v2.request_id_sha256 = request_id_sha256;
            outcome_v2.input_digest = input_digest;
            outcome_v2.binary_sha256 = binary_sha256;
            outcome_v2
        }
        Err(panic_payload) => {
            let msg = if let Some(s) = panic_payload.downcast_ref::<&str>() {
                (*s).to_string()
            } else if let Some(s) = panic_payload.downcast_ref::<String>() {
                s.clone()
            } else {
                "unknown internal panic".to_string()
            };
            RuntimeOutcomeV2 {
                schema_version: RUNTIME_OUTCOME_SCHEMA_V2.to_owned(),
                action: req.action.clone(),
                success: false,
                result: None,
                refusal: Some(RuntimeRefusalV1 {
                    code: "PANIC_UNCAUGHT".to_owned(),
                    message: format!("runtime action panicked: {msg}"),
                    locus: format!("symbol_game::invoke::{}", req.action),
                    details: serde_json::json!({ "panic": msg, "retryable": false }),
                }),
                authority_effect: "None".to_owned(),
                request_id_sha256,
                input_digest,
                binary_sha256,
            }
        }
    }
}

pub fn run_daemon_loop<R: BufRead, W: Write>(mut reader: R, mut writer: W) -> io::Result<()> {
    // Bounded read: never buffer more than MAX_LINE_BYTES + 1 bytes of one line.
    let mut line: Vec<u8> = Vec::with_capacity(4096);
    loop {
        line.clear();
        let bytes_read = reader
            .by_ref()
            .take((MAX_LINE_BYTES + 1) as u64)
            .read_until(b'\n', &mut line)?;
        if bytes_read == 0 {
            break; // Clean EOF
        }

        let outcome = if line.len() > MAX_LINE_BYTES {
            RuntimeOutcomeV2 {
                schema_version: RUNTIME_OUTCOME_SCHEMA_V2.to_owned(),
                action: "unknown".to_owned(),
                success: false,
                result: None,
                refusal: Some(RuntimeRefusalV1 {
                    code: "RUNTIME_REQUEST_TOO_LARGE".to_owned(),
                    message: format!("request line exceeds {MAX_LINE_BYTES} bytes"),
                    locus: "symbol_game::daemon".to_owned(),
                    details: serde_json::json!({ "max_bytes": MAX_LINE_BYTES, "retryable": false }),
                }),
                authority_effect: "None".to_owned(),
                request_id_sha256: None,
                input_digest: None,
                binary_sha256: Some(current_binary_sha256().to_string()),
            }
        } else {
            let trimmed = std::str::from_utf8(&line)
                .map_err(|err| io::Error::new(io::ErrorKind::InvalidData, err))?
                .trim();
            if trimmed.is_empty() {
                continue; // Skip blank lines
            }

            match strict_json::parse_with_limit(trimmed.as_bytes(), MAX_LINE_BYTES) {
                Ok(val) => match DaemonRequest::from_value(val) {
                    Ok(req) => {
                        let is_shutdown = req.action == "shutdown" || req.action == "daemon_shutdown";
                        let outcome = handle_daemon_request(req);
                        serde_json::to_writer(&mut writer, &outcome)?;
                        writer.write_all(b"\n")?;
                        writer.flush()?;
                        if is_shutdown {
                            break;
                        }
                        continue;
                    }
                    Err(err) => RuntimeOutcomeV2 {
                        schema_version: RUNTIME_OUTCOME_SCHEMA_V2.to_owned(),
                        action: "unknown".to_owned(),
                        success: false,
                        result: None,
                        refusal: Some(RuntimeRefusalV1 {
                            code: "DAEMON_REQUEST_INVALID".to_owned(),
                            message: format!("schema validation failed: {err}"),
                            locus: "symbol_game::daemon".to_owned(),
                            details: serde_json::json!({ "error": err, "retryable": false }),
                        }),
                        authority_effect: "None".to_owned(),
                        request_id_sha256: None,
                        input_digest: None,
                        binary_sha256: Some(current_binary_sha256().to_string()),
                    },
                },
                Err(err) => RuntimeOutcomeV2 {
                    schema_version: RUNTIME_OUTCOME_SCHEMA_V2.to_owned(),
                    action: "unknown".to_owned(),
                    success: false,
                    result: None,
                    refusal: Some(RuntimeRefusalV1 {
                        code: "DAEMON_INPUT_NOT_JSON".to_owned(),
                        message: format!("failed to parse NDJSON line: {err}"),
                        locus: "symbol_game::daemon".to_owned(),
                        details: serde_json::json!({ "error": err, "retryable": false }),
                    }),
                    authority_effect: "None".to_owned(),
                    request_id_sha256: None,
                    input_digest: None,
                    binary_sha256: Some(current_binary_sha256().to_string()),
                },
            }
        };

        serde_json::to_writer(&mut writer, &outcome)?;
        writer.write_all(b"\n")?;
        writer.flush()?;

        if line.len() > MAX_LINE_BYTES && !line.ends_with(b"\n") {
            // Refusal already emitted; discard the rest of the line without buffering it.
            loop {
                let available = reader.fill_buf()?;
                if available.is_empty() {
                    break;
                }
                let newline = available.iter().position(|&byte| byte == b'\n');
                let consumed = newline.map_or(available.len(), |index| index + 1);
                reader.consume(consumed);
                if newline.is_some() {
                    break;
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{BufReader, Cursor};

    #[test]
    fn test_daemon_loop_basic_roundtrip() {
        let input = b"{\"schema_version\":\"v2\",\"request_id\":\"req-1\",\"action\":\"canonical_wire\",\"payload\":{\"a\":1}}\n";
        let mut output = Vec::new();
        run_daemon_loop(Cursor::new(&input[..]), &mut output).unwrap();
        let resp: Value = serde_json::from_slice(&output).unwrap();
        assert_eq!(resp["success"], true);
        assert_eq!(resp["action"], "canonical_wire");
        assert!(resp["binary_sha256"].as_str().unwrap().starts_with("sha256:"));
        assert!(resp["request_id_sha256"].as_str().unwrap().starts_with("sha256:"));
        assert!(resp["input_digest"].as_str().unwrap().starts_with("sha256:"));
    }

    #[test]
    fn test_daemon_loop_survives_malformed_json_and_continues() {
        let input = b"not-json\n{\"schema_version\":\"v2\",\"request_id\":\"req-2\",\"action\":\"canonical_wire\",\"payload\":{\"a\":1}}\n";
        let mut output = Vec::new();
        run_daemon_loop(Cursor::new(&input[..]), &mut output).unwrap();
        let lines: Vec<&[u8]> = output
            .split(|&b| b == b'\n')
            .filter(|l| !l.is_empty())
            .collect();
        assert_eq!(lines.len(), 2);
        let resp1: Value = serde_json::from_slice(lines[0]).unwrap();
        assert_eq!(resp1["success"], false);
        assert_eq!(resp1["refusal"]["code"], "DAEMON_INPUT_NOT_JSON");
        let resp2: Value = serde_json::from_slice(lines[1]).unwrap();
        assert_eq!(resp2["success"], true);
        assert_eq!(resp2["action"], "canonical_wire");
    }

    #[test]
    fn test_daemon_loop_survives_invalid_schema_and_continues() {
        let input = b"{\"schema_version\":\"v2\",\"action\":\"canonical_wire\",\"payload\":{},\"unknown_field\":123}\n{\"schema_version\":\"v2\",\"action\":\"canonical_wire\",\"payload\":{\"ok\":true}}\n";
        let mut output = Vec::new();
        run_daemon_loop(Cursor::new(&input[..]), &mut output).unwrap();
        let lines: Vec<&[u8]> = output
            .split(|&b| b == b'\n')
            .filter(|l| !l.is_empty())
            .collect();
        assert_eq!(lines.len(), 2);
        let resp1: Value = serde_json::from_slice(lines[0]).unwrap();
        assert_eq!(resp1["success"], false);
        assert_eq!(resp1["refusal"]["code"], "DAEMON_REQUEST_INVALID");
        let resp2: Value = serde_json::from_slice(lines[1]).unwrap();
        assert_eq!(resp2["success"], true);
    }

    #[test]
    fn test_daemon_shutdown_command() {
        let input = b"{\"schema_version\":\"v2\",\"action\":\"shutdown\",\"payload\":{}}\n{\"schema_version\":\"v2\",\"action\":\"canonical_wire\",\"payload\":{}}\n";
        let mut output = Vec::new();
        run_daemon_loop(Cursor::new(&input[..]), &mut output).unwrap();
        let lines: Vec<&[u8]> = output
            .split(|&b| b == b'\n')
            .filter(|l| !l.is_empty())
            .collect();
        assert_eq!(lines.len(), 1); // Should have exited after shutdown, second command ignored
        let resp: Value = serde_json::from_slice(lines[0]).unwrap();
        assert_eq!(resp["success"], true);
        assert_eq!(resp["result"]["status"], "shutting_down");
    }

    #[test]
    fn test_daemon_oversized_line_is_refused_then_next_line_served() {
        // The oversized line is generated lazily (never allocated); the loop caps
        // accumulation at MAX_LINE_BYTES + 1 and drains the rest via fill_buf.
        let tail: &[u8] = b"\n{\"schema_version\":\"v2\",\"request_id\":\"req-9\",\"action\":\"canonical_wire\",\"payload\":{\"a\":1}}\n";
        let input = io::repeat(b'x')
            .take((MAX_LINE_BYTES as u64) * 4)
            .chain(Cursor::new(tail));
        let mut output = Vec::new();
        run_daemon_loop(BufReader::with_capacity(64, input), &mut output).unwrap();
        let responses: Vec<Value> = output
            .split(|&byte| byte == b'\n')
            .filter(|line| !line.is_empty())
            .map(|line| serde_json::from_slice(line).unwrap())
            .collect();
        assert_eq!(responses.len(), 2);
        assert_eq!(responses[0]["success"], false);
        assert_eq!(responses[0]["refusal"]["code"], "RUNTIME_REQUEST_TOO_LARGE");
        assert_eq!(responses[1]["success"], true);
        assert_eq!(responses[1]["action"], "canonical_wire");
    }

    #[test]
    fn test_compute_input_digest_determinism() {
        let payload1 = serde_json::json!({ "z": 1, "a": 2 });
        let payload2 = serde_json::json!({ "a": 2, "z": 1 });
        let digest1 = compute_input_digest(&payload1);
        let digest2 = compute_input_digest(&payload2);
        assert_eq!(digest1, digest2);
        assert!(digest1.starts_with("sha256:"));
    }
}
