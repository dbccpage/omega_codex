//! Check MCP tool listings against a signed capability registry.
//!
//!   mcp_listing_check --registry REGISTRY.dsse.json --trust-policy POLICY.json
//!       [--now SECONDS] [--timeout-ms N]
//!       [--listing SERVER_ID=RESULT.json]...
//!       [--server SERVER_ID --exec PROGRAM [--arg ARG]...]...
//!
//! `--listing` reads a saved `tools/list` result; `--server` spawns a stdio
//! server and lists its tools. The report goes to stdout. Exit 0 when every
//! listed tool is admitted, 2 when any is refused, 1 on a setup error.
//! AuthorityEffect: None.

use omega_epistemic_immune_system::authenticated::TrustPolicy;
use omega_epistemic_immune_system::capability_registry::verify_registry;
use omega_mcp_client::{
    admit_json, check_session, parse_list_result, ListingRefusal, ServerListing, StdioServer,
};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

enum Source {
    Saved(String, PathBuf),
    Spawn(String, PathBuf, Vec<String>),
}

fn fail(code: &str, detail: impl Into<String>) -> ListingRefusal {
    ListingRefusal::new(code, detail)
}

fn read(path: &PathBuf) -> Result<Vec<u8>, ListingRefusal> {
    std::fs::read(path).map_err(|e| fail("MCP_IO", format!("{}: {e}", path.display())))
}

fn run() -> Result<ExitCode, ListingRefusal> {
    let mut args = std::env::args().skip(1);
    let (mut registry, mut policy, mut now, mut timeout_ms) = (None, None, None, 10_000u64);
    let mut sources: Vec<Source> = Vec::new();
    while let Some(flag) = args.next() {
        let mut value = || {
            args.next()
                .ok_or_else(|| fail("USAGE", format!("{flag} needs a value")))
        };
        match flag.as_str() {
            "--registry" => registry = Some(PathBuf::from(value()?)),
            "--trust-policy" => policy = Some(PathBuf::from(value()?)),
            "--now" => {
                now = Some(
                    value()?
                        .parse::<u64>()
                        .map_err(|e| fail("USAGE", e.to_string()))?,
                )
            }
            "--timeout-ms" => {
                timeout_ms = value()?
                    .parse::<u64>()
                    .map_err(|e| fail("USAGE", e.to_string()))?
            }
            "--listing" => {
                let text = value()?;
                let (id, path) = text
                    .split_once('=')
                    .ok_or_else(|| fail("USAGE", "--listing takes SERVER_ID=PATH"))?;
                sources.push(Source::Saved(id.to_owned(), PathBuf::from(path)));
            }
            "--server" => sources.push(Source::Spawn(value()?, PathBuf::new(), Vec::new())),
            "--exec" | "--arg" => {
                let text = value()?;
                match sources.last_mut() {
                    Some(Source::Spawn(_, program, _)) if flag == "--exec" => {
                        *program = PathBuf::from(text)
                    }
                    Some(Source::Spawn(_, _, list)) => list.push(text),
                    _ => return Err(fail("USAGE", format!("{flag} must follow --server"))),
                }
            }
            other => return Err(fail("USAGE", format!("unknown flag {other}"))),
        }
    }
    let registry = registry.ok_or_else(|| fail("USAGE", "--registry is required"))?;
    let policy = policy.ok_or_else(|| fail("USAGE", "--trust-policy is required"))?;
    let now = match now {
        Some(n) => n,
        None => SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| fail("CLOCK", e.to_string()))?
            .as_secs(),
    };
    let policy: TrustPolicy = serde_json::from_value(admit_json(&read(&policy)?)?)
        .map_err(|e| fail("TRUST_POLICY", e.to_string()))?;
    let verified =
        verify_registry(&read(&registry)?, &policy, now).map_err(|r| fail(&r.code, r.message))?;

    let mut listings = Vec::new();
    for source in sources {
        listings.push(match source {
            Source::Saved(server_id, path) => {
                let page = parse_list_result(&admit_json(&read(&path)?)?)?;
                if page.next_cursor.is_some() {
                    return Err(fail(
                        "MCP_LIST_SHAPE",
                        format!("{}: a saved listing must be complete", path.display()),
                    ));
                }
                ServerListing {
                    server_id,
                    tools: page.tools,
                    ttl_ms: page.ttl_ms,
                }
            }
            Source::Spawn(server_id, program, list) => {
                if program.as_os_str().is_empty() {
                    return Err(fail("USAGE", format!("--server {server_id} needs --exec")));
                }
                let mut server =
                    StdioServer::spawn(&program, &list, Duration::from_millis(timeout_ms))?;
                let (tools, ttl_ms) = server.list_tools()?;
                ServerListing {
                    server_id,
                    tools,
                    ttl_ms,
                }
            }
        });
    }
    let report = check_session(&verified, &listings, now)?;
    let text =
        serde_json::to_string_pretty(&report).map_err(|e| fail("MCP_JSON", e.to_string()))?;
    println!("{text}");
    Ok(if report.refused == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(2)
    })
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => code,
        Err(refusal) => {
            eprintln!("{refusal}");
            ExitCode::from(1)
        }
    }
}
