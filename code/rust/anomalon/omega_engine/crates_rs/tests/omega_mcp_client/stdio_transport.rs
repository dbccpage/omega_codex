//! The stdio client against scripted servers: initialize, paging, a server
//! request answered with an error, list_changed, and the typed refusals.
//! Unix only: the servers are POSIX shell scripts. AuthorityEffect: None.
#![cfg(unix)]

use omega_mcp_client::StdioServer;
use std::path::PathBuf;
use std::time::Duration;

fn script(tag: &str, body: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("omega-mcp-{tag}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("server.sh");
    std::fs::write(&path, format!("#!/bin/sh\n{body}")).unwrap();
    path
}

const INIT_OK: &str = r#"read l; printf '%s\n' '{"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2025-06-18","capabilities":{"tools":{"listChanged":true}},"serverInfo":{"name":"s","version":"1"}}}'
read l
"#;

fn spawn(path: &PathBuf) -> Result<StdioServer, omega_mcp_client::ListingRefusal> {
    // Run through /bin/sh rather than exec'ing the file just written, which
    // races ETXTBSY with other test threads' forks.
    StdioServer::spawn(
        std::path::Path::new("/bin/sh"),
        &[path.display().to_string()],
        Duration::from_secs(5),
    )
}

#[test]
fn two_pages_a_server_request_and_list_changed() {
    let body = format!(
        "{INIT_OK}read l; printf '%s\\n' '{}' '{}' '{}'\nread l; read l; printf '%s\\n' '{}'\nsleep 1\n",
        r#"{"jsonrpc":"2.0","id":99,"method":"sampling/createMessage","params":{}}"#,
        r#"{"jsonrpc":"2.0","method":"notifications/tools/list_changed"}"#,
        r#"{"jsonrpc":"2.0","id":2,"result":{"tools":[{"name":"a","inputSchema":{}}],"nextCursor":"p2","ttlMs":60000}}"#,
        r#"{"jsonrpc":"2.0","id":3,"result":{"tools":[{"name":"b","inputSchema":{}}],"ttlMs":30000}}"#,
    );
    let mut server = spawn(&script("pages", &body)).unwrap();
    assert_eq!(server.protocol_version(), "2025-06-18");
    let (tools, ttl) = server.list_tools().unwrap();
    let names: Vec<_> = tools.iter().map(|t| t.listing.name.as_str()).collect();
    assert_eq!(names, vec!["a", "b"]);
    assert_eq!(ttl, Some(30_000), "the smallest ttlMs of any page");
    assert!(server.take_list_changed());
    assert!(!server.take_list_changed());
}

#[test]
fn an_unknown_protocol_version_is_refused_not_downgraded() {
    let body = r#"read l; printf '%s\n' '{"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2024-11-05","capabilities":{}}}'
sleep 1
"#;
    assert_eq!(
        spawn(&script("old", body)).err().unwrap().code,
        "MCP_PROTOCOL_UNSUPPORTED"
    );
}

#[test]
fn a_float_in_a_listing_refuses_the_message() {
    let body = format!(
        "{INIT_OK}read l; printf '%s\\n' '{}'\nsleep 1\n",
        r#"{"jsonrpc":"2.0","id":2,"result":{"tools":[{"name":"a","inputSchema":{"maximum":2.5}}]}}"#
    );
    let mut server = spawn(&script("float", &body)).unwrap();
    let err = server.list_tools().unwrap_err();
    assert_eq!(err.code, "FLOAT_FORBIDDEN", "{err:?}");
}

#[test]
fn a_repeated_cursor_an_rpc_error_and_a_silent_server_are_typed() {
    let looping = format!(
        "{INIT_OK}read l; printf '%s\\n' '{}'\nread l; printf '%s\\n' '{}'\nsleep 1\n",
        r#"{"jsonrpc":"2.0","id":2,"result":{"tools":[],"nextCursor":"same"}}"#,
        r#"{"jsonrpc":"2.0","id":3,"result":{"tools":[],"nextCursor":"same"}}"#,
    );
    assert_eq!(
        spawn(&script("loop", &looping))
            .unwrap()
            .list_tools()
            .unwrap_err()
            .code,
        "MCP_CURSOR_LOOP"
    );
    let error = format!(
        "{INIT_OK}read l; printf '%s\\n' '{}'\nsleep 1\n",
        r#"{"jsonrpc":"2.0","id":2,"error":{"code":-32603,"message":"boom"}}"#
    );
    assert_eq!(
        spawn(&script("error", &error))
            .unwrap()
            .list_tools()
            .unwrap_err()
            .code,
        "MCP_RPC_ERROR"
    );
    let silent = script("silent", "sleep 3\n");
    let err = StdioServer::spawn(
        std::path::Path::new("/bin/sh"),
        &[silent.display().to_string()],
        Duration::from_millis(300),
    )
    .err()
    .unwrap();
    assert_eq!(err.code, "MCP_TIMEOUT");
    let gone = script("gone", "exit 0\n");
    assert_eq!(spawn(&gone).err().unwrap().code, "MCP_SERVER_EXITED");
}
